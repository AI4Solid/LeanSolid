module

public import LeanSolid.RigidBody.GraspingFriction
public import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! # Coulomb closure for radial sphere contacts -/

@[expose] public section

noncomputable section

namespace LeanSolid.RigidBody.Grasping

open LeanSolid.Math Matrix

variable {ι : Type*} [Fintype ι]

private theorem left_ne_zero_of_cross_ne_zero {u v : Vector 3}
    (h : crossProduct u v ≠ 0) : u ≠ 0 := by
  intro hu
  apply h
  rw [hu, map_zero, LinearMap.zero_apply]

private theorem eq_zero_of_two_cross_eq_zero {u v z : Vector 3}
    (hne : crossProduct u v ≠ 0) (hu : crossProduct u z = 0)
    (hv : crossProduct v z = 0) : z = 0 := by
  have hsq : u ⬝ᵥ u ≠ 0 :=
    fun h => left_ne_zero_of_cross_ne_zero hne (dotProduct_self_eq_zero.mp h)
  let c := (u ⬝ᵥ z) / (u ⬝ᵥ u)
  have hterm : (u ⬝ᵥ u) • z = (u ⬝ᵥ z) • u := by
    have he := cross_cross_eq_smul_sub_smul' u u z
    rw [hu, map_zero] at he
    exact (sub_eq_zero.mp he.symm).symm
  have hz : z = c • u := by
    calc
      z = (u ⬝ᵥ u)⁻¹ • ((u ⬝ᵥ u) • z) := by rw [smul_smul, inv_mul_cancel₀ hsq, one_smul]
      _ = c • u := by rw [hterm, smul_smul]; simp only [c, div_eq_inv_mul]
  have hvu : crossProduct v u ≠ 0 := by
    rw [← cross_anticomm]
    exact neg_ne_zero.mpr hne
  rw [hz, map_smul, smul_eq_zero] at hv
  rw [hz, hv.resolve_right hvu, zero_smul]

/-- Positive radial preload and two nonparallel contact normals suffice to
generate every pure moment by tangential forces with zero total force. -/
theorem exists_radial_tangential_forces_of_pure_moment
    (origin : Vector 3) (radius : ℝ) (hradius : 0 < radius)
    (point inward : ι → Vector 3)
    (hradial : ∀ i, point i - origin = -(radius • inward i))
    (preload : ι → ℝ) (hpos : ∀ i, 0 < preload i)
    (hzero : Fintype.linearCombination ℝ inward preload = 0)
    (i j : ι) (hpair : crossProduct (inward i) (inward j) ≠ 0) (target : Vector 3) :
    ∃ tangent : ι → Vector 3, (∀ l, inward l ⬝ᵥ tangent l = 0) ∧
      (∑ l, tangent l) = 0 ∧ (∑ l, torque origin (point l) (tangent l)) = target := by
  let tangent (z : Vector 3) (l : ι) := preload l • crossProduct (inward l) z
  let A : Vector 3 →ₗ[ℝ] Vector 3 :=
    ∑ l, (crossProduct (point l - origin)).comp (preload l • crossProduct (inward l))
  have hA (z : Vector 3) : A z = ∑ l, torque origin (point l) (tangent z l) := by
    simp only [A, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.smul_apply, torque, tangent]
  have henergy (z : Vector 3) (l : ι) :
      z ⬝ᵥ torque origin (point l) (tangent z l) =
        (radius * preload l) * (crossProduct (inward l) z ⬝ᵥ crossProduct (inward l) z) := by
    have hx : crossProduct z (point l - origin) = radius • crossProduct (inward l) z := by
      rw [hradial, map_neg, map_smul, ← smul_neg, cross_anticomm]
    rw [torque, triple_product_permutation z, triple_product_permutation (point l - origin), hx]
    simp only [tangent, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    ring
  have hker (z : Vector 3) (hz : A z = 0) : z = 0 := by
    let projection : Vector 3 →ₗ[ℝ] ℝ :=
      { toFun := fun v => z ⬝ᵥ v
        map_add' := fun _ _ => dotProduct_add _ _ _
        map_smul' := fun r _ => dotProduct_smul r _ _ }
    have hz' := congrArg projection ((hA z).symm.trans hz)
    rw [map_sum, map_zero] at hz'
    have hsum :
        (∑ l, (radius * preload l) * (crossProduct (inward l) z ⬝ᵥ crossProduct (inward l) z)) = 0 :=
      (Finset.sum_congr rfl (fun l _ => (henergy z l).symm)).trans hz'
    have hterm (l : ι) : crossProduct (inward l) z = 0 := by
      have self_dot_nonneg (v : Vector 3) : 0 ≤ v ⬝ᵥ v :=
        Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
      have he := (Finset.sum_eq_zero_iff_of_nonneg
        (fun l _ => mul_nonneg (mul_pos hradius (hpos l)).le (self_dot_nonneg _))).mp hsum
        l (Finset.mem_univ l)
      exact dotProduct_self_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (mul_pos hradius (hpos l)).ne')
    exact eq_zero_of_two_cross_eq_zero hpair (hterm i) (hterm j)
  have hsurj : Function.Surjective A :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := A) rfl).mp
      (LinearMap.ker_eq_bot.mp (bot_unique fun z hz => hker z (LinearMap.mem_ker.mp hz)))
  obtain ⟨z, hz⟩ := hsurj target
  refine ⟨tangent z, ?_, ?_, (hA z).symm.trans hz⟩
  · intro l
    simp only [tangent, dotProduct_smul, dot_self_cross, smul_zero]
  · let crossRight : Vector 3 →ₗ[ℝ] Vector 3 := -(crossProduct z)
    have hright (v : Vector 3) : crossRight v = crossProduct v z := cross_anticomm z v
    have hs := congrArg crossRight hzero
    rw [Fintype.linearCombination_apply, map_sum, map_zero] at hs
    simpa only [map_smul, hright, tangent, LinearMap.smul_apply] using hs

private theorem radial_normal_wrench (origin : Vector 3) (radius : ℝ)
    (point inward : ι → Vector 3) (hradial : ∀ i, point i - origin = -(radius • inward i))
    (load : ι → ℝ) :
    Fintype.linearCombination ℝ (fun i => spatialFinger origin (point i) (inward i)) load =
      (Fintype.linearCombination ℝ inward load, 0) := by
  rw [Fintype.linearCombination_apply, Fintype.linearCombination_apply]
  have htorque (i : ι) : torque origin (point i) (inward i) = 0 := by
    rw [torque, hradial, map_neg, map_smul, LinearMap.neg_apply, LinearMap.smul_apply,
      cross_self, smul_zero, neg_zero]
  have hterm (i : ι) : load i • spatialFinger origin (point i) (inward i) =
      (load i • inward i, (0 : Vector 3)) := by
    rw [spatialFinger, htorque, Prod.smul_mk, smul_zero]
  simp_rw [hterm]
  apply Prod.ext
  · exact map_sum (LinearMap.fst ℝ (Vector 3) (Vector 3))
      (fun i => (load i • inward i, 0)) Finset.univ
  · exact (map_sum (LinearMap.snd ℝ (Vector 3) (Vector 3))
      (fun i => (load i • inward i, (0 : Vector 3))) Finset.univ).trans
      (Finset.sum_const_zero)

/-- Radial sphere contacts with a positive normal preload and two
nonparallel normals achieve spatial closure for every positive Coulomb
coefficient. Their normals need not already span the full force space. -/
theorem spatialCoulombClosure_of_radial_preload_and_nonparallel
    (origin : Vector 3) (radius : ℝ) (hradius : 0 < radius)
    (point inward : ι → Vector 3)
    (hradial : ∀ i, point i - origin = -(radius • inward i))
    (preload : ι → ℝ) (hpos : ∀ i, 0 < preload i)
    (hzero : Fintype.linearCombination ℝ inward preload = 0)
    (i j : ι) (hpair : crossProduct (inward i) (inward j) ≠ 0) {μ : ℝ} (hμ : 0 < μ) :
    IsSpatialCoulombClosure origin point inward μ := by
  classical
  have hz := radial_normal_wrench origin radius point inward hradial preload
  rw [hzero] at hz
  apply (coulombClosure_iff_unbounded_of_preload
    (fun l => spatialFinger origin (point l) (inward l)) (fun l => spatialFinger origin (point l))
    (fun l tangent => inward l ⬝ᵥ tangent = 0)
    (fun tangent => Real.sqrt (tangent ⬝ᵥ tangent)) (fun _ => Real.sqrt_nonneg _)
    hμ preload hpos hz).mpr
  intro external
  let target := -external
  let n := inward i
  have hn : n ≠ 0 := left_ne_zero_of_cross_ne_zero hpair
  have hs : n ⬝ᵥ n ≠ 0 := fun he => hn (dotProduct_self_eq_zero.mp he)
  let a := (n ⬝ᵥ target.1) / (n ⬝ᵥ n)
  let t := target.1 - a • n
  let extra : ι → Vector 3 := Pi.single i t
  let load : ι → ℝ := Pi.single i a + (|a| / preload i) • preload
  have hload (l : ι) : 0 ≤ load l := by
    by_cases hl : l = i
    · subst l
      change 0 ≤ Pi.single (M := fun _ : ι => ℝ) i a i + (|a| / preload i) * preload i
      rw [Pi.single_eq_same, div_mul_cancel₀ _ (hpos i).ne']
      linarith [neg_le_abs a]
    · change 0 ≤ Pi.single (M := fun _ : ι => ℝ) i a l + (|a| / preload i) * preload l
      rw [Pi.single_eq_of_ne hl, zero_add]
      exact mul_nonneg (div_nonneg (abs_nonneg _) (hpos i).le) (hpos l).le
  have ht : n ⬝ᵥ t = 0 := by
    dsimp only [t, a]
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ hs, sub_self]
  have hExtraTangent (l : ι) : inward l ⬝ᵥ extra l = 0 := by
    by_cases hl : l = i
    · subst l
      simpa only [extra, Pi.single_eq_same] using ht
    · change inward l ⬝ᵥ Pi.single (M := fun _ : ι => Vector 3) i t l = 0
      rw [Pi.single_eq_of_ne hl, dotProduct_zero]
  let extraMoment := ∑ l, torque origin (point l) (extra l)
  obtain ⟨pure, hPureTangent, hPureForce, hPureMoment⟩ :=
    exists_radial_tangential_forces_of_pure_moment origin radius hradius point inward hradial
      preload hpos hzero i j hpair (target.2 - extraMoment)
  refine ⟨load, fun l => extra l + pure l, hload, ?_, ?_⟩
  · intro l
    rw [dotProduct_add, hExtraTangent, hPureTangent, add_zero]
  · have hNormalForce : Fintype.linearCombination ℝ inward load = a • n := by
      change Fintype.linearCombination ℝ inward (Pi.single i a + (|a| / preload i) • preload) = _
      rw [map_add, map_smul, hzero, smul_zero, add_zero,
        Fintype.linearCombination_apply_single]
    have hExtraForce : (∑ l, extra l) = t := by simp [extra]
    have hMoment (l : ι) : torque origin (point l) (extra l + pure l) =
        torque origin (point l) (extra l) + torque origin (point l) (pure l) :=
      map_add (crossProduct (point l - origin)) _ _
    rw [radial_normal_wrench origin radius point inward hradial, hNormalForce]
    apply Prod.ext
    · change a • n + (LinearMap.fst ℝ (Vector 3) (Vector 3))
          (∑ l, spatialFinger origin (point l) (extra l + pure l)) = target.1
      rw [map_sum]
      change a • n + (∑ l, (extra l + pure l)) = target.1
      rw [Finset.sum_add_distrib, hExtraForce, hPureForce, add_zero]
      dsimp only [t]
      abel
    · change 0 + (LinearMap.snd ℝ (Vector 3) (Vector 3))
          (∑ l, spatialFinger origin (point l) (extra l + pure l)) = target.2
      rw [map_sum]
      change 0 + (∑ l, torque origin (point l) (extra l + pure l)) = target.2
      rw [zero_add, Finset.sum_congr rfl (fun l _ => hMoment l), Finset.sum_add_distrib, hPureMoment]
      change extraMoment + (target.2 - extraMoment) = target.2
      abel

private def planarQuarterTurn : Vector 2 →ₗ[ℝ] Vector 2 where
  toFun v := ![-v 1, v 0]
  map_add' u v := by
    funext i
    fin_cases i
    · change -(u 1 + v 1) = -u 1 + -v 1
      ring
    · rfl
  map_smul' a v := by
    funext i
    fin_cases i <;> simp [mul_neg]

private def planarMomentMap (origin point : Vector 2) : Vector 2 →ₗ[ℝ] ℝ where
  toFun f := (planarFinger origin point f).2
  map_add' u v := by
    change (point 0 - origin 0) * (u 1 + v 1) - (point 1 - origin 1) * (u 0 + v 0) = _
    simp only [planarFinger]
    ring
  map_smul' a v := by
    simp only [planarFinger, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

private theorem planarMomentMap_radial (origin point n : Vector 2) (radius : ℝ)
    (h : point - origin = -(radius • n)) (f : Vector 2) :
    planarMomentMap origin point f = -radius * (n 0 * f 1 - n 1 * f 0) := by
  have h0 : point 0 - origin 0 = -(radius * n 0) := congrFun h 0
  have h1 : point 1 - origin 1 = -(radius * n 1) := congrFun h 1
  change (point 0 - origin 0) * f 1 - (point 1 - origin 1) * f 0 = _
  rw [h0, h1]
  ring

/-- Radial contacts with a positive normal preload and a nonzero normal
achieve planar closure for any positive Coulomb coefficient. In particular,
an antipodal pair is allowed in the plane. -/
theorem planarCoulombClosure_of_radial_preload
    (origin : Vector 2) (radius : ℝ) (hradius : 0 < radius)
    (point inward : ι → Vector 2)
    (hradial : ∀ i, point i - origin = -(radius • inward i))
    (preload : ι → ℝ) (hpos : ∀ i, 0 < preload i)
    (hzero : Fintype.linearCombination ℝ inward preload = 0)
    (i : ι) (hNonzero : inward i ≠ 0) {μ : ℝ} (hμ : 0 < μ) :
    IsPlanarCoulombClosure origin point inward μ := by
  classical
  let spin (l : ι) := preload l • planarQuarterTurn (inward l)
  let spinMoment := ∑ l, planarMomentMap origin (point l) (spin l)
  have hSpinForce : (∑ l, spin l) = 0 := by
    have he := congrArg planarQuarterTurn hzero
    rw [Fintype.linearCombination_apply, map_sum, map_zero] at he
    simpa only [spin, map_smul] using he
  have hSpinTangent (l : ι) : inward l ⬝ᵥ spin l = 0 := by
    have dot_planarQuarterTurn (v : Vector 2) : v ⬝ᵥ planarQuarterTurn v = 0 := by
      simp only [dotProduct, Fin.sum_univ_two]
      change v 0 * (-v 1) + v 1 * v 0 = 0
      ring
    rw [show spin l = preload l • planarQuarterTurn (inward l) from rfl,
      dotProduct_smul, dot_planarQuarterTurn, smul_zero]
  have hspinTerm (l : ι) : planarMomentMap origin (point l) (spin l) =
      -(radius * (preload l * (inward l ⬝ᵥ inward l))) := by
    rw [planarMomentMap_radial origin (point l) (inward l) radius (hradial l)]
    simp only [spin, Pi.smul_apply, smul_eq_mul, dotProduct, Fin.sum_univ_two]
    change -radius * (inward l 0 * (preload l * inward l 0) -
      inward l 1 * (preload l * -(inward l 1))) = _
    ring
  have hSpinMoment : spinMoment ≠ 0 := by
    have hnonneg (l : ι) : 0 ≤ radius * (preload l * (inward l ⬝ᵥ inward l)) :=
      mul_nonneg hradius.le (mul_nonneg (hpos l).le
        (Finset.sum_nonneg fun k _ => mul_self_nonneg (inward l k)))
    have hself : 0 < inward i ⬝ᵥ inward i :=
      lt_of_le_of_ne (Finset.sum_nonneg fun k _ => mul_self_nonneg (inward i k))
        (fun hz => hNonzero (dotProduct_self_eq_zero.mp hz.symm))
    have hsum : 0 < ∑ l, radius * (preload l * (inward l ⬝ᵥ inward l)) :=
      (mul_pos hradius (mul_pos (hpos i) hself)).trans_le
        (Finset.single_le_sum (fun l _ => hnonneg l) (Finset.mem_univ i))
    have he : spinMoment = -(∑ l, radius * (preload l * (inward l ⬝ᵥ inward l))) := by
      simp only [spinMoment, hspinTerm, Finset.sum_neg_distrib]
    exact he.symm ▸ (neg_ne_zero.mpr hsum.ne')
  have hnormal (load : ι → ℝ) :
      Fintype.linearCombination ℝ (fun l => planarFinger origin (point l) (inward l)) load =
        (Fintype.linearCombination ℝ inward load, 0) := by
    have htorque (l : ι) : planarMomentMap origin (point l) (inward l) = 0 := by
      rw [planarMomentMap_radial origin (point l) (inward l) radius (hradial l)]
      ring
    have hterm (l : ι) : load l • planarFinger origin (point l) (inward l) =
        (load l • inward l, (0 : ℝ)) := by
      change (load l • inward l, load l • planarMomentMap origin (point l) (inward l)) = _
      rw [htorque, smul_zero]
    rw [Fintype.linearCombination_apply, Fintype.linearCombination_apply]
    simp_rw [hterm]
    apply Prod.ext
    · exact map_sum (LinearMap.fst ℝ (Vector 2) ℝ) (fun l => (load l • inward l, 0)) Finset.univ
    · exact (map_sum (LinearMap.snd ℝ (Vector 2) ℝ)
        (fun l => (load l • inward l, (0 : ℝ))) Finset.univ).trans Finset.sum_const_zero
  have hz := hnormal preload
  rw [hzero] at hz
  apply (coulombClosure_iff_unbounded_of_preload
    (fun l => planarFinger origin (point l) (inward l)) (fun l => planarFinger origin (point l))
    (fun l tangent => inward l ⬝ᵥ tangent = 0)
    (fun tangent => Real.sqrt (tangent ⬝ᵥ tangent)) (fun _ => Real.sqrt_nonneg _)
    hμ preload hpos hz).mpr
  intro external
  let target := -external
  let n := inward i
  have hs : n ⬝ᵥ n ≠ 0 := fun he => hNonzero (dotProduct_self_eq_zero.mp he)
  let a := (n ⬝ᵥ target.1) / (n ⬝ᵥ n)
  let t := target.1 - a • n
  let extra : ι → Vector 2 := Pi.single i t
  let load : ι → ℝ := Pi.single i a + (|a| / preload i) • preload
  let extraMoment := ∑ l, planarMomentMap origin (point l) (extra l)
  let factor := (target.2 - extraMoment) / spinMoment
  have hload (l : ι) : 0 ≤ load l := by
    by_cases hl : l = i
    · subst l
      change 0 ≤ Pi.single (M := fun _ : ι => ℝ) i a i + (|a| / preload i) * preload i
      rw [Pi.single_eq_same, div_mul_cancel₀ _ (hpos i).ne']
      linarith [neg_le_abs a]
    · change 0 ≤ Pi.single (M := fun _ : ι => ℝ) i a l + (|a| / preload i) * preload l
      rw [Pi.single_eq_of_ne hl, zero_add]
      exact mul_nonneg (div_nonneg (abs_nonneg _) (hpos i).le) (hpos l).le
  have hExtraTangent (l : ι) : inward l ⬝ᵥ extra l = 0 := by
    by_cases hl : l = i
    · subst l
      change n ⬝ᵥ Pi.single (M := fun _ : ι => Vector 2) i t i = 0
      rw [Pi.single_eq_same]
      dsimp only [t, a]
      rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ hs, sub_self]
    · change inward l ⬝ᵥ Pi.single (M := fun _ : ι => Vector 2) i t l = 0
      rw [Pi.single_eq_of_ne hl, dotProduct_zero]
  refine ⟨load, fun l => extra l + factor • spin l, hload, ?_, ?_⟩
  · intro l
    rw [dotProduct_add, dotProduct_smul, hExtraTangent, hSpinTangent, smul_zero, add_zero]
  · have hforce : Fintype.linearCombination ℝ inward load = a • n := by
      change Fintype.linearCombination ℝ inward (Pi.single i a + (|a| / preload i) • preload) = _
      rw [map_add, map_smul, hzero, smul_zero, add_zero,
        Fintype.linearCombination_apply_single]
    have hExtraForce : (∑ l, extra l) = t := by simp [extra]
    rw [hnormal, hforce]
    apply Prod.ext
    · change a • n + (LinearMap.fst ℝ (Vector 2) ℝ)
          (∑ l, planarFinger origin (point l) (extra l + factor • spin l)) = target.1
      rw [map_sum]
      change a • n + (∑ l, (extra l + factor • spin l)) = target.1
      rw [Finset.sum_add_distrib, hExtraForce, ← Finset.smul_sum, hSpinForce, smul_zero, add_zero]
      dsimp only [t]
      abel
    · change 0 + (LinearMap.snd ℝ (Vector 2) ℝ)
          (∑ l, planarFinger origin (point l) (extra l + factor • spin l)) = target.2
      rw [map_sum]
      change 0 + (∑ l, planarMomentMap origin (point l) (extra l + factor • spin l)) = target.2
      simp only [zero_add, map_add, map_smul, Finset.sum_add_distrib, ← Finset.smul_sum]
      change extraMoment + factor * spinMoment = target.2
      dsimp only [factor]
      rw [div_mul_cancel₀ _ hSpinMoment]
      ring

universe u

/-- From a collection of available directions whose convex hull contains
zero, select at most dimension plus one actual directions with positive
weights and zero resultant. This is the finite selection used after the
maximal inscribed ball argument. -/
theorem exists_positive_preload_card_le_of_zero_mem_convexHull
    {κ : Type*} {E : Type u} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (inward : κ → E) (hull : (0 : E) ∈ convexHull ℝ (Set.range inward)) :
    ∃ (J : Type u) (_ : Fintype J) (contact : J ↪ κ) (preload : J → ℝ),
      Fintype.card J ≤ Module.finrank ℝ E + 1 ∧ (∀ j, 0 < preload j) ∧
      (∑ j, preload j) = 1 ∧
      Fintype.linearCombination ℝ (fun j => inward (contact j)) preload = 0 := by
  classical
  obtain ⟨J, hJ, dirs, preload, hsubset, hind, hpos, hsum, hzero⟩ :=
    eq_pos_convex_span_of_mem_convexHull hull
  choose idx hidx using fun j => hsubset (Set.mem_range_self j)
  let contact : J ↪ κ :=
    ⟨idx, fun a b hab => hind.injective ((hidx a).symm.trans ((congrArg inward hab).trans (hidx b)))⟩
  have hcard := hind.card_le_finrank_succ.trans
    (Nat.add_le_add_right (Submodule.finrank_le (vectorSpan ℝ (Set.range dirs))) 1)
  refine ⟨J, hJ, contact, preload, hcard, hpos, hsum, ?_⟩
  rw [Fintype.linearCombination_apply]
  change (∑ j, preload j • inward (idx j)) = 0
  simpa only [hidx] using hzero

/-- The planar contact-count conclusion once radial contact normals of an
inscribed circle are known to have zero in their convex hull. -/
theorem exists_planarCoulombClosure_card_le_three_of_radial_hull
    {κ : Type*} (origin : Vector 2) (radius : ℝ) (hradius : 0 < radius)
    (point inward : κ → Vector 2)
    (hradial : ∀ i, point i - origin = -(radius • inward i))
    (hnonzero : ∀ i, inward i ≠ 0)
    (hull : (0 : Vector 2) ∈ convexHull ℝ (Set.range inward)) {μ : ℝ} (hμ : 0 < μ) :
    ∃ (J : Type) (_ : Fintype J) (contact : J ↪ κ),
      Fintype.card J ≤ 3 ∧
      IsPlanarCoulombClosure origin (fun j => point (contact j)) (fun j => inward (contact j)) μ := by
  obtain ⟨J, hJ, contact, preload, hcard, hpos, hsum, hzero⟩ :=
    exists_positive_preload_card_le_of_zero_mem_convexHull inward hull
  have hJne : Nonempty J := by
    rcases isEmpty_or_nonempty J with hEmpty | hne
    · simp at hsum
    · exact hne
  obtain ⟨j⟩ := hJne
  refine ⟨J, hJ, contact, ?_, ?_⟩
  · simpa [Math.Vector, Module.finrank_pi] using hcard
  · exact planarCoulombClosure_of_radial_preload origin radius hradius _ _
      (fun l => hradial (contact l)) preload hpos hzero j (hnonzero (contact j)) hμ

/-- The spatial contact-count conclusion for an inscribed sphere whose
normals positively balance and whose distinct directions are nonparallel.
For unit normals the latter condition excludes antipodal pairs. -/
theorem exists_spatialCoulombClosure_card_le_four_of_radial_hull
    {κ : Type*} (origin : Vector 3) (radius : ℝ) (hradius : 0 < radius)
    (point inward : κ → Vector 3)
    (hradial : ∀ i, point i - origin = -(radius • inward i))
    (hnonzero : ∀ i, inward i ≠ 0)
    (hNoParallel : ∀ i j, inward i ≠ inward j → crossProduct (inward i) (inward j) ≠ 0)
    (hull : (0 : Vector 3) ∈ convexHull ℝ (Set.range inward)) {μ : ℝ} (hμ : 0 < μ) :
    ∃ (J : Type) (_ : Fintype J) (contact : J ↪ κ),
      Fintype.card J ≤ 4 ∧
      IsSpatialCoulombClosure origin (fun j => point (contact j)) (fun j => inward (contact j)) μ := by
  obtain ⟨J, hJ, contact, preload, hcard, hpos, hsum, hzero⟩ :=
    exists_positive_preload_card_le_of_zero_mem_convexHull inward hull
  have hJne : Nonempty J := by
    rcases isEmpty_or_nonempty J with hEmpty | hne
    · simp at hsum
    · exact hne
  obtain ⟨i⟩ := hJne
  have hdiff : ∃ j, inward (contact i) ≠ inward (contact j) := by
    by_contra! he
    have hz : (∑ j, preload j • inward (contact j)) = 0 := by
      simpa only [Fintype.linearCombination_apply] using hzero
    simp_rw [← he _] at hz
    rw [← Finset.sum_smul, hsum, one_smul] at hz
    exact hnonzero (contact i) hz
  obtain ⟨j, hj⟩ := hdiff
  refine ⟨J, hJ, contact, ?_, ?_⟩
  · simpa [Math.Vector, Module.finrank_pi] using hcard
  · exact spatialCoulombClosure_of_radial_preload_and_nonparallel origin radius hradius _ _
      (fun l => hradial (contact l)) preload hpos hzero i j
      (hNoParallel (contact i) (contact j) hj) hμ

end LeanSolid.RigidBody.Grasping
