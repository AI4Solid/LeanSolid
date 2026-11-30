module

public import LeanSolid.RigidBody.GraspingFriction
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A small-friction obstruction from a missing simplex face -/

@[expose] public section

noncomputable section

namespace LeanSolid.RigidBody.Grasping

open LeanSolid.Math Matrix
open scoped RealInnerProductSpace

variable {ι κ E W T : Type*} [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [AddCommGroup W] [Module ℝ W]

/-- The force component along a missing simplex normal obstructs Coulomb
closure when friction is too weak. Only force balance is needed for this
obstruction, so the moment components of the contacts are unrestricted. -/
theorem not_coulombClosure_of_oneSided_unit_normals
    (normal : ι → W) (tangent : ι → T → W) (admissible : ι → T → Prop)
    (size : T → ℝ) (force : W →ₗ[ℝ] E) (hforce : Function.Surjective force)
    (axis : E) (direction : ι → E) (tangentForce : T → E)
    (hAxis : ‖axis‖ = 1) (hUnit : ∀ i, ‖direction i‖ = 1)
    (hNormal : ∀ i, force (normal i) = direction i)
    (hTangent : ∀ i v, force (tangent i v) = tangentForce v)
    (hPerp : ∀ i v, admissible i v → ⟪direction i, tangentForce v⟫ = 0)
    (hSize : ∀ v, ‖tangentForce v‖ ≤ size v)
    (σ μ : ℝ) (hσ : 0 ≤ σ) (hAngle : ∀ i, ⟪axis, direction i⟫ = -σ)
    (hThreshold : μ * Real.sqrt (1 - σ ^ 2) ≤ σ) :
    ¬ IsCoulombClosure normal tangent admissible size μ := by
  intro h
  obtain ⟨external, hext⟩ := hforce (-axis)
  obtain ⟨load, slip, hload, hAdmissible, hBound, hBalance⟩ := h external
  let proj := (innerₛₗ ℝ axis).comp force
  have hTangentialProjection (i : ι) :
      ⟪axis, tangentForce (slip i)⟫ ≤ Real.sqrt (1 - σ ^ 2) * size (slip i) := by
    let transverse := axis + σ • direction i
    have hnormSq : ‖transverse‖ ^ 2 = 1 - σ ^ 2 := by
      dsimp only [transverse]
      rw [norm_add_sq_real, real_inner_smul_right, hAngle, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg hσ, hAxis, hUnit]
      ring
    have hnorm : ‖transverse‖ = Real.sqrt (1 - σ ^ 2) := by
      rw [← hnormSq, Real.sqrt_sq (norm_nonneg _)]
    have he : ⟪transverse, tangentForce (slip i)⟫ = ⟪axis, tangentForce (slip i)⟫ := by
      dsimp only [transverse]
      rw [inner_add_left, real_inner_smul_left, hPerp i _ (hAdmissible i), mul_zero, add_zero]
    rw [← he, ← hnorm]
    exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hSize _) (norm_nonneg _))
  have hterm (i : ι) : proj (load i • normal i) + proj (tangent i (slip i)) ≤ 0 := by
    change ⟪axis, force (load i • normal i)⟫ + ⟪axis, force (tangent i (slip i))⟫ ≤ 0
    rw [map_smul, hNormal, hTangent, real_inner_smul_right, hAngle]
    have hh := (hTangentialProjection i).trans
      (mul_le_mul_of_nonneg_left (hBound i) (Real.sqrt_nonneg _))
    have hcap : Real.sqrt (1 - σ ^ 2) * (μ * load i) ≤ σ * load i := by
      rw [← mul_assoc, mul_comm (Real.sqrt (1 - σ ^ 2)) μ]
      exact mul_le_mul_of_nonneg_right hThreshold (hload i)
    have hp := hh.trans hcap
    linarith only [hp, mul_neg (load i) σ, mul_comm (load i) σ]
  have htotal := congrArg proj hBalance
  rw [Fintype.linearCombination_apply, map_add, map_sum, map_sum, ← Finset.sum_add_distrib] at htotal
  have hone : proj (-external) = 1 := by
    change ⟪axis, force (-external)⟫ = 1
    rw [map_neg, hext, neg_neg, real_inner_self_eq_norm_sq, hAxis, one_pow]
  rw [hone] at htotal
  have hz : (∑ i, (proj (load i • normal i) + proj (tangent i (slip i)))) ≤ 0 :=
    Finset.sum_nonpos (fun i _ => hterm i)
  rw [htotal] at hz
  exact (not_le_of_gt zero_lt_one) hz

/-- A family of contacts using fewer sides than a regular simplex has a
missing face normal. The corresponding force obstruction proves the
small-friction lower bound for the simplex normal model. -/
theorem not_coulombClosure_of_fewer_simplex_faces [Fintype κ]
    (normal : ι → W) (tangent : ι → T → W) (admissible : ι → T → Prop)
    (size : T → ℝ) (force : W →ₗ[ℝ] E) (hforce : Function.Surjective force)
    (faceNormal : κ → E) (face : ι → κ) (tangentForce : T → E)
    (hcard : Fintype.card ι < Fintype.card κ)
    (hUnit : ∀ k, ‖faceNormal k‖ = 1)
    (hNormal : ∀ i, force (normal i) = faceNormal (face i))
    (hTangent : ∀ i v, force (tangent i v) = tangentForce v)
    (hPerp : ∀ i v, admissible i v → ⟪faceNormal (face i), tangentForce v⟫ = 0)
    (hSize : ∀ v, ‖tangentForce v‖ ≤ size v)
    (σ μ : ℝ) (hσ : 0 ≤ σ)
    (hAngle : ∀ j k, j ≠ k → ⟪faceNormal j, faceNormal k⟫ = -σ)
    (hThreshold : μ * Real.sqrt (1 - σ ^ 2) ≤ σ) :
    ¬ IsCoulombClosure normal tangent admissible size μ := by
  classical
  have hn : ¬Function.Surjective face := fun h => (not_le_of_gt hcard)
    (Fintype.card_le_of_surjective face h)
  have hm : ∃ k : κ, ∀ i, face i ≠ k := by
    by_contra! h
    exact hn h
  obtain ⟨k, hk⟩ := hm
  exact not_coulombClosure_of_oneSided_unit_normals normal tangent admissible size
    force hforce (faceNormal k) (fun i => faceNormal (face i)) tangentForce
    (hUnit k) (fun i => hUnit (face i)) hNormal hTangent hPerp hSize σ μ hσ
    (fun i => hAngle k (face i) (hk i).symm) hThreshold

private theorem not_cartesian_coulombClosure_of_fewer_simplex_faces
    {n : ℕ} {M : Type*} [AddCommGroup M] [Module ℝ M] [Fintype κ]
    (inward : ι → Vector n) (moment : ι → Vector n → M)
    (faceNormal : κ → Vector n) (face : ι → κ)
    (hcard : Fintype.card ι < Fintype.card κ)
    (hface : ∀ i, inward i = faceNormal (face i))
    (hUnit : ∀ k, faceNormal k ⬝ᵥ faceNormal k = 1)
    (σ μ : ℝ) (hσ : 0 ≤ σ)
    (hAngle : ∀ j k, j ≠ k → faceNormal j ⬝ᵥ faceNormal k = -σ)
    (hThreshold : μ * Real.sqrt (1 - σ ^ 2) ≤ σ) :
    ¬ IsCoulombClosure (fun i => (inward i, moment i (inward i)))
      (fun i t => (t, moment i t)) (fun i t => inward i ⬝ᵥ t = 0)
      (fun t => Real.sqrt (t ⬝ᵥ t)) μ := by
  let e := (EuclideanSpace.equiv (Fin n) ℝ).symm
  let proj : Vector n × M →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    e.toLinearEquiv.toLinearMap.comp (LinearMap.fst ℝ (Vector n) M)
  have hInner (u v : Vector n) : ⟪e u, e v⟫ = u ⬝ᵥ v := by
    simp [e, PiLp.inner_apply, dotProduct, mul_comm]
  have hNorm (v : Vector n) : ‖e v‖ = Real.sqrt (v ⬝ᵥ v) := by
    rw [← hInner, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  apply not_coulombClosure_of_fewer_simplex_faces _ _ _ _ proj
    (fun v => ⟨(e.symm v, 0), e.apply_symm_apply v⟩)
    (fun k => e (faceNormal k)) face e hcard
  · intro k
    rw [hNorm, hUnit, Real.sqrt_one]
  · intro i
    change e (inward i) = e (faceNormal (face i))
    rw [hface]
  · exact fun _ _ => rfl
  · intro i v hv
    rw [hInner, ← hface]
    exact hv
  · exact fun v => (hNorm v).le
  · exact hσ
  · intro j k hne
    rw [hInner, hAngle j k hne]
  · exact hThreshold

/-- Three inward unit face directions of an equilateral triangle. -/
def equilateralInwardNormal : Fin 3 → Vector 2 :=
  ![![1, 0], ![-1 / 2, Real.sqrt 3 / 2], ![-1 / 2, -(Real.sqrt 3 / 2)]]

/-- Four inward unit face directions of a regular tetrahedron. -/
def tetrahedralInwardNormal : Fin 4 → Vector 3 :=
  let a := (Real.sqrt 3)⁻¹
  ![![a, a, a], ![a, -a, -a], ![-a, a, -a], ![-a, -a, a]]

private theorem inv_sqrt_three_sq : ((Real.sqrt 3)⁻¹ : ℝ)^2 = 1 / 3 := by
  rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  norm_num

/-- The planar worst-case lower bound. Every contact uses one of the three
face normals of an equilateral triangle, including a choice of adjacent
face normal when a contact is at a corner. -/
theorem not_planarCoulombClosure_of_fewer_than_three_equilateral_contacts
    (origin : Vector 2) (point inward : ι → Vector 2) (face : ι → Fin 3)
    (hface : ∀ i, inward i = equilateralInwardNormal (face i))
    (hcard : Fintype.card ι < 3) {μ : ℝ} (hμ : μ ≤ 1 / Real.sqrt 3) :
    ¬ IsPlanarCoulombClosure origin point inward μ := by
  have hcap : μ * Real.sqrt (1 - (1 / 2 : ℝ)^2) ≤ 1 / 2 := by
    have hp := (le_div_iff₀ (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3))).mp hμ
    rw [show 1 - (1 / 2 : ℝ)^2 = 3 / 4 by norm_num,
      Real.sqrt_div (by norm_num), show Real.sqrt (4 : ℝ) = 2 by
        rw [show (4 : ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]]
    linarith [show μ * (Real.sqrt 3 / 2) = (μ * Real.sqrt 3) / 2 by ring]
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have hunit (i : Fin 3) :
      equilateralInwardNormal i ⬝ᵥ equilateralInwardNormal i = 1 := by
    fin_cases i <;>
      simp [equilateralInwardNormal, dotProduct, Fin.sum_univ_two] <;> nlinarith
  have hpair (i j : Fin 3) (h : i ≠ j) :
      equilateralInwardNormal i ⬝ᵥ equilateralInwardNormal j = -(1 / 2 : ℝ) := by
    fin_cases i <;> fin_cases j <;> (try contradiction) <;>
      simp [equilateralInwardNormal, dotProduct, Fin.sum_univ_two] <;> nlinarith
  exact not_cartesian_coulombClosure_of_fewer_simplex_faces inward
    (fun i f => (planarFinger origin (point i) f).2) equilateralInwardNormal face
    (by simpa using hcard) hface hunit (1 / 2) μ (by norm_num) hpair hcap

/-- The spatial worst-case lower bound for a regular tetrahedron under
the face-normal contact rule. -/
theorem not_spatialCoulombClosure_of_fewer_than_four_tetrahedral_contacts
    (origin : Vector 3) (point inward : ι → Vector 3) (face : ι → Fin 4)
    (hface : ∀ i, inward i = tetrahedralInwardNormal (face i))
    (hcard : Fintype.card ι < 4) {μ : ℝ} (hμ : μ ≤ 1 / Real.sqrt 8) :
    ¬ IsSpatialCoulombClosure origin point inward μ := by
  have hcap : μ * Real.sqrt (1 - (1 / 3 : ℝ)^2) ≤ 1 / 3 := by
    have hp := (le_div_iff₀ (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 8))).mp hμ
    rw [show 1 - (1 / 3 : ℝ)^2 = 8 / 9 by norm_num,
      Real.sqrt_div (by norm_num), show Real.sqrt (9 : ℝ) = 3 by
        rw [show (9 : ℝ) = 3^2 by norm_num, Real.sqrt_sq (by norm_num)]]
    linarith [show μ * (Real.sqrt 8 / 3) = (μ * Real.sqrt 8) / 3 by ring]
  have hunit (i : Fin 4) :
      tetrahedralInwardNormal i ⬝ᵥ tetrahedralInwardNormal i = 1 := by
    fin_cases i <;> simp [tetrahedralInwardNormal, dotProduct, Fin.sum_univ_three] <;>
      nlinarith [inv_sqrt_three_sq]
  have hpair (i j : Fin 4) (h : i ≠ j) :
      tetrahedralInwardNormal i ⬝ᵥ tetrahedralInwardNormal j = -(1 / 3 : ℝ) := by
    fin_cases i <;> fin_cases j <;> (try contradiction) <;>
      simp [tetrahedralInwardNormal, dotProduct, Fin.sum_univ_three] <;>
      nlinarith [inv_sqrt_three_sq]
  exact not_cartesian_coulombClosure_of_fewer_simplex_faces inward
    (fun i f => (spatialFinger origin (point i) f).2) tetrahedralInwardNormal face
    (by simpa using hcard) hface hunit (1 / 3) μ (by norm_num) hpair hcap

end LeanSolid.RigidBody.Grasping
