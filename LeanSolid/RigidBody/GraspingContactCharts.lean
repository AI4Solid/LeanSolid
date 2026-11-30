module

public import LeanSolid.RigidBody.GraspingSeven
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

/-! # Seven-contact construction from local surface charts -/

@[expose] public section

noncomputable section

namespace LeanSolid.RigidBody.Grasping

open LeanSolid.Math Matrix
open scoped Topology

/-- The Cartesian cross product as a continuous bilinear map. -/
def continuousCrossProduct : Vector 3 →L[ℝ] Vector 3 →L[ℝ] Vector 3 :=
  LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap.comp
      (crossProduct : Vector 3 →ₗ[ℝ] Vector 3 →ₗ[ℝ] Vector 3))

private theorem continuousCrossProduct_apply (u v : Vector 3) :
    continuousCrossProduct u v = crossProduct u v := rfl

/-- At a sphere contact with inward direction `n`, the moment derivative is
the negative cross product of `n` with the adjusted tangent derivative. -/
def sphereContactMomentDerivative {Chart : Type*}
    [NormedAddCommGroup Chart] [NormedSpace ℝ Chart]
    (n : Vector 3) (radius : ℝ) (pointRate normalRate : Chart →L[ℝ] Vector 3) :
    Chart →L[ℝ] Vector 3 :=
  (-continuousCrossProduct n).comp (pointRate + radius • normalRate)

/-- Product rule for the moment map at an inscribed-sphere contact. The
inward normal points from the contact toward the sphere center. -/
theorem hasFDerivAt_sphereContactMoment {Chart : Type*}
    [NormedAddCommGroup Chart] [NormedSpace ℝ Chart]
    (origin : Vector 3) (radius : ℝ) (point inward : Chart → Vector 3)
    (contact : Chart) (pointRate normalRate : Chart →L[ℝ] Vector 3)
    (hp : HasFDerivAt point pointRate contact) (hn : HasFDerivAt inward normalRate contact)
    (hradial : point contact - origin = -(radius • inward contact)) :
    HasFDerivAt (fun x => torque origin (point x) (inward x))
      (sphereContactMomentDerivative (inward contact) radius pointRate normalRate) contact := by
  have h := continuousCrossProduct.hasFDerivAt_of_bilinear (hp.sub_const origin) hn
  change HasFDerivAt (fun x => torque origin (point x) (inward x)) _ contact at h
  have heq :
      continuousCrossProduct.precompR Chart (point contact - origin) normalRate +
        continuousCrossProduct.precompL Chart pointRate (inward contact) =
        sphereContactMomentDerivative (inward contact) radius pointRate normalRate := by
    apply ContinuousLinearMap.ext
    intro v
    change continuousCrossProduct (point contact - origin) (normalRate v) +
        continuousCrossProduct (pointRate v) (inward contact) =
      -continuousCrossProduct (inward contact) (pointRate v + radius • normalRate v)
    rw [continuousCrossProduct_apply, continuousCrossProduct_apply, continuousCrossProduct_apply,
      hradial, map_neg, map_smul, LinearMap.neg_apply, LinearMap.smul_apply, map_add, map_smul,
      ← cross_anticomm (inward contact) (pointRate v)]
    abel
  rwa [heq] at h

/-- The corrected nondegeneracy condition for the first-order sphere-contact
argument. If the adjusted derivative reaches the tangent plane, then so
does the moment derivative. -/
theorem sphereContactMomentDerivative_reaches_tangent {Chart : Type*}
    [NormedAddCommGroup Chart] [NormedSpace ℝ Chart]
    (n : Vector 3) (hne : n ≠ 0) (radius : ℝ)
    (pointRate normalRate : Chart →L[ℝ] Vector 3)
    (hAdjusted : ∀ u : Vector 3, n ⬝ᵥ u = 0 →
      ∃ d, (pointRate + radius • normalRate) d = u)
    (v : Vector 3) (hv : n ⬝ᵥ v = 0) :
    v ∈ LinearMap.range (sphereContactMomentDerivative n radius pointRate normalRate).toLinearMap := by
  let square := n ⬝ᵥ n
  have hsquare : square ≠ 0 := fun hz => hne (dotProduct_self_eq_zero.mp hz)
  let u := square⁻¹ • crossProduct n v
  have hu : n ⬝ᵥ u = 0 := by
    dsimp only [u]
    rw [dotProduct_smul, dot_self_cross, smul_zero]
  obtain ⟨d, hd⟩ := hAdjusted u hu
  refine ⟨d, ?_⟩
  change -continuousCrossProduct n ((pointRate + radius • normalRate) d) = v
  rw [hd, continuousCrossProduct_apply]
  dsimp only [u]
  rw [map_smul, cross_cross_eq_smul_sub_smul', hv, zero_smul, zero_sub,
    smul_neg, neg_neg, smul_smul]
  change (square⁻¹ * square) • v = v
  rw [inv_mul_cancel₀ hsquare, one_smul]

private theorem first_three_forces_span (force : Fin 3 ⊕ Unit → Vector 3)
    (hforce : IsFormClosure force) :
    Function.Surjective (Fintype.linearCombination ℝ (fun i : Fin 3 => force (Sum.inl i))) := by
  obtain ⟨hsurj, preload, hpos, hzero⟩ := (isFormClosure_iff force).mp hforce
  intro target
  obtain ⟨a, ha⟩ := hsurj target
  let c := a (Sum.inr ()) / preload (Sum.inr ())
  let coeff : Fin 3 ⊕ Unit → ℝ := a - c • preload
  have hcoeff : Fintype.linearCombination ℝ force coeff = target := by
    rw [show coeff = a - c • preload from rfl, map_sub, map_smul, ha, hzero, smul_zero, sub_zero]
  have hend : coeff (Sum.inr ()) = 0 := by
    change a (Sum.inr ()) - c * preload (Sum.inr ()) = 0
    dsimp only [c]
    rw [div_mul_cancel₀ _ (hpos (Sum.inr ())).ne', sub_self]
  refine ⟨fun i => coeff (Sum.inl i), ?_⟩
  have hend' : coeff (Sum.inr (default : Unit)) = 0 := hend
  simpa only [Fintype.linearCombination_apply, Fintype.sum_sum_type,
    Fintype.sum_unique, hend', zero_smul, add_zero] using hcoeff

private theorem triple_ne_zero_of_three_forces_span (f : Fin 3 → Vector 3)
    (hf : Function.Surjective (Fintype.linearCombination ℝ f)) :
    f 0 ⬝ᵥ crossProduct (f 1) (f 2) ≠ 0 := by
  let A := Fintype.linearCombination ℝ f
  have hinj : Function.Injective A :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := A) (by rfl)).mpr hf
  intro hz
  rw [triple_product_eq_det] at hz
  obtain ⟨a, ha, haz⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hz
  have hm (i j : Fin 3) : (![f 0, f 1, f 2] : Matrix (Fin 3) (Fin 3) ℝ) i j = f i j := by
    fin_cases i <;> rfl
  have hA : A a = 0 := by
    funext j
    simpa only [Matrix.vecMul, dotProduct, hm, A, Fintype.linearCombination_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun haz j
  exact ha (hinj (hA.trans (map_zero A).symm))

/-- Each paired moment direction is normal to its associated force. Using
cyclic cross products makes the three moment directions span when the forces
span. -/
def tangentMomentDirections (f : Fin 3 → Vector 3) : Fin 3 → Vector 3 :=
  ![crossProduct (f 0) (f 1), crossProduct (f 1) (f 2), crossProduct (f 2) (f 0)]

theorem tangentMomentDirections_span (f : Fin 3 → Vector 3)
    (hf : Function.Surjective (Fintype.linearCombination ℝ f)) :
    Function.Surjective (Fintype.linearCombination ℝ (tangentMomentDirections f)) := by
  let A := Fintype.linearCombination ℝ (tangentMomentDirections f)
  let T := f 0 ⬝ᵥ crossProduct (f 1) (f 2)
  have hT : T ≠ 0 := triple_ne_zero_of_three_forces_span f hf
  have h1 : f 1 ⬝ᵥ crossProduct (f 2) (f 0) = T :=
    (triple_product_permutation (f 0) (f 1) (f 2)).symm
  have h2 : f 2 ⬝ᵥ crossProduct (f 0) (f 1) = T :=
    (triple_product_permutation (f 1) (f 2) (f 0)).symm.trans h1
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := A) (by rfl)).mp
  apply LinearMap.ker_eq_bot.mp
  apply bot_unique
  intro a ha
  change a = 0
  have hz : A a = 0 := LinearMap.mem_ker.mp ha
  have hpair (i : Fin 3) : f i ⬝ᵥ A a = 0 := by rw [hz, dotProduct_zero]
  have ha0 : a 0 * T = 0 := by
    simpa [A, Fintype.linearCombination_apply, Fin.sum_univ_three, tangentMomentDirections,
      dotProduct_add, dotProduct_smul, dot_self_cross, dot_cross_self, h2] using hpair 2
  have ha1 : a 1 * T = 0 := by
    simpa [A, Fintype.linearCombination_apply, Fin.sum_univ_three, tangentMomentDirections,
      dotProduct_add, dotProduct_smul, dot_self_cross, dot_cross_self, T] using hpair 0
  have ha2 : a 2 * T = 0 := by
    simpa [A, Fintype.linearCombination_apply, Fin.sum_univ_three, tangentMomentDirections,
      dotProduct_add, dotProduct_smul, dot_self_cross, dot_cross_self, h1] using hpair 1
  funext i
  fin_cases i
  · exact (mul_eq_zero.mp ha0).resolve_right hT
  · exact (mul_eq_zero.mp ha1).resolve_right hT
  · exact (mul_eq_zero.mp ha2).resolve_right hT

/-- A local chart model of the nondegenerate tetrahedral case of Theorem 3.
Four initial contact forces form a force closure and have zero initial moments.
At the first three contacts, the derivative of the moment map reaches every
direction perpendicular to the associated force. The conclusion supplies
actual contact curves and form closure at all sufficiently small nonzero times. -/
theorem exists_sevenContactCurves_of_tangent_moment_range
    {Chart : Type*} [NormedAddCommGroup Chart] [NormedSpace ℝ Chart]
    (origin : Vector 3)
    (point inward : (Fin 3 ⊕ Unit) → Chart → Vector 3)
    (contact : (Fin 3 ⊕ Unit) → Chart)
    (momentDerivative : Fin 3 → Chart →L[ℝ] Vector 3)
    (hforce : IsFormClosure (fun i => inward i (contact i)))
    (hcontinuous : ∀ i, ContinuousAt (inward i) (contact i))
    (hzero : ∀ i, torque origin (point i (contact i)) (inward i (contact i)) = 0)
    (hderiv : ∀ i : Fin 3, HasFDerivAt
      (fun x => torque origin (point (.inl i) x) (inward (.inl i) x))
      (momentDerivative i) (contact (.inl i)))
    (hrange : ∀ (i : Fin 3) (v : Vector 3), inward (.inl i) (contact (.inl i)) ⬝ᵥ v = 0 →
      v ∈ LinearMap.range (momentDerivative i).toLinearMap) :
    ∃ curve : Fin 3 → ℝ → Chart, (∀ i, curve i 0 = contact (.inl i)) ∧
      ∀ᶠ t in 𝓝[≠] (0 : ℝ), IsFormClosure
        (Sum.elim
          (fun i => spatialFinger origin (point (.inl i) (curve i t)) (inward (.inl i) (curve i t)))
          (Sum.elim
            (fun i => spatialFinger origin (point (.inl i) (curve i (-t))) (inward (.inl i) (curve i (-t))))
            (fun j => spatialFinger origin (point (.inr j) (contact (.inr j)))
              (inward (.inr j) (contact (.inr j))))) : PairedContactIndex → SpatialWrench) := by
  classical
  let force (i : Fin 3 ⊕ Unit) := inward i (contact i)
  let f (i : Fin 3) := force (.inl i)
  let moment := tangentMomentDirections f
  have hm := tangentMomentDirections_span f (first_three_forces_span force hforce)
  have htangent (i : Fin 3) : f i ⬝ᵥ moment i = 0 := by
    fin_cases i <;> exact dot_self_cross _ _
  choose direction hdirection using fun i : Fin 3 =>
    (LinearMap.mem_range.mp (hrange i (moment i) (htangent i)))
  let curve (i : Fin 3) (t : ℝ) : Chart := contact (.inl i) + t • direction i
  have hcurve0 (i : Fin 3) : curve i 0 = contact (.inl i) := by simp [curve]
  have hcurveRate (i : Fin 3) : HasDerivAt (curve i) (direction i) 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).smul_const (direction i)).const_add (contact (.inl i))
    change HasDerivAt (curve i) (1 • direction i) 0 at h
    simpa only [one_smul] using h
  have hMoment (i : Fin 3) : HasDerivAt
      (fun t => torque origin (point (.inl i) (curve i t)) (inward (.inl i) (curve i t)))
      (moment i) 0 := by
    have h := (hderiv i).comp_hasDerivAt_of_eq 0 (hcurveRate i) (hcurve0 i).symm
    exact h.congr_deriv (hdirection i)
  have hcurveCont (i : Fin 3) : ContinuousAt (curve i) 0 := (hcurveRate i).continuousAt
  let actual (t : ℝ) : PairedContactIndex → SpatialWrench :=
    Sum.elim
      (fun i => spatialFinger origin (point (.inl i) (curve i t)) (inward (.inl i) (curve i t)))
      (Sum.elim
        (fun i => spatialFinger origin (point (.inl i) (curve i (-t))) (inward (.inl i) (curve i (-t))))
        (fun j => spatialFinger origin (point (.inr j) (contact (.inr j)))
          (inward (.inr j) (contact (.inr j)))))
  refine ⟨curve, hcurve0, ?_⟩
  apply eventually_formClosure_of_paired_first_order_moments actual force moment hforce hm
  · rintro (i | i | j)
    · exact (hcontinuous (.inl i)).comp_of_eq (hcurveCont i) (hcurve0 i)
    · exact (hcontinuous (.inl i)).comp_of_eq
        ((hcurveCont i).comp_of_eq continuous_neg.continuousAt (neg_zero : -(0 : ℝ) = 0))
        (by rw [neg_zero, hcurve0])
    · exact continuousAt_const
  · rintro (i | i | j)
    · change inward (.inl i) (curve i 0) = force (.inl i)
      rw [hcurve0]
    · change inward (.inl i) (curve i (-0)) = force (.inl i)
      rw [neg_zero, hcurve0]
    · rfl
  · rintro (i | i | j)
    · change torque origin (point (.inl i) (curve i 0)) (inward (.inl i) (curve i 0)) = 0
      rw [hcurve0]
      exact hzero _
    · change torque origin (point (.inl i) (curve i (-0))) (inward (.inl i) (curve i (-0))) = 0
      rw [neg_zero, hcurve0]
      exact hzero _
    · exact hzero _
  · rintro (i | i | j)
    · exact hMoment i
    · have h := (hMoment i).scomp_of_eq 0 (hasDerivAt_neg' 0) (neg_zero : -(0 : ℝ) = 0).symm
      change HasDerivAt (fun t => (actual t (.inr (.inl i))).2) _ 0 at h
      simpa only [one_smul, neg_smul, pairedContactWrench, Sum.elim_inr, Sum.elim_inl]
        using h
    · exact hasDerivAt_const 0 _

/-- The seven-contact result for four sphere contacts with nondegenerate
adjusted derivatives at the first three. The derivative hypothesis is
strictly about the surface data at the contacts. -/
theorem exists_sevenContactCurves_of_nondegenerate_sphere_contacts
    {Chart : Type*} [NormedAddCommGroup Chart] [NormedSpace ℝ Chart]
    (origin : Vector 3) (radius : ℝ)
    (point inward : (Fin 3 ⊕ Unit) → Chart → Vector 3)
    (contact : (Fin 3 ⊕ Unit) → Chart)
    (pointRate normalRate : (Fin 3 ⊕ Unit) → Chart →L[ℝ] Vector 3)
    (hforce : IsFormClosure (fun i => inward i (contact i)))
    (hp : ∀ i, HasFDerivAt (point i) (pointRate i) (contact i))
    (hn : ∀ i, HasFDerivAt (inward i) (normalRate i) (contact i))
    (hradial : ∀ i, point i (contact i) - origin = -(radius • inward i (contact i)))
    (hAdjusted : ∀ (i : Fin 3) (u : Vector 3),
      inward (.inl i) (contact (.inl i)) ⬝ᵥ u = 0 →
      ∃ d, (pointRate (.inl i) + radius • normalRate (.inl i)) d = u) :
    ∃ curve : Fin 3 → ℝ → Chart, (∀ i, curve i 0 = contact (.inl i)) ∧
      ∀ᶠ t in 𝓝[≠] (0 : ℝ), IsFormClosure
        (Sum.elim
          (fun i => spatialFinger origin (point (.inl i) (curve i t)) (inward (.inl i) (curve i t)))
          (Sum.elim
            (fun i => spatialFinger origin (point (.inl i) (curve i (-t))) (inward (.inl i) (curve i (-t))))
            (fun j => spatialFinger origin (point (.inr j) (contact (.inr j)))
              (inward (.inr j) (contact (.inr j))))) : PairedContactIndex → SpatialWrench) := by
  let D (i : Fin 3) := sphereContactMomentDerivative (inward (.inl i) (contact (.inl i)))
    radius (pointRate (.inl i)) (normalRate (.inl i))
  apply exists_sevenContactCurves_of_tangent_moment_range origin point inward contact
    D hforce (fun i => (hn i).continuousAt)
  · intro i
    rw [torque, hradial i, map_neg, map_smul, LinearMap.neg_apply, LinearMap.smul_apply,
      cross_self, smul_zero, neg_zero]
  · intro i
    exact hasFDerivAt_sphereContactMoment origin radius (point (.inl i)) (inward (.inl i))
      (contact (.inl i)) (pointRate (.inl i)) (normalRate (.inl i)) (hp (.inl i)) (hn (.inl i))
      (hradial (.inl i))
  · intro i v hv
    have hne : inward (.inl i) (contact (.inl i)) ≠ 0 := by
      let f (j : Fin 3) := inward (.inl j) (contact (.inl j))
      have hspan := first_three_forces_span (fun j => inward j (contact j)) hforce
      have hinj : Function.Injective (Fintype.linearCombination ℝ f) :=
        (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by rfl)).mpr hspan
      have hind := linearIndependent_iff_injective_fintypeLinearCombination.mpr hinj
      exact hind.ne_zero i
    exact sphereContactMomentDerivative_reaches_tangent _
      hne radius _ _ (hAdjusted i) v hv

end LeanSolid.RigidBody.Grasping
