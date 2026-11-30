module

public import LeanSolid.RigidBody.GraspingSelection
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Geometry.Convex.Cone.Pointed
import Mathlib.Tactic.Linarith

/-! # Separation of contact wrenches and virtual power -/

@[expose] public section

noncomputable section

namespace LeanSolid.RigidBody.Grasping

open LeanSolid.Math Matrix
open scoped NNReal

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem positiveSpanning_iff_mem_hull (wrench : ι → E) :
    IsPositiveSpanning wrench ↔ ∀ x : E, x ∈ PointedCone.hull ℝ (Set.range wrench) := by
  constructor
  · intro h x
    obtain ⟨s, a, ha, rfl⟩ := h x
    refine Submodule.sum_mem _ fun i hi => ?_
    exact (PointedCone.hull ℝ (Set.range wrench)).smul_mem
      (ha i hi) (PointedCone.subset_hull (Set.mem_range_self i))
  · intro h x
    obtain ⟨a, ha⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp (h x)
    exact ⟨a.support, fun i => (a i : ℝ), fun i _ => (a i).property, ha⟩

/-- The separating-functional step of Theorem 2. The available wrenches may
form an infinite family. The separator is nonpositive on every available wrench. -/
theorem not_positiveSpanning_iff_separator [FiniteDimensional ℝ E] (wrench : ι → E) :
    ¬ IsPositiveSpanning wrench ↔
      ∃ f : E →L[ℝ] ℝ, f ≠ 0 ∧ ∀ i, f (wrench i) ≤ 0 := by
  classical
  constructor
  · intro h
    let C := PointedCone.hull ℝ (Set.range wrench)
    have hconvex : Convex ℝ (C : Set E) := C.toConvexCone.convex
    have hclosure : closure (C : Set E) ≠ Set.univ := by
      intro hdense
      have haff : affineSpan ℝ (C : Set E) = ⊤ := by
        have hsub := closure_minimal (subset_affineSpan ℝ (C : Set E))
          (affineSpan ℝ (C : Set E)).isClosed_of_finiteDimensional
        rw [hdense] at hsub
        exact top_le_iff.mp (show (⊤ : AffineSubspace ℝ E) ≤ _ from hsub)
      have hint := hconvex.interior_nonempty_iff_affineSpan_eq_top.mpr haff
      have heq := hconvex.interior_closure_eq_interior_of_nonempty_interior hint
      rw [hdense, interior_univ] at heq
      apply h ((positiveSpanning_iff_mem_hull wrench).mpr ?_)
      intro x
      exact interior_subset (heq ▸ Set.mem_univ x)
    have hout : ∃ x : E, x ∉ closure (C : Set E) := by
      by_contra! hmem
      exact hclosure (Set.eq_univ_of_forall hmem)
    obtain ⟨x, hx⟩ := hout
    obtain ⟨f, u, hu, hux⟩ :=
      geometric_hahn_banach_closed_point hconvex.closure isClosed_closure hx
    have hu0 : 0 < u := by simpa only [map_zero] using hu 0 (subset_closure C.zero_mem)
    refine ⟨f, ?_, ?_⟩
    · intro hzero
      have hfx : f x = 0 := by rw [hzero]; rfl
      linarith
    · intro i
      by_contra! hpos
      let r := (u + 1) / f (wrench i)
      have hr : 0 ≤ r := div_nonneg (by linarith) hpos.le
      have hy : r • wrench i ∈ C :=
        C.smul_mem hr (PointedCone.subset_hull (Set.mem_range_self i))
      have hlt := hu (r • wrench i) (subset_closure hy)
      rw [map_smul, smul_eq_mul] at hlt
      dsimp [r] at hlt
      rw [div_mul_cancel₀ _ hpos.ne'] at hlt
      linarith
  · rintro ⟨f, hf, hside⟩ hspan
    apply hf
    apply ContinuousLinearMap.ext
    intro x
    change f x = 0
    have nonpos (y : E) : f y ≤ 0 := by
      obtain ⟨s, a, ha, rfl⟩ := hspan y
      rw [map_sum]
      exact Finset.sum_nonpos fun i hi => by
        rw [map_smul, smul_eq_mul]
        exact mul_nonpos_of_nonneg_of_nonpos (ha i hi) (hside i)
    have hneg := nonpos (-x)
    rw [map_neg] at hneg
    linarith [nonpos x]

/-- Pairing of a spatial wrench with a rigid velocity, giving virtual power. -/
def twistPower (linear angular : Vector 3) : SpatialWrench →ₗ[ℝ] ℝ where
  toFun w := linear ⬝ᵥ w.1 + angular ⬝ᵥ w.2
  map_add' u v := by
    change linear ⬝ᵥ (u.1 + v.1) + angular ⬝ᵥ (u.2 + v.2) = _
    rw [dotProduct_add, dotProduct_add]
    exact add_add_add_comm _ _ _ _
  map_smul' r w := by
    change linear ⬝ᵥ (r • w.1) + angular ⬝ᵥ (r • w.2) = _
    rw [dotProduct_smul, dotProduct_smul, smul_add]
    rfl

/-- Virtual power at a frictionless contact is the normal force paired with
the velocity of that point, using the same moment origin for the twist. -/
theorem twistPower_spatialFinger (origin point inward linear angular : Vector 3) :
    twistPower linear angular (spatialFinger origin point inward) =
      inward ⬝ᵥ (linear + crossProduct angular (point - origin)) := by
  change linear ⬝ᵥ inward + angular ⬝ᵥ crossProduct (point - origin) inward = _
  rw [dotProduct_add, dotProduct_comm linear inward, triple_product_permutation angular,
    triple_product_permutation (point - origin)]

private theorem linearMap_eq_twistPower (f : SpatialWrench →ₗ[ℝ] ℝ) :
    ∃ linear angular : Vector 3, f = twistPower linear angular := by
  let linear (i : Fin 3) := f (Pi.single i 1, 0)
  let angular (i : Fin 3) := f (0, Pi.single i 1)
  refine ⟨linear, angular, ?_⟩
  apply LinearMap.ext
  intro w
  have first : f (w.1, 0) = linear ⬝ᵥ w.1 := by
    have h := congrArg (f.comp (LinearMap.inl ℝ (Vector 3) (Vector 3)))
      (pi_eq_sum_univ' w.1)
    simpa only [map_sum, map_smul, LinearMap.comp_apply, LinearMap.inl_apply,
      smul_eq_mul, linear, dotProduct, mul_comm] using h
  have second : f (0, w.2) = angular ⬝ᵥ w.2 := by
    have h := congrArg (f.comp (LinearMap.inr ℝ (Vector 3) (Vector 3)))
      (pi_eq_sum_univ' w.2)
    simpa only [map_sum, map_smul, LinearMap.comp_apply, LinearMap.inr_apply,
      smul_eq_mul, angular, dotProduct, mul_comm] using h
  change f w = linear ⬝ᵥ w.1 + angular ⬝ᵥ w.2
  simpa using (map_add f (w.1, 0) (0, w.2)).trans (congrArg₂ (· + ·) first second)

/-- Failure of the spatial positive-spanning condition gives a nonzero rigid
velocity whose normal component has the same weak sign at every contact. -/
theorem exists_oneSided_twist_of_not_positiveSpanning (origin : Vector 3)
    (point inward : ι → Vector 3)
    (h : ¬ IsPositiveSpanning (fun i => spatialFinger origin (point i) (inward i))) :
    ∃ linear angular : Vector 3, (linear ≠ 0 ∨ angular ≠ 0) ∧
      ∀ i, inward i ⬝ᵥ (linear + crossProduct angular (point i - origin)) ≤ 0 := by
  obtain ⟨f, hf, hside⟩ := (not_positiveSpanning_iff_separator _).mp h
  obtain ⟨linear, angular, heq⟩ := linearMap_eq_twistPower f.toLinearMap
  refine ⟨linear, angular, ?_, ?_⟩
  · by_contra! hzero
    apply hf
    apply ContinuousLinearMap.ext
    intro w
    change f.toLinearMap w = 0
    rw [heq, hzero.1, hzero.2]
    change (0 : Vector 3) ⬝ᵥ w.1 + (0 : Vector 3) ⬝ᵥ w.2 = 0
    simp
  · intro i
    rw [← twistPower_spatialFinger, ← heq]
    exact hside i

/-- A nonzero rigid velocity with a one-sided normal component at all
contacts is also sufficient to obstruct positive spanning. -/
theorem not_positiveSpanning_of_oneSided_twist (origin : Vector 3)
    (point inward : ι → Vector 3) (linear angular : Vector 3)
    (hne : linear ≠ 0 ∨ angular ≠ 0)
    (hside : ∀ i, inward i ⬝ᵥ (linear + crossProduct angular (point i - origin)) ≤ 0) :
    ¬ IsPositiveSpanning (fun i => spatialFinger origin (point i) (inward i)) := by
  apply (not_positiveSpanning_iff_separator _).mpr
  let f := (twistPower linear angular).toContinuousLinearMap
  refine ⟨f, ?_, ?_⟩
  · intro hz
    have hvalue (w : SpatialWrench) : twistPower linear angular w = 0 := by
      change f w = 0
      rw [hz]
      rfl
    rcases hne with hl | ha
    · apply hl
      apply dotProduct_self_eq_zero.mp
      simpa [twistPower] using hvalue (linear, 0)
    · apply ha
      apply dotProduct_self_eq_zero.mp
      simpa [twistPower] using hvalue (0, angular)
  · intro i
    change twistPower linear angular (spatialFinger origin (point i) (inward i)) ≤ 0
    rw [twistPower_spatialFinger]
    exact hside i

/-- Theorem 2 reduces the twelve-contact conclusion to ruling out nonzero
rigid velocities with a one-sided normal component at every available contact. -/
theorem exists_spatial_formClosure_card_le_twelve_of_no_oneSided_twist (origin : Vector 3)
    (point inward : ι → Vector 3)
    (h : ∀ linear angular : Vector 3, (linear ≠ 0 ∨ angular ≠ 0) →
      ∃ i, 0 < inward i ⬝ᵥ (linear + crossProduct angular (point i - origin))) :
    ∃ s : Finset ι, s.card ≤ 12 ∧
      IsFormClosure (fun i : s => spatialFinger origin (point i) (inward i)) := by
  apply exists_spatial_formClosure_card_le_twelve
    (fun i => spatialFinger origin (point i) (inward i))
  by_contra hspan
  obtain ⟨linear, angular, hne, hside⟩ :=
    exists_oneSided_twist_of_not_positiveSpanning origin point inward hspan
  obtain ⟨i, hi⟩ := h linear angular hne
  exact (not_lt_of_ge (hside i)) hi

end LeanSolid.RigidBody.Grasping
