module

public import LeanSolid.RigidBody.Definitions
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Positive wrench combinations for frictionless grasping -/

@[expose] public section

noncomputable section

namespace LeanSolid.RigidBody.Grasping

open LeanSolid.Math Matrix

variable {ι W : Type*} [Fintype ι] [AddCommGroup W] [Module ℝ W]

/-- Every external wrench is balanced by strictly positive contact strengths. -/
def IsFormClosure (wrench : ι → W) : Prop :=
  ∀ external : W, ∃ strength : ι → ℝ, (∀ i, 0 < strength i) ∧
    Fintype.linearCombination ℝ wrench strength = -external

/-- A grasp has form closure exactly when arbitrary signed combinations span the
wrench space and there is a strictly positive combination with zero wrench. -/
theorem isFormClosure_iff (wrench : ι → W) :
    IsFormClosure wrench ↔
      Function.Surjective (Fintype.linearCombination ℝ wrench) ∧
        ∃ preload : ι → ℝ, (∀ i, 0 < preload i) ∧
          Fintype.linearCombination ℝ wrench preload = 0 := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro target
      obtain ⟨strength, _, hstrength⟩ := h (-target)
      exact ⟨strength, by simpa only [neg_neg] using hstrength⟩
    · simpa only [neg_zero] using h 0
  · rintro ⟨hsurj, preload, hpos, hpreload⟩ external
    obtain ⟨coeff, hcoeff⟩ := hsurj (-external)
    let scale : ℝ := 1 + ∑ j, |coeff j| / preload j
    refine ⟨coeff + scale • preload, ?_, ?_⟩
    · intro i
      have hle : |coeff i| / preload i ≤ ∑ j, |coeff j| / preload j :=
        Finset.single_le_sum (fun j _ => div_nonneg (abs_nonneg _) (hpos j).le)
          (Finset.mem_univ i)
      have hlt : |coeff i| / preload i < scale := by
        dsimp [scale]
        linarith
      have hmul := (div_lt_iff₀ (hpos i)).mp hlt
      change 0 < coeff i + scale * preload i
      linarith [neg_le_abs (coeff i)]
    · rw [map_add, map_smul, hcoeff, hpreload, smul_zero, add_zero]

/-- Allowing zero-strength contacts for particular loads gives the same
form-closure criterion. -/
theorem isFormClosure_iff_nonnegative (wrench : ι → W) :
    IsFormClosure wrench ↔
      ∀ external : W, ∃ strength : ι → ℝ, (∀ i, 0 ≤ strength i) ∧
        Fintype.linearCombination ℝ wrench strength = -external := by
  constructor
  · intro h external
    obtain ⟨strength, hpos, hbalance⟩ := h external
    exact ⟨strength, fun i => (hpos i).le, hbalance⟩
  · intro h
    apply (isFormClosure_iff wrench).mpr
    let A := Fintype.linearCombination ℝ wrench
    let uniform : ι → ℝ := fun _ => 1
    obtain ⟨balance, hnonneg, hbalance⟩ := h (A uniform)
    refine ⟨?_, balance + uniform, ?_, ?_⟩
    · intro target
      obtain ⟨strength, _, hstrength⟩ := h (-target)
      exact ⟨strength, by simpa only [neg_neg] using hstrength⟩
    · intro i
      change 0 < balance i + 1
      linarith [hnonneg i]
    · change A (balance + uniform) = 0
      change A balance = -A uniform at hbalance
      rw [map_add, hbalance, neg_add_cancel]

/-- The combination step in Lemma 5. Positive representations of opposite
wrenches give a positive preload on the union. If the first family spans the
wrench space, the combined family has form closure. -/
theorem formClosure_of_opposite_combinations {κ : Type*} [Fintype κ]
    (left : ι → W) (right : κ → W) (target : W)
    (hspan : Function.Surjective (Fintype.linearCombination ℝ left))
    (a : ι → ℝ) (b : κ → ℝ) (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (hleft : Fintype.linearCombination ℝ left a = target)
    (hright : Fintype.linearCombination ℝ right b = -target) :
    IsFormClosure (Sum.elim left right) := by
  apply (isFormClosure_iff _).mpr
  refine ⟨?_, Sum.elim a b, ?_, ?_⟩
  · intro load
    obtain ⟨coeff, hcoeff⟩ := hspan load
    refine ⟨Sum.elim coeff (fun _ => 0), ?_⟩
    simpa [Fintype.linearCombination_apply, Fintype.sum_sum_type] using hcoeff
  · intro i
    cases i with
    | inl i => exact ha i
    | inr i => exact hb i
  · have hsum := congrArg₂ (· + ·) hleft hright
    simpa [Fintype.linearCombination_apply, Fintype.sum_sum_type] using hsum

/-- A positive spanning family in positive dimension has at least one more
generator than the dimension of its wrench space. -/
theorem finrank_lt_card_of_formClosure [Module.Finite ℝ W] {wrench : ι → W}
    (h : IsFormClosure wrench) (hdim : 0 < Module.finrank ℝ W) :
    Module.finrank ℝ W < Fintype.card ι := by
  let A := Fintype.linearCombination ℝ wrench
  obtain ⟨hsurj, preload, hpos, hpreload⟩ := (isFormClosure_iff wrench).mp h
  have hrange : LinearMap.range A = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hrank := A.finrank_range_add_finrank_ker
  rw [hrange, finrank_top, Module.finrank_pi] at hrank
  have hcard : 0 < Fintype.card ι := by omega
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp hcard
  have hker : 1 ≤ Module.finrank ℝ (LinearMap.ker A) := by
    apply Submodule.one_le_finrank_iff.mpr
    intro hbot
    have hmem : preload ∈ LinearMap.ker A := LinearMap.mem_ker.mpr hpreload
    rw [hbot, Submodule.mem_bot] at hmem
    exact (hpos i).ne' (congrFun hmem i)
  omega

/-- A wrench in the plane has two force components and one moment component. -/
abbrev PlanarWrench := Vector 2 × ℝ

/-- A spatial wrench has three force and three moment components. -/
abbrev SpatialWrench := Vector 3 × Vector 3

/-- Force and moment per unit strength of a planar frictionless contact. -/
def planarFinger (origin point inward : Vector 2) : PlanarWrench :=
  (inward, (point 0 - origin 0) * inward 1 - (point 1 - origin 1) * inward 0)

/-- Force and moment per unit strength of a spatial frictionless contact. -/
def spatialFinger (origin point inward : Vector 3) : SpatialWrench :=
  (inward, torque origin point inward)

/-- At least four planar wrenches are needed for form closure. -/
theorem four_le_card_of_planar_formClosure {wrench : ι → PlanarWrench}
    (h : IsFormClosure wrench) : 4 ≤ Fintype.card ι := by
  have hd : Module.finrank ℝ PlanarWrench = 3 := by
    norm_num [PlanarWrench, Math.Vector, Module.finrank_prod, Module.finrank_pi, Module.finrank_self]
  have hb := finrank_lt_card_of_formClosure h (by rw [hd]; decide)
  omega

/-- At least seven spatial wrenches are needed for form closure. -/
theorem seven_le_card_of_spatial_formClosure {wrench : ι → SpatialWrench}
    (h : IsFormClosure wrench) : 7 ≤ Fintype.card ι := by
  have hd : Module.finrank ℝ SpatialWrench = 6 := by
    norm_num [SpatialWrench, Math.Vector, Module.finrank_prod, Module.finrank_pi]
  have hb := finrank_lt_card_of_formClosure h (by rw [hd]; decide)
  omega

/-- If every contact normal is orthogonal to the infinitesimal motion about a
nonzero axis, the fingers cannot resist a pure moment about that axis. -/
theorem not_formClosure_of_axis_tangent (origin axis : Vector 3) (haxis : axis ≠ 0)
    (point inward : ι → Vector 3)
    (htangent : ∀ i, inward i ⬝ᵥ crossProduct axis (point i - origin) = 0) :
    ¬ IsFormClosure (fun i => spatialFinger origin (point i) (inward i)) := by
  intro h
  let axialMoment : SpatialWrench →ₗ[ℝ] ℝ :=
    { toFun := fun w => axis ⬝ᵥ w.2
      map_add' := fun u v => dotProduct_add _ _ _
      map_smul' := fun r w => dotProduct_smul r _ _ }
  obtain ⟨strength, _, hstrength⟩ := h (-(0, axis))
  have hzero (i : ι) : axialMoment (spatialFinger origin (point i) (inward i)) = 0 := by
    change axis ⬝ᵥ crossProduct (point i - origin) (inward i) = 0
    rw [triple_product_permutation axis, triple_product_permutation (point i - origin)]
    exact htangent i
  have hprojection := congrArg axialMoment hstrength
  rw [neg_neg, Fintype.linearCombination_apply, map_sum] at hprojection
  simp only [map_smul, hzero, smul_zero, Finset.sum_const_zero] at hprojection
  exact haxis (dotProduct_self_eq_zero.mp hprojection.symm)

/-- For a contact on a differentiable boundary level set, a curve of constant
level has velocity perpendicular to the normal covector. -/
theorem contact_normal_dot_eq_zero_of_boundary_curve
    {point inward velocity : Vector 3} {curve : ℝ → Vector 3} {level : Vector 3 → ℝ}
    {normalDerivative : Vector 3 →L[ℝ] ℝ}
    (hpoint : curve 0 = point)
    (hcurve : ∀ j, HasDerivAt (fun t => curve t j) (velocity j) 0)
    (hlevel : HasFDerivAt level normalDerivative point)
    (hnormal : ∀ v, normalDerivative v = inward ⬝ᵥ v)
    (hconstant : ∀ t, level (curve t) = level point) :
    inward ⬝ᵥ velocity = 0 := by
  have hc : HasDerivAt curve velocity 0 := hasDerivAt_pi.mpr hcurve
  have hrate := hlevel.comp_hasDerivAt_of_eq 0 hc hpoint.symm
  have heq : (fun t => level (curve t)) = fun _ => level point := funext hconstant
  change HasDerivAt (fun t => level (curve t)) (normalDerivative velocity) 0 at hrate
  rw [heq, hnormal] at hrate
  exact hrate.unique (hasDerivAt_const 0 (level point))

/-- Boundary-preserving rotation curves rule out closure when their normal
covectors are witnessed by differentiable boundary level functions. -/
theorem not_formClosure_of_rotation_curves
    (origin axis : Vector 3) (haxis : axis ≠ 0) (point inward : ι → Vector 3)
    (hboundary : ∀ i, ∃ (curve : ℝ → Vector 3) (level : Vector 3 → ℝ)
        (normalDerivative : Vector 3 →L[ℝ] ℝ),
      curve 0 = point i ∧
      (∀ j, HasDerivAt (fun t => curve t j) (crossProduct axis (point i - origin) j) 0) ∧
      HasFDerivAt level normalDerivative (point i) ∧
      (∀ v, normalDerivative v = inward i ⬝ᵥ v) ∧
      (∀ t, level (curve t) = level (point i))) :
    ¬ IsFormClosure (fun i => spatialFinger origin (point i) (inward i)) := by
  apply not_formClosure_of_axis_tangent origin axis haxis point inward
  intro i
  obtain ⟨curve, level, derivative, hp, hc, hl, hn, hz⟩ := hboundary i
  exact contact_normal_dot_eq_zero_of_boundary_curve hp hc hl hn hz

end LeanSolid.RigidBody.Grasping
