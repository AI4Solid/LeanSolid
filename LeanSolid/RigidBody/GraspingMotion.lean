module

public import LeanSolid.RigidBody.GraspingSeparation
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.Linarith

/-! # Bounded trajectories of rigid velocity fields -/

@[expose] public section

noncomputable section

namespace LeanSolid.RigidBody.Grasping

open LeanSolid.Math Matrix

private theorem constant_derivative_nonpos_of_forward_bound {f : ℝ → ℝ} {speed bound : ℝ}
    (h : ∀ t, HasDerivAt f speed t) (hbound : ∀ t, 0 ≤ t → f t ≤ bound) : speed ≤ 0 := by
  by_contra! hpos
  let t := (bound + 1 - f 0) / speed
  have ht : 0 ≤ t := div_nonneg (by linarith [hbound 0 le_rfl]) hpos.le
  have hvalue := hbound t ht
  have constant_derivative_eq_affine {f : ℝ → ℝ} {speed : ℝ}
      (h : ∀ t, HasDerivAt f speed t) (t : ℝ) : f t = f 0 + t * speed := by
    have hzero (s : ℝ) : HasDerivAt (fun u => f u - u * speed) 0 s := by
      have hsub := (h s).sub ((hasDerivAt_id s).mul_const speed)
      change HasDerivAt (fun u => f u - u * speed) (speed - 1 * speed) s at hsub
      simpa only [one_mul, sub_self] using hsub
    have heq := is_const_of_deriv_eq_zero (f := fun u => f u - u * speed)
      (fun s => (hzero s).differentiableAt) (fun s => (hzero s).deriv) t 0
    simpa only [zero_mul, sub_zero, sub_eq_iff_eq_add] using heq
  rw [constant_derivative_eq_affine h] at hvalue
  dsimp only [t] at hvalue
  rw [div_mul_cancel₀ _ hpos.ne'] at hvalue
  linarith

/-- A scalar function bounded on the forward half-line cannot have nonzero
constant derivative. No boundedness at negative times is required. -/
theorem constant_derivative_eq_zero_of_forward_bound {f : ℝ → ℝ} {speed bound : ℝ}
    (h : ∀ t, HasDerivAt f speed t) (hbound : ∀ t, 0 ≤ t → |f t| ≤ bound) :
    speed = 0 := by
  have h₁ := constant_derivative_nonpos_of_forward_bound h
    (fun t ht => (le_abs_self _).trans (hbound t ht))
  have h₂ := constant_derivative_nonpos_of_forward_bound (fun t => (h t).neg)
    (fun t ht => (neg_le_abs _).trans (hbound t ht))
  linarith

/-- The autonomous Cartesian rigid velocity field with moment reference point `origin`. -/
def rigidVelocity (origin linear angular point : Vector 3) : Vector 3 :=
  linear + crossProduct angular (point - origin)

/-- A trajectory of the rigid velocity field, with componentwise derivatives
at all real times. -/
def IsRigidVelocityTrajectory (origin linear angular : Vector 3) (path : ℝ → Vector 3) : Prop :=
  ∀ t i, HasDerivAt (fun s => path s i) (rigidVelocity origin linear angular (path t) i) t

private theorem projection_rate_of_trajectory {origin linear angular direction : Vector 3}
    {path : ℝ → Vector 3} (hpath : IsRigidVelocityTrajectory origin linear angular path)
    (hperp : ∀ x, direction ⬝ᵥ crossProduct angular x = 0) (t : ℝ) :
    HasDerivAt (fun s => direction ⬝ᵥ path s) (direction ⬝ᵥ linear) t := by
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    (hpath t i).const_mul (direction i)
  change HasDerivAt (fun s => direction ⬝ᵥ path s)
    (direction ⬝ᵥ rigidVelocity origin linear angular (path t)) t at hsum
  simpa only [rigidVelocity, dotProduct_add, hperp, add_zero] using hsum

private theorem bounded_projection_of_bounded_trajectory (body : Set (Vector 3))
    (hbounded : Bornology.IsBounded body) (path : ℝ → Vector 3)
    (hmem : ∀ t, 0 ≤ t → path t ∈ body) (direction : Vector 3) :
    ∃ bound : ℝ, ∀ t, 0 ≤ t → |direction ⬝ᵥ path t| ≤ bound := by
  let projection : Vector 3 →ₗ[ℝ] ℝ :=
    { toFun := fun x => direction ⬝ᵥ x
      map_add' := fun x y => dotProduct_add _ _ _
      map_smul' := fun r x => dotProduct_smul r _ _ }
  let continuousProjection := projection.toContinuousLinearMap
  have hb := continuousProjection.lipschitzWith.isBounded_image hbounded
  obtain ⟨bound, hbound⟩ := isBounded_iff_forall_norm_le.mp hb
  refine ⟨bound, fun t ht => ?_⟩
  exact hbound (continuousProjection (path t)) ⟨path t, hmem t ht, rfl⟩

/-- A forward orbit in a bounded body has no drift along the angular axis. -/
theorem axial_drift_eq_zero_of_bounded_trajectory (body : Set (Vector 3))
    (hbounded : Bornology.IsBounded body) (origin linear angular : Vector 3)
    (path : ℝ → Vector 3) (hmem : ∀ t, 0 ≤ t → path t ∈ body)
    (hpath : IsRigidVelocityTrajectory origin linear angular path) :
    angular ⬝ᵥ linear = 0 := by
  obtain ⟨bound, hbound⟩ := bounded_projection_of_bounded_trajectory body hbounded path hmem angular
  exact constant_derivative_eq_zero_of_forward_bound
    (projection_rate_of_trajectory hpath (dot_self_cross angular)) hbound

/-- A nonzero pure translation has no forward orbit in a bounded body. -/
theorem linear_eq_zero_of_bounded_translation (body : Set (Vector 3))
    (hbounded : Bornology.IsBounded body) (origin linear : Vector 3)
    (path : ℝ → Vector 3) (hmem : ∀ t, 0 ≤ t → path t ∈ body)
    (hpath : IsRigidVelocityTrajectory origin linear 0 path) :
    linear = 0 := by
  obtain ⟨bound, hbound⟩ := bounded_projection_of_bounded_trajectory body hbounded path hmem linear
  apply dotProduct_self_eq_zero.mp
  apply constant_derivative_eq_zero_of_forward_bound
    (projection_rate_of_trajectory hpath (direction := linear) ?_) hbound
  intro x
  change linear ⬝ᵥ crossProduct 0 x = 0
  rw [map_zero, LinearMap.zero_apply, dotProduct_zero]

/-- A rigid velocity with zero axial drift and nonzero angular velocity is
a pure rotation after shifting the origin to a point on its axis. -/
theorem exists_rotation_axis_of_zero_axial_drift (origin linear angular : Vector 3)
    (hang : angular ≠ 0) (horth : angular ⬝ᵥ linear = 0) :
    ∃ axisPoint : Vector 3, ∀ point,
      rigidVelocity origin linear angular point = crossProduct angular (point - axisPoint) := by
  let square := angular ⬝ᵥ angular
  have hsquare : square ≠ 0 := fun h => hang (dotProduct_self_eq_zero.mp h)
  let offset := square⁻¹ • crossProduct angular linear
  have hoffset : crossProduct angular offset = -linear := by
    unfold offset
    rw [map_smul, cross_cross_eq_smul_sub_smul', horth, zero_smul, zero_sub,
      smul_neg, smul_smul]
    change -((square⁻¹ * square) • linear) = -linear
    rw [inv_mul_cancel₀ hsquare, one_smul]
  refine ⟨origin + offset, fun point => ?_⟩
  rw [rigidVelocity, sub_add_eq_sub_sub,
    map_sub (crossProduct angular) (point - origin) offset, hoffset, sub_neg_eq_add, add_comm]

/-- In a bounded body, a nonzero rigid velocity field admitting a full orbit
must be rotation about an axis. This is the boundedness step for Theorem 2. -/
theorem exists_rotation_axis_of_bounded_trajectory (body : Set (Vector 3))
    (hbounded : Bornology.IsBounded body) (origin linear angular : Vector 3)
    (hnonzero : linear ≠ 0 ∨ angular ≠ 0)
    (path : ℝ → Vector 3) (hmem : ∀ t, 0 ≤ t → path t ∈ body)
    (hpath : IsRigidVelocityTrajectory origin linear angular path) :
    angular ≠ 0 ∧ ∃ axisPoint : Vector 3, ∀ point,
      rigidVelocity origin linear angular point = crossProduct angular (point - axisPoint) := by
  have hang : angular ≠ 0 := by
    intro hz
    subst angular
    have hl := linear_eq_zero_of_bounded_translation body hbounded origin linear path hmem hpath
    exact hnonzero.elim (fun h => h hl) (fun h => h rfl)
  exact ⟨hang, exists_rotation_axis_of_zero_axial_drift origin linear angular hang
    (axial_drift_eq_zero_of_bounded_trajectory body hbounded origin linear angular path hmem hpath)⟩

/-- If one-sided contact velocities admit a forward orbit in the bounded body,
failure of positive spanning gives a one-sided pure rotation about an axis.
The orbit hypothesis is explicit so it can be discharged by a boundary theorem. -/
theorem exists_oneSided_rotation_of_not_positiveSpanning {ι : Type*}
    (body : Set (Vector 3)) (hbounded : Bornology.IsBounded body)
    (origin : Vector 3) (point inward : ι → Vector 3)
    (horbit : ∀ linear angular : Vector 3, (linear ≠ 0 ∨ angular ≠ 0) →
      (∀ i, inward i ⬝ᵥ rigidVelocity origin linear angular (point i) ≤ 0) →
      ∃ path : ℝ → Vector 3, (∀ t, 0 ≤ t → path t ∈ body) ∧
        IsRigidVelocityTrajectory origin linear angular path)
    (h : ¬ IsPositiveSpanning (fun i => spatialFinger origin (point i) (inward i))) :
    ∃ axisPoint angular : Vector 3, angular ≠ 0 ∧
      ∀ i, inward i ⬝ᵥ crossProduct angular (point i - axisPoint) ≤ 0 := by
  obtain ⟨linear, angular, hne, hside⟩ :=
    exists_oneSided_twist_of_not_positiveSpanning origin point inward h
  obtain ⟨path, hmem, hpath⟩ := horbit linear angular hne hside
  obtain ⟨hang, axisPoint, haxis⟩ :=
    exists_rotation_axis_of_bounded_trajectory body hbounded origin linear angular
      hne path hmem hpath
  refine ⟨axisPoint, angular, hang, fun i => ?_⟩
  rw [← haxis]
  exact hside i

end LeanSolid.RigidBody.Grasping
