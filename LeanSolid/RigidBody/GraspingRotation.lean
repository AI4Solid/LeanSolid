module

public import LeanSolid.RigidBody.GraspingBoundary
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Explicit trajectories and rotational symmetry -/

@[expose] public section

noncomputable section

namespace LeanSolid.RigidBody.Grasping

open LeanSolid.Math Matrix

/-- Euclidean magnitude of the angular velocity in Cartesian coordinates. -/
def angularSpeed (angular : Vector 3) : ℝ := Real.sqrt (angular ⬝ᵥ angular)

private theorem angular_dot_self_nonneg (angular : Vector 3) : 0 ≤ angular ⬝ᵥ angular :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (angular i)

theorem angularSpeed_pos {angular : Vector 3} (h : angular ≠ 0) :
    0 < angularSpeed angular := by
  apply Real.sqrt_pos_of_pos
  exact lt_of_le_of_ne (angular_dot_self_nonneg angular)
    (fun hzero => h (dotProduct_self_eq_zero.mp hzero.symm))

/-- Orthogonal projection of the displacement onto the angular axis. -/
def axialPart (angular displacement : Vector 3) : Vector 3 :=
  ((angular ⬝ᵥ displacement) / (angular ⬝ᵥ angular)) • angular

/-- Rodrigues orbit with signed time `t` and angular velocity `angular`.
The angular velocity is assumed nonzero in the trajectory and period theorems. -/
def rotationOrbit (axisPoint angular point : Vector 3) (t : ℝ) : Vector 3 :=
  let r := point - axisPoint
  let p := axialPart angular r
  let s := angularSpeed angular
  axisPoint + p + Real.cos (s * t) • (r - p) +
    (Real.sin (s * t) / s) • crossProduct angular r

@[simp]
theorem rotationOrbit_zero (axisPoint angular point : Vector 3) :
    rotationOrbit axisPoint angular point 0 = point := by
  simp only [rotationOrbit, mul_zero, Real.cos_zero, one_smul, Real.sin_zero, zero_div,
    zero_smul, add_zero]
  abel

/-- Changing the angular direction reverses the time in a Rodrigues orbit. -/
theorem rotationOrbit_neg_angular (origin angular point : Vector 3) (t : ℝ) :
    rotationOrbit origin (-angular) point t = rotationOrbit origin angular point (-t) := by
  have hspeed : angularSpeed (-angular) = angularSpeed angular := by
    simp only [angularSpeed, neg_dotProduct, dotProduct_neg, neg_neg]
  have haxial (v : Vector 3) : axialPart (-angular) v = axialPart angular v := by
    simp only [axialPart, neg_dotProduct, dotProduct_neg, neg_neg, neg_div, neg_smul, smul_neg]
  simp only [rotationOrbit, hspeed, haxial, mul_neg, Real.cos_neg, Real.sin_neg,
    neg_div, map_neg, LinearMap.neg_apply, neg_smul, smul_neg]

/-- The Rodrigues orbit solves the rigid-body equation for a pure rotation. -/
theorem rotationOrbit_isTrajectory (axisPoint angular point : Vector 3) (hω : angular ≠ 0) :
    IsRigidVelocityTrajectory axisPoint 0 angular (rotationOrbit axisPoint angular point) := by
  intro t i
  let r := point - axisPoint
  let p := axialPart angular r
  let s := angularSpeed angular
  have hs : s ≠ 0 := (angularSpeed_pos hω).ne'
  have hsquare : s ^ 2 = angular ⬝ᵥ angular :=
    Real.sq_sqrt (angular_dot_self_nonneg angular)
  have hd (u : ℝ) : HasDerivAt (fun t : ℝ => s * t) s u := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id u).const_mul s
  have hcos := (Real.hasDerivAt_cos (s * t)).comp t (hd t)
  have hsin := (Real.hasDerivAt_sin (s * t)).comp t (hd t)
  have hrate := (((hasDerivAt_const t (axisPoint i + p i)).add
    (hcos.mul_const ((r - p) i))).add
    ((hsin.div_const s).mul_const (crossProduct angular r i)))
  have hcrossP : crossProduct angular p = 0 := by
    simp [p, axialPart, map_smul, cross_self]
  have hcrossR : crossProduct angular (r - p) = crossProduct angular r := by
    rw [map_sub, hcrossP, sub_zero]
  have hdouble : crossProduct angular (crossProduct angular r) = -(s ^ 2 • (r - p)) := by
    rw [cross_cross_eq_smul_sub_smul', hsquare,
      smul_sub (angular ⬝ᵥ angular) r p, neg_sub]
    have hn : angular ⬝ᵥ angular ≠ 0 := fun he => hω (dotProduct_self_eq_zero.mp he)
    unfold p axialPart
    rw [smul_smul, mul_div_cancel₀ _ hn]
  have hrelative : rotationOrbit axisPoint angular point t - axisPoint =
      p + Real.cos (s * t) • (r - p) +
        (Real.sin (s * t) / s) • crossProduct angular r := by
    change axisPoint + p + _ + _ - axisPoint = _
    abel
  have hvel : rigidVelocity axisPoint 0 angular (rotationOrbit axisPoint angular point t) =
      Real.cos (s * t) • crossProduct angular r -
        (Real.sin (s * t) * s) • (r - p) := by
    rw [rigidVelocity, zero_add, hrelative, map_add, map_add, map_smul, map_smul,
      hcrossP, zero_add, hcrossR, hdouble, smul_neg, smul_smul, ← sub_eq_add_neg]
    congr 2
    field_simp
  change HasDerivAt (fun u => rotationOrbit axisPoint angular point u i) _ t at hrate
  rw [hvel]
  refine hrate.congr_deriv ?_
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  field_simp
  ring

/-- A nonzero angular velocity gives a positive full-turn period. -/
theorem rotationOrbit_periodic (axisPoint angular point : Vector 3) (hω : angular ≠ 0) :
    Function.Periodic (rotationOrbit axisPoint angular point)
      (2 * Real.pi / angularSpeed angular) := by
  intro t
  have hs := (angularSpeed_pos hω).ne'
  have hangle : angularSpeed angular * (t + 2 * Real.pi / angularSpeed angular) =
      angularSpeed angular * t + 2 * Real.pi := by
    rw [mul_add, mul_div_cancel₀ _ hs]
  simp only [rotationOrbit, hangle, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- Every constant rigid velocity field has a trajectory through each initial
point. The nonzero angular case combines a Rodrigues orbit with axial drift. -/
theorem exists_rigidVelocityTrajectory (origin linear angular start : Vector 3) :
    ∃ path : ℝ → Vector 3,
      path 0 = start ∧ IsRigidVelocityTrajectory origin linear angular path := by
  by_cases hω : angular = 0
  · subst angular
    refine ⟨fun t => start + t • linear, by simp, fun t i => ?_⟩
    have h := (hasDerivAt_const t (start i)).add ((hasDerivAt_id t).mul_const (linear i))
    change HasDerivAt (fun s => (start + s • linear) i) _ t at h
    simpa only [zero_add, one_mul, rigidVelocity, map_zero, LinearMap.zero_apply, add_zero] using h
  · let drift := axialPart angular linear
    let transverse := linear - drift
    have hdenom : angular ⬝ᵥ angular ≠ 0 := fun hz => hω (dotProduct_self_eq_zero.mp hz)
    have hortho : angular ⬝ᵥ transverse = 0 := by
      dsimp only [transverse, drift, axialPart]
      rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ hdenom, sub_self]
    obtain ⟨axisPoint, haxis⟩ := exists_rotation_axis_of_zero_axial_drift
      origin transverse angular hω hortho
    let orbit := rotationOrbit axisPoint angular start
    let path (t : ℝ) := orbit t + t • drift
    have hcross : crossProduct angular drift = 0 := by
      simp only [drift, axialPart, map_smul, cross_self, smul_zero]
    have hv (t : ℝ) : rigidVelocity origin linear angular (path t) =
        rigidVelocity axisPoint 0 angular (orbit t) + drift := by
      have hshift : path t - origin = (orbit t - origin) + t • drift := by
        dsimp only [path]
        abel
      rw [rigidVelocity, rigidVelocity, zero_add, hshift, map_add, map_smul, hcross,
        smul_zero, add_zero, ← haxis, rigidVelocity]
      dsimp only [transverse]
      abel
    refine ⟨path, by simp [path, orbit], fun t i => ?_⟩
    have h := (rotationOrbit_isTrajectory axisPoint angular start hω t i).add
      ((hasDerivAt_id t).mul_const (drift i))
    change HasDerivAt (fun s => path s i)
      (rigidVelocity axisPoint 0 angular (orbit t) i + 1 * drift i) t at h
    simpa only [hv, Pi.add_apply, one_mul] using h

/-- A positive period extends forward membership of an orbit to all real times. -/
theorem mem_of_forward_mem_of_periodic {E : Type*} {path : ℝ → E} {period : ℝ}
    (hperiod : 0 < period) (h : Function.Periodic path period)
    {body : Set E} (hforward : ∀ t, 0 ≤ t → path t ∈ body) (t : ℝ) :
    path t ∈ body := by
  obtain ⟨n, hn⟩ := exists_nat_ge (-t / period)
  have hnonneg : 0 ≤ t + (n : ℝ) * period := by
    have hshift := (div_le_iff₀ hperiod).mp hn
    linarith
  rw [← h.nat_mul n t]
  exact hforward _ hnonneg

private theorem rotation_trajectory_unique (axisPoint angular : Vector 3)
    {p q : ℝ → Vector 3}
    (hp : IsRigidVelocityTrajectory axisPoint 0 angular p)
    (hq : IsRigidVelocityTrajectory axisPoint 0 angular q)
    (hstart : p 0 = q 0) (t : ℝ) : p t = q t := by
  let delta (s : ℝ) := p s - q s
  let energy (s : ℝ) := delta s ⬝ᵥ delta s
  have hdiff (s : ℝ) (i : Fin 3) :
      HasDerivAt (fun u => delta u i) (crossProduct angular (delta s) i) s := by
    have h := (hp s i).sub (hq s i)
    have he : rigidVelocity axisPoint 0 angular (p s) -
        rigidVelocity axisPoint 0 angular (q s) = crossProduct angular (delta s) := by
      simp only [rigidVelocity, zero_add, delta, map_sub]
      abel
    change HasDerivAt (fun u => delta u i)
      ((rigidVelocity axisPoint 0 angular (p s) -
        rigidVelocity axisPoint 0 angular (q s)) i) s at h
    rwa [he] at h
  have hzero (s : ℝ) : HasDerivAt energy 0 s := by
    have h := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => (hdiff s i).mul (hdiff s i)
    change HasDerivAt energy _ s at h
    refine h.congr_deriv ?_
    calc
      _ = 2 * (delta s ⬝ᵥ crossProduct angular (delta s)) := by
        rw [dotProduct, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = 0 := by rw [dot_cross_self, mul_zero]
  have he := is_const_of_deriv_eq_zero (f := energy)
    (fun s => (hzero s).differentiableAt) (fun s => (hzero s).deriv) t 0
  have hzeroStart : energy 0 = 0 := by simp [energy, delta, hstart]
  exact sub_eq_zero.mp (dotProduct_self_eq_zero.mp (he.trans hzeroStart))

/-- Successive rotations about the same axis add their time parameters. -/
theorem rotationOrbit_add (axisPoint angular point : Vector 3) (hω : angular ≠ 0)
    (t s : ℝ) :
    rotationOrbit axisPoint angular point (t + s) =
      rotationOrbit axisPoint angular (rotationOrbit axisPoint angular point s) t := by
  have hp : IsRigidVelocityTrajectory axisPoint 0 angular
      (fun u => rotationOrbit axisPoint angular point (u + s)) := by
    intro u i
    have h := (rotationOrbit_isTrajectory axisPoint angular point hω (u + s) i).comp u
      ((hasDerivAt_id u).add_const s)
    change HasDerivAt (fun v => rotationOrbit axisPoint angular point (v + s) i)
      (rigidVelocity axisPoint 0 angular (rotationOrbit axisPoint angular point (u + s)) i * 1)
      u at h
    simpa only [mul_one] using h
  apply rotation_trajectory_unique axisPoint angular hp
    (rotationOrbit_isTrajectory axisPoint angular _ hω) _ t
  simp

/-- The defining sublevel set is invariant under all rotations of the orbit
when the chosen pure rotation field meets the boundary hypotheses. -/
theorem rotationOrbit_mem_sublevel_iff
    (axisPoint angular : Vector 3) (hω : angular ≠ 0)
    (level : Vector 3 → ℝ) (normal : Vector 3 → Vector 3 →L[ℝ] ℝ)
    (hlevel : ∀ x, HasFDerivAt level (normal x) x)
    (L : NNReal) (C : ℝ)
    (hL : LipschitzWith L (fun x => normal x (rigidVelocity axisPoint 0 angular x)))
    (hboundary : ∀ x, level x = 0 → normal x (rigidVelocity axisPoint 0 angular x) ≤ 0)
    (hdistance : ∀ x, 0 < level x →
      ∃ y, level y = 0 ∧ dist x y ≤ C * level x)
    (x : Vector 3) (t : ℝ) :
    level (rotationOrbit axisPoint angular x t) ≤ 0 ↔ level x ≤ 0 := by
  have allTimes (y : Vector 3) (hy : level y ≤ 0) (s : ℝ) :
      level (rotationOrbit axisPoint angular y s) ≤ 0 := by
    have hp : 0 < 2 * Real.pi / angularSpeed angular :=
      div_pos (mul_pos zero_lt_two Real.pi_pos) (angularSpeed_pos hω)
    apply mem_of_forward_mem_of_periodic hp (rotationOrbit_periodic axisPoint angular y hω)
      (body := {x | level x ≤ 0}) _ s
    apply rigidTrajectory_stays_in_sublevel axisPoint 0 angular _
      (rotationOrbit_isTrajectory axisPoint angular y hω) level normal hlevel L C hL
      hboundary hdistance
    simpa using hy
  refine ⟨fun hx => ?_, fun hx => allTimes x hx t⟩
  have hr := allTimes (rotationOrbit axisPoint angular x t) hx (-t)
  rw [← rotationOrbit_add axisPoint angular x hω, neg_add_cancel, rotationOrbit_zero] at hr
  exact hr

/-- If a regular defining sublevel set is not invariant about a specified
axis, its available normals have axial moments of both signs. The proof
uses the two orientations of that axis, not the absence of all symmetries. -/
theorem exists_opposite_axial_moments_of_sublevel_not_axisymmetric {ι : Type*}
    (origin axis : Vector 3) (haxis : axis ≠ 0) (point inward : ι → Vector 3)
    (level : Vector 3 → ℝ) (D : Vector 3 → Vector 3 →L[ℝ] ℝ)
    (hlevel : ∀ x, HasFDerivAt level (D x) x)
    (hcontact : ∀ x, level x = 0 →
      ∃ i, point i = x ∧ ∃ scale : ℝ, 0 < scale ∧
        ∀ v, D x v = -(scale * (inward i ⬝ᵥ v)))
    (C : ℝ) (hdistance : ∀ x, 0 < level x →
      ∃ y, level y = 0 ∧ dist x y ≤ C * level x)
    (Lforward Lreverse : NNReal)
    (hLforward : LipschitzWith Lforward (fun x => D x (rigidVelocity origin 0 axis x)))
    (hLreverse : LipschitzWith Lreverse (fun x => D x (rigidVelocity origin 0 (-axis) x)))
    (hNoSym : ¬ ∀ x t, level (rotationOrbit origin axis x t) ≤ 0 ↔ level x ≤ 0) :
    (∃ i, 0 < axis ⬝ᵥ torque origin (point i) (inward i)) ∧
      (∃ i, axis ⬝ᵥ torque origin (point i) (inward i) < 0) := by
  have haxial (i : ι) :
      axis ⬝ᵥ torque origin (point i) (inward i) =
        inward i ⬝ᵥ crossProduct axis (point i - origin) := by
    rw [torque, triple_product_permutation axis, triple_product_permutation (point i - origin)]
  constructor
  · by_contra! hsign
    have hboundary (x : Vector 3) (hx : level x = 0) :
        D x (rigidVelocity origin 0 (-axis) x) ≤ 0 := by
      obtain ⟨i, hi, c, hc, he⟩ := hcontact x hx
      rw [he, rigidVelocity, zero_add, map_neg, LinearMap.neg_apply, dotProduct_neg,
        mul_neg, neg_neg, ← hi, ← haxial]
      exact mul_nonpos_of_nonneg_of_nonpos hc.le (hsign i)
    have hs := rotationOrbit_mem_sublevel_iff origin (-axis) (neg_ne_zero.mpr haxis)
      level D hlevel Lreverse C hLreverse hboundary hdistance
    apply hNoSym
    intro x t
    simpa only [rotationOrbit_neg_angular, neg_neg] using hs x (-t)
  · by_contra! hsign
    have hboundary (x : Vector 3) (hx : level x = 0) :
        D x (rigidVelocity origin 0 axis x) ≤ 0 := by
      obtain ⟨i, hi, c, hc, he⟩ := hcontact x hx
      rw [he, rigidVelocity, zero_add, ← hi, ← haxial]
      exact neg_nonpos.mpr (mul_nonneg hc.le (hsign i))
    exact hNoSym (rotationOrbit_mem_sublevel_iff origin axis haxis
      level D hlevel Lforward C hLforward hboundary hdistance)

/-- Under the defining-function hypotheses, failure of positive spanning
implies setwise symmetry under every rotation about a nonzero axis. -/
theorem exists_sublevel_rotation_symmetry_of_not_positiveSpanning {ι : Type*}
    (origin : Vector 3) (point inward : ι → Vector 3)
    (level : Vector 3 → ℝ) (normal : Vector 3 → Vector 3 →L[ℝ] ℝ)
    (hlevel : ∀ x, HasFDerivAt level (normal x) x)
    (hcontact : ∀ x, level x = 0 →
      ∃ i, point i = x ∧ ∃ scale : ℝ, 0 < scale ∧
        ∀ v, normal x v = -(scale * (inward i ⬝ᵥ v)))
    (C : ℝ) (hdistance : ∀ x, 0 < level x →
      ∃ y, level y = 0 ∧ dist x y ≤ C * level x)
    (hbounded : Bornology.IsBounded {x | level x ≤ 0})
    (hnonempty : ∃ x, level x ≤ 0)
    (hRate : ∀ linear angular : Vector 3,
      ∃ L : NNReal, LipschitzWith L (fun x => normal x (rigidVelocity origin linear angular x)))
    (h : ¬ IsPositiveSpanning (fun i => spatialFinger origin (point i) (inward i))) :
    ∃ axisPoint angular : Vector 3, angular ≠ 0 ∧
      ∀ x t, level (rotationOrbit axisPoint angular x t) ≤ 0 ↔ level x ≤ 0 := by
  have hflow (linear angular : Vector 3) :
      ∃ (path : ℝ → Vector 3) (L : NNReal),
        IsRigidVelocityTrajectory origin linear angular path ∧ level (path 0) ≤ 0 ∧
        LipschitzWith L (fun x => normal x (rigidVelocity origin linear angular x)) := by
    obtain ⟨x, hx⟩ := hnonempty
    obtain ⟨path, hstart, hp⟩ := exists_rigidVelocityTrajectory origin linear angular x
    obtain ⟨L, hL⟩ := hRate linear angular
    exact ⟨path, L, hp, hstart ▸ hx, hL⟩
  obtain ⟨axisPoint, angular, hω, hside⟩ :=
    exists_oneSided_rotation_of_sublevel_contact_normals origin point inward level normal hlevel
      hcontact C hdistance hbounded hflow h
  let translation := crossProduct (-angular) (origin - axisPoint)
  have hfield (x : Vector 3) :
      rigidVelocity origin translation (-angular) x = rigidVelocity axisPoint 0 (-angular) x := by
    rw [rigidVelocity, rigidVelocity, zero_add]
    unfold translation
    rw [← map_add]
    congr 1
    abel
  obtain ⟨L, hL⟩ := hRate translation (-angular)
  simp only [hfield] at hL
  have hboundary (x : Vector 3) (hx : level x = 0) :
      normal x (rigidVelocity axisPoint 0 (-angular) x) ≤ 0 := by
    obtain ⟨i, hi, scale, hscale, hnormal⟩ := hcontact x hx
    rw [hnormal, rigidVelocity, zero_add, map_neg, LinearMap.neg_apply,
      dotProduct_neg, mul_neg, neg_neg, ← hi]
    exact mul_nonpos_of_nonneg_of_nonpos hscale.le (hside i)
  exact ⟨axisPoint, -angular, neg_ne_zero.mpr hω,
    rotationOrbit_mem_sublevel_iff axisPoint (-angular) (neg_ne_zero.mpr hω)
      level normal hlevel L C hL hboundary hdistance⟩

end LeanSolid.RigidBody.Grasping
