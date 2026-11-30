module

public import LeanSolid.RigidBody.GraspingMotion
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Forward invariance from an exterior differential bound -/

@[expose] public section

noncomputable section

namespace LeanSolid.RigidBody.Grasping

open LeanSolid.Math Set
open Matrix
open scoped NNReal

private theorem nonpos_of_derivative_nonpos_when_pos {f rate : ℝ → ℝ}
    (hd : ∀ t, HasDerivAt f (rate t) t) (hzero : f 0 ≤ 0)
    (hside : ∀ t, 0 ≤ t → 0 < f t → rate t ≤ 0) :
    ∀ t, 0 ≤ t → f t ≤ 0 := by
  intro t ht
  by_contra! hpositive
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun s => (hd s).continuousAt
  let below := Icc 0 t ∩ {s | f s ≤ 0}
  have hcompact : IsCompact below :=
    isCompact_Icc.inter_right (isClosed_le hc continuous_const)
  obtain ⟨a, ha⟩ := hcompact.exists_isGreatest
    ⟨0, ⟨⟨le_rfl, ht⟩, hzero⟩⟩
  have hapos : a ∈ Icc 0 t := ha.1.1
  have haf : f a ≤ 0 := ha.1.2
  have hmono : AntitoneOn f (Icc a t) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc a t) hc.continuousOn
      (fun s _ => (hd s).differentiableAt.differentiableWithinAt)
    intro s hs
    rw [interior_Icc] at hs
    have hn : 0 ≤ s := hapos.1.trans hs.1.le
    have hfs : 0 < f s := by
      by_contra! hnonpos
      exact (not_le_of_gt hs.1) (ha.2 ⟨⟨hn, hs.2.le⟩, hnonpos⟩)
    rw [(hd s).deriv]
    exact hside s hn hfs
  exact (not_lt_of_ge ((hmono ⟨le_rfl, hapos.2⟩ ⟨hapos.2, le_rfl⟩ hapos.2).trans haf)) hpositive

/-- A scalar trajectory starting nonpositive stays nonpositive if, whenever
it is positive, its derivative is at most a constant times its value. -/
theorem nonpos_of_exterior_rate_bound {g rate : ℝ → ℝ} {K : ℝ}
    (hd : ∀ t, HasDerivAt g (rate t) t) (hzero : g 0 ≤ 0)
    (hside : ∀ t, 0 ≤ t → 0 < g t → rate t ≤ K * g t) :
    ∀ t, 0 ≤ t → g t ≤ 0 := by
  let f (t : ℝ) := Real.exp (-K * t) * g t
  let fRate (t : ℝ) := Real.exp (-K * t) * (rate t - K * g t)
  have hf (t : ℝ) : HasDerivAt f (fRate t) t := by
    have harg : HasDerivAt (fun s : ℝ => -K * s) (-K) t := by
      simpa only [mul_one, id_eq] using (hasDerivAt_id t).const_mul (-K)
    have he := ((Real.hasDerivAt_exp (-K * t)).comp t harg).mul (hd t)
    change HasDerivAt f _ t at he
    exact he.congr_deriv (by dsimp [fRate]; ring)
  have hfzero : f 0 ≤ 0 := by simpa [f] using hzero
  have hfside (t : ℝ) (ht : 0 ≤ t) (hpos : 0 < f t) : fRate t ≤ 0 := by
    have hg : 0 < g t := by
      by_contra! h
      exact (not_le_of_gt hpos) (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le h)
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      (sub_nonpos.mpr (hside t ht hg))
  intro t ht
  have hft := nonpos_of_derivative_nonpos_when_pos hf hfzero hfside t ht
  by_contra! hgt
  exact (not_lt_of_ge hft) (mul_pos (Real.exp_pos _) hgt)

/-- An exterior distance-to-boundary estimate and Lipschitz continuity of
the normal rate extend the boundary sign to the required exterior bound. -/
theorem exterior_rate_bound_of_boundary_sign {E : Type*} [PseudoMetricSpace E]
    (level rate : E → ℝ) (L : ℝ≥0) (C : ℝ) (hL : LipschitzWith L rate)
    (hboundary : ∀ x, level x = 0 → rate x ≤ 0)
    (hdistance : ∀ x, 0 < level x →
      ∃ y, level y = 0 ∧ dist x y ≤ C * level x) :
    ∀ x, 0 < level x → rate x ≤ ((L : ℝ) * C) * level x := by
  intro x hx
  obtain ⟨y, hy, hxy⟩ := hdistance x hx
  have hdist := hL.dist_le_mul_of_le hxy
  rw [Real.dist_eq] at hdist
  have hdiff := (le_abs_self (rate x - rate y)).trans hdist
  linarith only [hdiff, hboundary y hy, mul_assoc (L : ℝ) C (level x)]

/-- Forward invariance of a defining sublevel set along a Cartesian trajectory.
The exterior estimate is verified by the boundary sign and distance bound. -/
theorem rigidTrajectory_stays_in_sublevel
    (origin linear angular : Vector 3) (path : ℝ → Vector 3)
    (hpath : IsRigidVelocityTrajectory origin linear angular path)
    (level : Vector 3 → ℝ) (normal : Vector 3 → Vector 3 →L[ℝ] ℝ)
    (hlevel : ∀ x, HasFDerivAt level (normal x) x)
    (L : ℝ≥0) (C : ℝ)
    (hL : LipschitzWith L (fun x => normal x (rigidVelocity origin linear angular x)))
    (hboundary : ∀ x, level x = 0 → normal x (rigidVelocity origin linear angular x) ≤ 0)
    (hdistance : ∀ x, 0 < level x →
      ∃ y, level y = 0 ∧ dist x y ≤ C * level x)
    (hstart : level (path 0) ≤ 0) :
    ∀ t, 0 ≤ t → level (path t) ≤ 0 := by
  let rate (x : Vector 3) := normal x (rigidVelocity origin linear angular x)
  have hderiv (t : ℝ) : HasDerivAt (fun s => level (path s)) (rate (path t)) t := by
    have hv : HasDerivAt path (rigidVelocity origin linear angular (path t)) t :=
      hasDerivAt_pi.mpr (hpath t)
    exact (hlevel (path t)).comp_hasDerivAt t hv
  have hrate := exterior_rate_bound_of_boundary_sign level rate L C hL hboundary hdistance
  exact nonpos_of_exterior_rate_bound hderiv hstart (fun t _ ht => hrate (path t) ht)

/-- A nonzero rigid trajectory constrained by this sublevel criterion in a
bounded body has a rotation axis. -/
theorem exists_rotation_axis_of_sublevel_trajectory
    (origin linear angular : Vector 3) (hnonzero : linear ≠ 0 ∨ angular ≠ 0)
    (path : ℝ → Vector 3) (hpath : IsRigidVelocityTrajectory origin linear angular path)
    (level : Vector 3 → ℝ) (normal : Vector 3 → Vector 3 →L[ℝ] ℝ)
    (hlevel : ∀ x, HasFDerivAt level (normal x) x)
    (L : ℝ≥0) (C : ℝ)
    (hL : LipschitzWith L (fun x => normal x (rigidVelocity origin linear angular x)))
    (hboundary : ∀ x, level x = 0 → normal x (rigidVelocity origin linear angular x) ≤ 0)
    (hdistance : ∀ x, 0 < level x →
      ∃ y, level y = 0 ∧ dist x y ≤ C * level x)
    (hstart : level (path 0) ≤ 0)
    (hbounded : Bornology.IsBounded {x | level x ≤ 0}) :
    angular ≠ 0 ∧ ∃ axisPoint : Vector 3, ∀ point,
      rigidVelocity origin linear angular point = crossProduct angular (point - axisPoint) :=
  exists_rotation_axis_of_bounded_trajectory {x | level x ≤ 0} hbounded origin linear angular
    hnonzero path
    (rigidTrajectory_stays_in_sublevel origin linear angular path hpath level normal
      hlevel L C hL hboundary hdistance hstart) hpath

/-- For a regular defining sublevel set, the inward contact convention means
that the negative of a separating twist is the field to evolve forward.
Under the exterior distance and rate hypotheses, a separating twist must
therefore be a pure rotation. -/
theorem exists_oneSided_rotation_of_sublevel_contact_normals {ι : Type*}
    (origin : Vector 3) (point inward : ι → Vector 3)
    (level : Vector 3 → ℝ) (normal : Vector 3 → Vector 3 →L[ℝ] ℝ)
    (hlevel : ∀ x, HasFDerivAt level (normal x) x)
    (hcontact : ∀ x, level x = 0 →
      ∃ i, point i = x ∧ ∃ scale : ℝ, 0 < scale ∧
        ∀ v, normal x v = -(scale * (inward i ⬝ᵥ v)))
    (C : ℝ) (hdistance : ∀ x, 0 < level x →
      ∃ y, level y = 0 ∧ dist x y ≤ C * level x)
    (hbounded : Bornology.IsBounded {x | level x ≤ 0})
    (hflow : ∀ linear angular : Vector 3,
      ∃ (path : ℝ → Vector 3) (L : ℝ≥0),
        IsRigidVelocityTrajectory origin linear angular path ∧ level (path 0) ≤ 0 ∧
        LipschitzWith L (fun x => normal x (rigidVelocity origin linear angular x)))
    (h : ¬ IsPositiveSpanning (fun i => spatialFinger origin (point i) (inward i))) :
    ∃ axisPoint angular : Vector 3, angular ≠ 0 ∧
      ∀ i, inward i ⬝ᵥ crossProduct angular (point i - axisPoint) ≤ 0 := by
  obtain ⟨linear, angular, hnonzero, hside⟩ :=
    exists_oneSided_twist_of_not_positiveSpanning origin point inward h
  obtain ⟨path, L, hpath, hstart, hL⟩ := hflow (-linear) (-angular)
  have hneg (x : Vector 3) :
      rigidVelocity origin (-linear) (-angular) x = -rigidVelocity origin linear angular x := by
    simp only [rigidVelocity, map_neg, LinearMap.neg_apply, neg_add]
  have hboundary (x : Vector 3) (hx : level x = 0) :
      normal x (rigidVelocity origin (-linear) (-angular) x) ≤ 0 := by
    obtain ⟨i, hi, scale, hscale, hnormal⟩ := hcontact x hx
    rw [hneg, hnormal, dotProduct_neg, mul_neg, neg_neg, ← hi]
    exact mul_nonpos_of_nonneg_of_nonpos hscale.le (hside i)
  have hne : -linear ≠ 0 ∨ -angular ≠ 0 := by simpa only [neg_ne_zero] using hnonzero
  obtain ⟨hang, axisPoint, haxis⟩ := exists_rotation_axis_of_sublevel_trajectory
    origin (-linear) (-angular) hne path hpath level normal hlevel L C hL
    hboundary hdistance hstart hbounded
  refine ⟨axisPoint, angular, neg_ne_zero.mp hang, fun i => ?_⟩
  have heq := haxis (point i)
  rw [hneg, map_neg, LinearMap.neg_apply, neg_inj] at heq
  rw [← heq]
  exact hside i

end LeanSolid.RigidBody.Grasping
