module

public import LeanSolid.RigidBody.GraspingTangentCone
public import LeanSolid.RigidBody.GraspingRotation
public import LeanSolid.RigidBody.GraspingAntipodalFriction
import LeanSolid.RigidBody.GraspingAxisymmetric
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel

/-! # Forward invariance from positive tangent directions -/

@[expose] public section

noncomputable section

namespace LeanSolid.RigidBody.Grasping

open Filter Set Metric
open scoped RealInnerProductSpace NNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A displacement from a nearest point to an exterior point makes a
nonpositive inner product with every positive tangent direction. -/
theorem inner_nonpos_of_nearest_tangent
    (body : Set E) (x p v : E) (hp : ∀ y ∈ body, dist x p ≤ dist x y)
    (hv : v ∈ tangentConeAt ℝ≥0 body p) :
    ⟪x - p, v⟫ ≤ 0 := by
  have hmin : IsLocalMinOn (fun y : E => ‖x - y‖ ^ 2) body p := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    have h := hp y hy
    rw [dist_eq_norm, dist_eq_norm] at h
    exact pow_le_pow_left₀ (norm_nonneg _) h 2
  have hsub : HasFDerivAt (fun y : E => x - y) (-ContinuousLinearMap.id ℝ E) p := by
    simpa using (hasFDerivAt_id p).const_sub x
  have h := hmin.hasFDerivWithinAt_nonneg hsub.norm_sq.hasFDerivWithinAt hv
  simp only [smul_apply, ContinuousLinearMap.comp_apply, neg_apply,
    ContinuousLinearMap.id_apply, innerSL_apply_apply] at h
  rw [inner_neg_right] at h
  norm_num [two_nsmul, two_smul] at h
  linarith

/-- Lipschitz continuity of the velocity transports the nearest-point
tangent sign to a quadratic distance growth bound at the exterior point. -/
theorem inner_velocity_le_lipschitz_mul_dist_sq
    (body : Set E) (field : E → E) (L : ℝ≥0) (hL : LipschitzWith L field)
    (x p : E) (hp : ∀ y ∈ body, dist x p ≤ dist x y)
    (htan : field p ∈ tangentConeAt ℝ≥0 body p) :
    ⟪x - p, field x⟫ ≤ (L : ℝ) * ‖x - p‖ ^ 2 := by
  have hsign := inner_nonpos_of_nearest_tangent body x p (field p) hp htan
  have hdiff := hL.dist_le_mul x p
  rw [dist_eq_norm, dist_eq_norm] at hdiff
  have he : ⟪x - p, field x⟫ = ⟪x - p, field p⟫ + ⟪x - p, field x - field p⟫ := by
    rw [inner_sub_right]
    ring
  rw [he]
  calc
    _ ≤ 0 + ‖x - p‖ * ‖field x - field p‖ :=
      add_le_add hsign (real_inner_le_norm _ _)
    _ ≤ 0 + ‖x - p‖ * ((L : ℝ) * ‖x - p‖) :=
      add_le_add_right (mul_le_mul_of_nonneg_left hdiff (norm_nonneg _)) 0
    _ = _ := by ring

/-- Comparison with exponential growth using differentiable upper supports.
The function being bounded need only be continuous. -/
theorem nonpos_of_upper_support_rate_bound
    (f : ℝ → ℝ) (K : ℝ) (hf : Continuous f) (hzero : f 0 ≤ 0)
    (hsupport : ∀ t ≥ 0, ∃ (g : ℝ → ℝ) (rate : ℝ),
      f t = g t ∧ (∀ s, f s ≤ g s) ∧ HasDerivAt g rate t ∧ rate ≤ K * f t) :
    ∀ t ≥ 0, f t ≤ 0 := by
  intro t ht
  by_contra! hpos
  have htpos : 0 < t := lt_of_le_of_ne ht (fun he => (not_lt_of_ge hzero) (he ▸ hpos))
  let ε := Real.exp (-K * t) * f t / (2 * t)
  have hε : 0 < ε := div_pos (mul_pos (Real.exp_pos _) hpos) (mul_pos (by norm_num) htpos)
  let F (s : ℝ) := Real.exp (-K * s) * f s - ε * s
  have hF : Continuous F := ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
    hf).sub (continuous_const.mul continuous_id)
  have hF0 : F 0 ≤ 0 := by simpa [F] using hzero
  have hFt : 0 < F t := by
    dsimp [F, ε]
    have he : (Real.exp (-K * t) * f t) / (2 * t) * t = Real.exp (-K * t) * f t / 2 := by
      field_simp [htpos.ne']
    rw [he]
    linarith [mul_pos (Real.exp_pos (-K * t)) hpos]
  obtain ⟨a, ha, hmin⟩ := isCompact_Icc.exists_isMinOn
    ⟨0, le_rfl, ht⟩ hF.continuousOn
  have hat : a < t := lt_of_le_of_ne ha.2 (fun he => by
    have hm := hmin (show (0 : ℝ) ∈ Icc 0 t from ⟨le_rfl, ht⟩)
    change F a ≤ F 0 at hm
    rw [he] at hm
    exact (not_lt_of_ge (hm.trans hF0)) hFt)
  obtain ⟨g, rate, htouch, hupper, hd, hrate⟩ := hsupport a ha.1
  let G (s : ℝ) := Real.exp (-K * s) * g s - ε * s
  have hG (s : ℝ) : F s ≤ G s := sub_le_sub_right
    (mul_le_mul_of_nonneg_left (hupper s) (Real.exp_pos _).le) _
  have hGa : F a = G a := by dsimp [F, G]; rw [htouch]
  have harg : HasDerivAt (fun s : ℝ => -K * s) (-K) a := by
    simpa only [mul_one, id_eq] using (hasDerivAt_id a).const_mul (-K)
  have hderiv : HasDerivAt G (Real.exp (-K * a) * (rate - K * g a) - ε) a := by
    have he := (((Real.hasDerivAt_exp (-K * a)).comp a harg).mul hd).sub
      ((hasDerivAt_id a).const_mul ε)
    exact he.congr_deriv (by simp only [Function.comp_apply]; ring)
  have hneg : Real.exp (-K * a) * (rate - K * g a) - ε < 0 := by
    rw [← htouch]
    exact sub_neg_of_lt (lt_of_le_of_lt
      (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr hrate)) hε)
  have hslope : ∀ᶠ s in nhdsWithin a (Ioi a), slope G a s < 0 :=
    hderiv.hasDerivWithinAt.limsup_slope_le' (lt_irrefl a) hneg
  have hb : ∀ᶠ s in nhdsWithin a (Ioi a), s < t :=
    (show ∀ᶠ s in nhds a, s < t from IsOpen.mem_nhds isOpen_Iio hat).filter_mono nhdsWithin_le_nhds
  have hbad : ∀ᶠ s in nhdsWithin a (Ioi a), False := by
    filter_upwards [hslope, hb, self_mem_nhdsWithin] with s hs hst has
    have has' : a < s := has
    have hms := hmin (show s ∈ Icc 0 t from ⟨ha.1.trans has'.le, hst.le⟩)
    change F a ≤ F s at hms
    have hh : G a ≤ G s := hGa.ge.trans (hms.trans (hG s))
    rw [slope_def_field] at hs
    exact (not_lt_of_ge (div_nonneg (sub_nonneg.mpr hh) (sub_pos.mpr has').le)) hs
  exact hbad.exists.elim (fun _ h => h)

/-- A Lipschitz vector field tangent at each frontier point of a nonempty
closed set preserves the set along every forward solution. The proper
metric space assumption guarantees nearest points and holds in finite
dimensional Euclidean space. -/
theorem trajectory_mem_of_frontier_posTangentConeAt [ProperSpace E]
    (body : Set E) (hclosed : IsClosed body) (field : E → E)
    (L : ℝ≥0) (hL : LipschitzWith L field)
    (htan : ∀ p ∈ frontier body, field p ∈ tangentConeAt ℝ≥0 body p)
    (path : ℝ → E) (hpath : ∀ t, HasDerivAt path (field (path t)) t)
    (hzero : path 0 ∈ body) :
    ∀ t ≥ 0, path t ∈ body := by
  let f (t : ℝ) := infDist (path t) body ^ 2
  have hcont : Continuous path := continuous_iff_continuousAt.mpr fun t => (hpath t).continuousAt
  have hf : Continuous f := ((continuous_infDist_pt body).comp hcont).pow 2
  have h0 : f 0 ≤ 0 := by simp [f, infDist_zero_of_mem hzero]
  have hbound : ∀ t ≥ 0, f t ≤ 0 := by
    apply nonpos_of_upper_support_rate_bound f (2 * (L : ℝ)) hf h0
    intro t _
    obtain ⟨p, hp, hdist⟩ := hclosed.exists_infDist_eq_dist ⟨path 0, hzero⟩ (path t)
    let g (s : ℝ) := ‖path s - p‖ ^ 2
    have htouch : f t = g t := by
      dsimp [f, g]
      rw [hdist, dist_eq_norm]
    have hupper (s : ℝ) : f s ≤ g s := by
      apply pow_le_pow_left₀ infDist_nonneg _ 2
      change infDist (path s) body ≤ ‖path s - p‖
      rw [← dist_eq_norm]
      exact infDist_le_dist_of_mem hp
    have hderiv : HasDerivAt g (2 * ⟪path t - p, field (path t)⟫) t :=
      ((hpath t).sub_const p).norm_sq
    refine ⟨g, _, htouch, hupper, hderiv, ?_⟩
    have hnear : ∀ y ∈ body, dist (path t) p ≤ dist (path t) y := by
      intro y hy
      rw [← hdist]
      exact infDist_le_dist_of_mem hy
    have hpTan : field p ∈ tangentConeAt ℝ≥0 body p := by
      by_cases hpi : p ∈ interior body
      · rw [tangentConeAt_of_mem_nhds (mem_interior_iff_mem_nhds.mp hpi)]
        exact mem_univ _
      · exact htan p ((mem_frontier_iff_notMem_interior hp).2 hpi)
    have h := inner_velocity_le_lipschitz_mul_dist_sq body field L hL (path t) p hnear hpTan
    rw [htouch]
    change 2 * ⟪path t - p, field (path t)⟫ ≤ 2 * (L : ℝ) * ‖path t - p‖ ^ 2
    linarith
  intro t ht
  have he : infDist (path t) body = 0 := by
    have h := hbound t ht
    change infDist (path t) body ^ 2 ≤ 0 at h
    nlinarith
  exact (hclosed.mem_iff_infDist_zero ⟨path 0, hzero⟩).2 he

open LeanSolid.Math Matrix

/-- Positive tangency of the rotation field at the frontier implies
whole-body symmetry, because the forward Rodrigues orbit is periodic. -/
theorem rotationOrbit_mem_iff_of_frontier_posTangentConeAt
    (body : Set (EuclideanSpace ℝ (Fin 3))) (hclosed : IsClosed body)
    (origin axis : Vector 3) (haxis : axis ≠ 0)
    (htan : let e := EuclideanSpace.equiv (Fin 3) ℝ
      ∀ p ∈ frontier body,
        e.symm (crossProduct axis (e p - origin)) ∈ tangentConeAt ℝ≥0 body p)
    (x : Vector 3) (t : ℝ) :
    (EuclideanSpace.equiv (Fin 3) ℝ).symm (rotationOrbit origin axis x t) ∈ body ↔
      (EuclideanSpace.equiv (Fin 3) ℝ).symm x ∈ body := by
  let e := EuclideanSpace.equiv (Fin 3) ℝ
  let A := e.symm.toContinuousLinearMap.comp
    ((crossProduct axis).toContinuousLinearMap.comp e.toContinuousLinearMap)
  let field := fun p => A (p - e.symm origin)
  have hfield (p : EuclideanSpace ℝ (Fin 3)) :
      field p = e.symm (crossProduct axis (e p - origin)) := by
    have he : e (p - e.symm origin) = e p - origin := by rw [map_sub, e.apply_symm_apply]
    change e.symm (crossProduct axis (e (p - e.symm origin))) = _
    rw [he]
  have hL : LipschitzWith ‖A‖₊ field := by
    apply LipschitzWith.of_dist_le_mul
    intro p q
    rw [dist_eq_norm, dist_eq_norm]
    change ‖A (p - e.symm origin) - A (q - e.symm origin)‖ ≤ ‖A‖ * ‖p - q‖
    rw [← map_sub, sub_sub_sub_cancel_right]
    exact A.le_opNorm _
  have hforward (y : Vector 3) (hy : e.symm y ∈ body) :
      ∀ s ≥ 0, e.symm (rotationOrbit origin axis y s) ∈ body := by
    let path (s : ℝ) := e.symm (rotationOrbit origin axis y s)
    have hpath (s : ℝ) : HasDerivAt path (field (path s)) s := by
      have hc : HasDerivAt (rotationOrbit origin axis y)
          (crossProduct axis (rotationOrbit origin axis y s - origin)) s := by
        apply hasDerivAt_pi.mpr
        intro j
        simpa only [rigidVelocity, zero_add] using rotationOrbit_isTrajectory origin axis y haxis s j
      have hd := e.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s hc
      rw [hfield]
      change HasDerivAt path (e.symm (crossProduct axis (e (e.symm _) - origin))) s
      rw [e.apply_symm_apply]
      exact hd
    apply trajectory_mem_of_frontier_posTangentConeAt body hclosed field ‖A‖₊ hL
      (fun p hp => hfield p ▸ htan p hp) path hpath
    simpa only [path, rotationOrbit_zero] using hy
  have hall (y : Vector 3) (hy : e.symm y ∈ body) (s : ℝ) :
      e.symm (rotationOrbit origin axis y s) ∈ body := by
    have hper : 0 < 2 * Real.pi / angularSpeed axis :=
      div_pos (mul_pos zero_lt_two Real.pi_pos) (angularSpeed_pos haxis)
    exact mem_of_forward_mem_of_periodic hper
      (fun t => congrArg e.symm (rotationOrbit_periodic origin axis y haxis t)) (hforward y hy) s
  refine ⟨fun h => ?_, fun h => hall x h t⟩
  have h := hall (rotationOrbit origin axis x t) h (-t)
  rwa [← rotationOrbit_add origin axis x haxis, neg_add_cancel, rotationOrbit_zero] at h

/-- Each frontier point has a finite local intersection of inward
inequalities lying inside the body. Every defining face is represented
by an admissible inward contact and the faces admit a common strict
direction. At a concave union one can use either constituent as the
local inner set. -/
def HasInnerContactFaces {ι : Type*}
    (body : Set (EuclideanSpace ℝ (Fin 3))) (point inward : ι → Vector 3) : Prop :=
  let E := EuclideanSpace ℝ (Fin 3)
  let e := EuclideanSpace.equiv (Fin 3) ℝ
  ∀ p ∈ frontier body,
    ∃ (J : Type) (_ : Fintype J) (face : J → E → ℝ) (D : J → E →L[ℝ] ℝ) (w : E),
      (∀ j, HasFDerivAt (face j) (D j) p) ∧
      (∀ᶠ x in nhds p, (∀ j, face j p ≤ face j x) → x ∈ body) ∧
      (∀ j, 0 < D j w) ∧
      (∀ j, ∃ i, point i = e p ∧ ∃ c > (0 : ℝ), ∀ v, D j v = c * (inward i ⬝ᵥ e v))

/-- A velocity with nonnegative inward components on the local defining
faces is a positive tangent direction at the frontier. -/
theorem frontier_posTangentConeAt_of_inner_contact_sign {ι : Type*}
    (body : Set (EuclideanSpace ℝ (Fin 3))) (point inward : ι → Vector 3)
    (velocity : Vector 3 → Vector 3) (hfaces : HasInnerContactFaces body point inward)
    (hsign : ∀ i, 0 ≤ inward i ⬝ᵥ velocity (point i)) :
    let e := EuclideanSpace.equiv (Fin 3) ℝ
    ∀ p ∈ frontier body, e.symm (velocity (e p)) ∈ tangentConeAt ℝ≥0 body p := by
  let e := EuclideanSpace.equiv (Fin 3) ℝ
  change ∀ p ∈ frontier body, e.symm (velocity (e p)) ∈ tangentConeAt ℝ≥0 body p
  intro p hp
  obtain ⟨J, _, face, D, w, hD, hlocal, hw, hcontact⟩ := hfaces p hp
  apply mem_posTangentConeAt_of_local_face_intersection body p _ w face D hD hlocal ?_ hw
  intro j
  obtain ⟨i, hi, c, hc, he⟩ := hcontact j
  change point i = e p at hi
  change ∀ v, D j v = c * (inward i ⬝ᵥ e v) at he
  rw [he, e.apply_symm_apply, ← hi]
  exact mul_nonneg hc.le (hsign i)

/-- A one-sided axial moment sign on the available fingers implies
positive tangency of the rotation field, with local inner contact faces. -/
theorem frontier_rotation_posTangentConeAt_of_axial_moments_nonneg {ι : Type*}
    (body : Set (EuclideanSpace ℝ (Fin 3))) (point inward : ι → Vector 3)
    (origin axis : Vector 3) (hfaces : HasInnerContactFaces body point inward)
    (hsign : ∀ i, 0 ≤ axis ⬝ᵥ torque origin (point i) (inward i)) :
    let e := EuclideanSpace.equiv (Fin 3) ℝ
    ∀ p ∈ frontier body,
      e.symm (crossProduct axis (e p - origin)) ∈ tangentConeAt ℝ≥0 body p := by
  apply frontier_posTangentConeAt_of_inner_contact_sign body point inward (fun x => crossProduct axis (x - origin)) hfaces
  intro i
  have ha := hsign i
  rw [torque, triple_product_permutation axis, triple_product_permutation (point i - origin)] at ha
  exact ha

/-- In a closed body with local inner contact faces, absence of symmetry
about the chosen axis supplies available normal moments of both signs. -/
theorem exists_opposite_axial_moments_of_inner_faces_not_axisymmetric {ι : Type*}
    (body : Set (EuclideanSpace ℝ (Fin 3))) (hclosed : IsClosed body)
    (point inward : ι → Vector 3) (origin axis : Vector 3) (haxis : axis ≠ 0)
    (hfaces : HasInnerContactFaces body point inward)
    (hNoSym : let e := EuclideanSpace.equiv (Fin 3) ℝ
      ¬ ∀ x t, e.symm (rotationOrbit origin axis x t) ∈ body ↔ e.symm x ∈ body) :
    (∃ i, 0 < axis ⬝ᵥ torque origin (point i) (inward i)) ∧
      (∃ i, axis ⬝ᵥ torque origin (point i) (inward i) < 0) := by
  constructor
  · by_contra! hsign
    have hrev (i : ι) : 0 ≤ (-axis) ⬝ᵥ torque origin (point i) (inward i) := by
      rw [neg_dotProduct]
      exact neg_nonneg.mpr (hsign i)
    have ht := frontier_rotation_posTangentConeAt_of_axial_moments_nonneg
      body point inward origin (-axis) hfaces hrev
    have hs := rotationOrbit_mem_iff_of_frontier_posTangentConeAt body hclosed
      origin (-axis) (neg_ne_zero.mpr haxis) ht
    apply hNoSym
    intro x t
    simpa only [rotationOrbit_neg_angular, neg_neg] using hs x (-t)
  · by_contra! hsign
    exact hNoSym (rotationOrbit_mem_iff_of_frontier_posTangentConeAt body hclosed
      origin axis haxis (frontier_rotation_posTangentConeAt_of_axial_moments_nonneg
        body point inward origin axis hfaces hsign))

/-- The nonsymmetric antipodal branch under local inner contact faces,
with no global defining function or exterior distance estimate. -/
theorem exists_four_contact_coulombClosure_of_inner_faces_not_axisymmetric {ι : Type*}
    (body : Set (EuclideanSpace ℝ (Fin 3))) (hclosed : IsClosed body)
    (origin : Vector 3) (point inward : ι → Vector 3) (p q : ι) (r : ℝ)
    (hr : 0 < r) (hn : inward p ≠ 0) (hOpp : inward q = -inward p)
    (hp : point p - origin = -(r • inward p)) (hq : point q - origin = r • inward p)
    (hfaces : HasInnerContactFaces body point inward)
    (hNoSym : let e := EuclideanSpace.equiv (Fin 3) ℝ
      ¬ ∀ x t, e.symm (rotationOrbit origin (inward p) x t) ∈ body ↔ e.symm x ∈ body)
    {μ : ℝ} (hμ : 0 < μ) :
    ∃ contact : Fin 4 → ι, contact 0 = p ∧ contact 1 = q ∧
      IsSpatialCoulombClosure origin (fun i => point (contact i)) (fun i => inward (contact i)) μ := by
  obtain ⟨⟨pos, hpos⟩, ⟨neg, hneg⟩⟩ :=
    exists_opposite_axial_moments_of_inner_faces_not_axisymmetric body hclosed
      point inward origin (inward p) hn hfaces hNoSym
  let contact : Fin 4 → ι := ![p, q, pos, neg]
  exact ⟨contact, rfl, rfl, spatialCoulombClosure_of_antipodal_pair_and_opposite_axial_moments
    origin _ _ r hr hn hOpp hp hq hpos hneg hμ⟩

/-- Rigid trajectory invariance with a geometric tangent condition. -/
theorem rigidTrajectory_mem_of_tangency
    (body : Set (EuclideanSpace ℝ (Fin 3))) (hclosed : IsClosed body)
    (origin linear angular : Vector 3)
    (ht : let e := EuclideanSpace.equiv (Fin 3) ℝ
          ∀ p ∈ frontier body, e.symm (rigidVelocity origin linear angular (e p)) ∈
            tangentConeAt ℝ≥0 body p)
    (path : ℝ → Vector 3) (hpath : IsRigidVelocityTrajectory origin linear angular path)
    (hzero : (EuclideanSpace.equiv (Fin 3) ℝ).symm (path 0) ∈ body) :
    ∀ t ≥ 0, (EuclideanSpace.equiv (Fin 3) ℝ).symm (path t) ∈ body := by
  let e := EuclideanSpace.equiv (Fin 3) ℝ
  let L := (crossProduct angular).toContinuousLinearMap
  let A := e.symm.toContinuousLinearMap.comp (L.comp e.toContinuousLinearMap)
  let field (p : EuclideanSpace ℝ (Fin 3)) := e.symm (rigidVelocity origin linear angular (e p))
  have hLip : LipschitzWith ‖A‖₊ field := by
    apply LipschitzWith.of_dist_le_mul
    intro p q
    rw [dist_eq_norm, dist_eq_norm]
    have hd : field p - field q = A (p - q) := by
      change e.symm (linear + L (e p - origin)) -
        e.symm (linear + L (e q - origin)) = _
      rw [← map_sub, add_sub_add_left_eq_sub, ← map_sub, sub_sub_sub_cancel_right]
      rw [← map_sub e]
      rfl
    rw [hd]
    exact A.le_opNorm _
  have hderiv (t : ℝ) : HasDerivAt (fun s => e.symm (path s))
      (field (e.symm (path t))) t := by
    have hc : HasDerivAt path (rigidVelocity origin linear angular (path t)) t :=
      hasDerivAt_pi.mpr (hpath t)
    have hd := e.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hc
    change HasDerivAt (fun s => e.symm (path s))
      (e.symm (rigidVelocity origin linear angular (e (e.symm (path t))))) t
    rw [e.apply_symm_apply]
    exact hd
  exact trajectory_mem_of_frontier_posTangentConeAt body hclosed field ‖A‖₊ hLip
    ht
    (fun s => e.symm (path s)) hderiv hzero

/-- Forward invariance for a rigid velocity satisfying all inward contact
signs, using only the local inner-face conditions at the frontier. -/
theorem rigidTrajectory_mem_of_inner_contact_sign {ι : Type*}
    (body : Set (EuclideanSpace ℝ (Fin 3))) (hclosed : IsClosed body)
    (point inward : ι → Vector 3) (origin linear angular : Vector 3)
    (hfaces : HasInnerContactFaces body point inward)
    (hsign : ∀ i, 0 ≤ inward i ⬝ᵥ rigidVelocity origin linear angular (point i))
    (path : ℝ → Vector 3) (hpath : IsRigidVelocityTrajectory origin linear angular path)
    (hzero : (EuclideanSpace.equiv (Fin 3) ℝ).symm (path 0) ∈ body) :
    ∀ t ≥ 0, (EuclideanSpace.equiv (Fin 3) ℝ).symm (path t) ∈ body := by
  exact rigidTrajectory_mem_of_tangency body hclosed origin linear angular
    (frontier_posTangentConeAt_of_inner_contact_sign body point inward _ hfaces hsign)
    path hpath hzero

/-- Failure of frictionless positive spanning forces rotational symmetry
for a compact nonempty body with local inner contact faces. -/
theorem exists_rotation_symmetry_of_inner_faces_not_positiveSpanning {ι : Type*}
    (body : Set (EuclideanSpace ℝ (Fin 3))) (hcompact : IsCompact body)
    (hnonempty : body.Nonempty) (origin : Vector 3) (point inward : ι → Vector 3)
    (hfaces : HasInnerContactFaces body point inward)
    (hspan : ¬ IsPositiveSpanning (fun i => spatialFinger origin (point i) (inward i))) :
    let e := EuclideanSpace.equiv (Fin 3) ℝ
    ∃ center axis : Vector 3, axis ≠ 0 ∧
      ∀ x t, e.symm (rotationOrbit center axis x t) ∈ body ↔ e.symm x ∈ body := by
  let e := EuclideanSpace.equiv (Fin 3) ℝ
  obtain ⟨linear, angular, hne, hside⟩ :=
    exists_oneSided_twist_of_not_positiveSpanning origin point inward hspan
  have hneg (x : Vector 3) :
      rigidVelocity origin (-linear) (-angular) x = -rigidVelocity origin linear angular x := by
    simp only [rigidVelocity, map_neg, LinearMap.neg_apply, neg_add]
  have hsign (i : ι) : 0 ≤ inward i ⬝ᵥ rigidVelocity origin (-linear) (-angular) (point i) := by
    rw [hneg, dotProduct_neg]
    exact neg_nonneg.mpr (hside i)
  obtain ⟨x, hx⟩ := hnonempty
  obtain ⟨path, hp, hpath⟩ := exists_rigidVelocityTrajectory origin (-linear) (-angular) (e x)
  have hzero : e.symm (path 0) ∈ body := by rw [hp, e.symm_apply_apply]; exact hx
  have hmem := rigidTrajectory_mem_of_inner_contact_sign body hcompact.isClosed point inward
    origin (-linear) (-angular) hfaces hsign path hpath hzero
  have hbounded : Bornology.IsBounded (e '' body) := (hcompact.image e.continuous).isBounded
  have hpMem (t : ℝ) (ht : 0 ≤ t) : path t ∈ e '' body :=
    ⟨e.symm (path t), hmem t ht, e.apply_symm_apply _⟩
  have hn : -linear ≠ 0 ∨ -angular ≠ 0 :=
    hne.imp (fun h => neg_ne_zero.mpr h) (fun h => neg_ne_zero.mpr h)
  obtain ⟨ha, center, hfield⟩ := exists_rotation_axis_of_bounded_trajectory (e '' body)
    hbounded origin (-linear) (-angular) hn path hpMem hpath
  refine ⟨center, -angular, ha, ?_⟩
  apply rotationOrbit_mem_iff_of_frontier_posTangentConeAt body hcompact.isClosed center (-angular) ha
  have ht := frontier_posTangentConeAt_of_inner_contact_sign body point inward
    (rigidVelocity origin (-linear) (-angular)) hfaces hsign
  simpa only [hfield] using ht

/-- Under local inner-face hypotheses, a compact nonsymmetric body has
frictionless form closure with at most twelve available fingers. -/
theorem exists_spatial_formClosure_card_le_twelve_of_inner_faces {ι : Type*}
    (body : Set (EuclideanSpace ℝ (Fin 3))) (hcompact : IsCompact body)
    (hnonempty : body.Nonempty) (origin : Vector 3) (point inward : ι → Vector 3)
    (hfaces : HasInnerContactFaces body point inward)
    (hNoSym : let e := EuclideanSpace.equiv (Fin 3) ℝ
      ∀ center axis : Vector 3, axis ≠ 0 →
        ¬ ∀ x t, e.symm (rotationOrbit center axis x t) ∈ body ↔ e.symm x ∈ body) :
    ∃ s : Finset ι, s.card ≤ 12 ∧
      IsFormClosure (fun i : s => spatialFinger origin (point i) (inward i)) := by
  apply exists_spatial_formClosure_card_le_twelve (fun i => spatialFinger origin (point i) (inward i))
  by_contra h
  obtain ⟨center, axis, ha, hsym⟩ := exists_rotation_symmetry_of_inner_faces_not_positiveSpanning
    body hcompact hnonempty origin point inward hfaces h
  exact hNoSym center axis ha hsym

/-- The contact graph witnessed by a regular inward defining inequality
on the body near the indicated point. -/
def regularInwardContactGraph (body : Set (Vector 3)) : Set (Vector 3 × Vector 3) :=
  {pn | pn.1 ∈ body ∧ ∃ (level : Vector 3 → ℝ) (D : Vector 3 →L[ℝ] ℝ),
    HasFDerivAt level D pn.1 ∧ (∀ v, D v = pn.2 ⬝ᵥ v) ∧ IsLocalMinOn level body pn.1}

/-- A regular contact transfers to any body that contains the contact point
and locally stays inside the original body at that point. -/
theorem regularInwardContactGraph_of_local_subset
    (piece body : Set (Vector 3)) (p n : Vector 3)
    (hp : p ∈ body) (hn : (p, n) ∈ regularInwardContactGraph piece)
    (hlocal : ∀ᶠ x in nhdsWithin p body, x ∈ piece) :
    (p, n) ∈ regularInwardContactGraph body := by
  obtain ⟨_, level, D, hderiv, hD, hmin⟩ := hn
  have hfilter : nhdsWithin p body ≤ nhdsWithin p piece := nhdsWithin_le_iff.mpr hlocal
  exact ⟨hp, level, D, hderiv, hD, hmin.filter_mono hfilter⟩

/-- Rotation symmetry annihilates the axial moment of a limit of regular
inward contacts, including limits at seams and corners. -/
theorem axial_rate_eq_zero_of_mem_closure_regularInwardContactGraph
    (body : Set (Vector 3)) (center axis : Vector 3) (haxis : axis ≠ 0)
    (hsym : ∀ x ∈ body, ∀ t, rotationOrbit center axis x t ∈ body)
    (p n : Vector 3) (hn : (p, n) ∈ closure (regularInwardContactGraph body)) :
    n ⬝ᵥ crossProduct axis (p - center) = 0 := by
  let rate (pn : Vector 3 × Vector 3) := pn.2 ⬝ᵥ crossProduct axis (pn.1 - center)
  have hc : Continuous rate := by
    unfold rate
    simp only [dotProduct, cross_apply, Fin.sum_univ_three, Pi.sub_apply]
    fun_prop
  have hs : closure (regularInwardContactGraph body) ⊆ {pn | rate pn = 0} := by
    apply closure_minimal _ (isClosed_eq hc continuous_const)
    rintro ⟨x, u⟩ ⟨hx, level, D, hd, hD, hmin⟩
    exact contact_normal_dot_eq_zero_of_local_face_and_rotation
      body center axis x u haxis level D hd hD hmin (hsym x hx)
  exact hs hn

/-- A convex combination of limiting normals at the same point also has
zero axial moment, as required for the concave-contact rule. -/
theorem axial_rate_eq_zero_of_convexHull_limit_normals
    (body : Set (Vector 3)) (center axis : Vector 3) (haxis : axis ≠ 0)
    (hsym : ∀ x ∈ body, ∀ t, rotationOrbit center axis x t ∈ body)
    (p n : Vector 3)
    (hn : n ∈ convexHull ℝ {u | (p, u) ∈ closure (regularInwardContactGraph body)}) :
    n ⬝ᵥ crossProduct axis (p - center) = 0 := by
  let t := crossProduct axis (p - center)
  have hconv : Convex ℝ {u : Vector 3 | u ⬝ᵥ t = 0} := by
    intro u hu v hv a b _ _ _
    change u ⬝ᵥ t = 0 at hu
    change v ⬝ᵥ t = 0 at hv
    change (a • u + b • v) ⬝ᵥ t = 0
    rw [add_dotProduct, smul_dotProduct, smul_dotProduct, hu, hv, smul_zero, smul_zero, add_zero]
  apply convexHull_min ?_ hconv hn
  intro u hu
  exact axial_rate_eq_zero_of_mem_closure_regularInwardContactGraph body center axis haxis
    hsym p u hu

/-- The obstruction to frictionless closure for a symmetric body whose
available fingers are limiting normals or convex combinations of those
normals at a common contact point. -/
theorem not_positiveSpanning_of_rotation_symmetry_and_limit_normals {ι : Type*}
    (body : Set (Vector 3)) (origin center axis : Vector 3) (haxis : axis ≠ 0)
    (point inward : ι → Vector 3)
    (hsym : ∀ x ∈ body, ∀ t, rotationOrbit center axis x t ∈ body)
    (hnormal : ∀ i, inward i ∈ convexHull ℝ
      {u | (point i, u) ∈ closure (regularInwardContactGraph body)}) :
    ¬ IsPositiveSpanning (fun i => spatialFinger origin (point i) (inward i)) := by
  apply not_positiveSpanning_of_oneSided_twist origin point inward
    (crossProduct axis (origin - center)) axis (Or.inr haxis)
  intro i
  have he : crossProduct axis (origin - center) + crossProduct axis (point i - origin) =
      crossProduct axis (point i - center) := by
    rw [← map_add]
    congr 1
    abel
  rw [he, axial_rate_eq_zero_of_convexHull_limit_normals body center axis haxis hsym
    (point i) (inward i) (hnormal i)]

/-- Theorem 2 under the explicit local inner-face and limiting-contact
hypotheses: positive spanning is equivalent to absence of a continuous
rotational symmetry. -/
theorem spatial_positiveSpanning_iff_no_rotation_symmetry_of_inner_faces {ι : Type*}
    (body : Set (EuclideanSpace ℝ (Fin 3))) (hcompact : IsCompact body)
    (hnonempty : body.Nonempty) (origin : Vector 3) (point inward : ι → Vector 3)
    (hfaces : HasInnerContactFaces body point inward)
    (hnormal : let e := EuclideanSpace.equiv (Fin 3) ℝ
      ∀ i, inward i ∈ convexHull ℝ
        {u | (point i, u) ∈ closure (regularInwardContactGraph (e.symm ⁻¹' body))}) :
    IsPositiveSpanning (fun i => spatialFinger origin (point i) (inward i)) ↔
      let e := EuclideanSpace.equiv (Fin 3) ℝ
      ∀ center axis : Vector 3, axis ≠ 0 →
        ¬ ∀ x t, e.symm (rotationOrbit center axis x t) ∈ body ↔ e.symm x ∈ body := by
  let e := EuclideanSpace.equiv (Fin 3) ℝ
  constructor
  · intro hspan
    change ∀ center axis : Vector 3, axis ≠ 0 →
      ¬ ∀ x t, e.symm (rotationOrbit center axis x t) ∈ body ↔ e.symm x ∈ body
    intro center axis haxis hsym
    apply not_positiveSpanning_of_rotation_symmetry_and_limit_normals
      (e.symm ⁻¹' body) origin center axis haxis point inward ?_ hnormal hspan
    intro x hx t
    exact (hsym x t).2 hx
  · intro hNoSym
    by_contra h
    obtain ⟨center, axis, haxis, hs⟩ :=
      exists_rotation_symmetry_of_inner_faces_not_positiveSpanning
        body hcompact hnonempty origin point inward hfaces h
    exact hNoSym center axis haxis hs

/-- Under both local contact hypotheses, the twelve-finger closure criterion
is equivalent to the absence of rotational symmetry. -/
theorem exists_spatial_formClosure_card_le_twelve_iff_no_rotation_symmetry {ι : Type*}
    (body : Set (EuclideanSpace ℝ (Fin 3))) (hcompact : IsCompact body)
    (hnonempty : body.Nonempty) (origin : Vector 3) (point inward : ι → Vector 3)
    (hfaces : HasInnerContactFaces body point inward)
    (hnormal : let e := EuclideanSpace.equiv (Fin 3) ℝ
      ∀ i, inward i ∈ convexHull ℝ
        {u | (point i, u) ∈ closure (regularInwardContactGraph (e.symm ⁻¹' body))}) :
    (∃ s : Finset ι, s.card ≤ 12 ∧
      IsFormClosure (fun i : s => spatialFinger origin (point i) (inward i))) ↔
      let e := EuclideanSpace.equiv (Fin 3) ℝ
      ∀ center axis : Vector 3, axis ≠ 0 →
        ¬ ∀ x t, e.symm (rotationOrbit center axis x t) ∈ body ↔ e.symm x ∈ body := by
  let wrench (i : ι) := spatialFinger origin (point i) (inward i)
  rw [← spatial_positiveSpanning_iff_no_rotation_symmetry_of_inner_faces
    body hcompact hnonempty origin point inward hfaces hnormal]
  exact ⟨fun ⟨s, _, h⟩ => isPositiveSpanning_of_formClosure_subfamily wrench s h,
    exists_spatial_formClosure_card_le_twelve wrench⟩

end LeanSolid.RigidBody.Grasping
