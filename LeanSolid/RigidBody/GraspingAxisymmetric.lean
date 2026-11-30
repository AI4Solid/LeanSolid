module

public import LeanSolid.RigidBody.GraspingAntipodalFriction
public import LeanSolid.RigidBody.GraspingRotation
import LeanSolid.RigidBody.GraspingContactNormals
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Antipodal supporting contacts of a rotationally symmetric body -/

@[expose] public section

noncomputable section

namespace LeanSolid.RigidBody.Grasping

open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Displacement from the axis through `origin` in the unit direction `axis`. -/
def transverseDisplacement (origin axis x : E) : E :=
  (x - origin) - ⟪axis, x - origin⟫ • axis

/-- An inward support normal gives a halfspace containing the entire body. -/
def IsInwardSupport (body : Set E) (point inward : E) : Prop :=
  point ∈ body ∧ inward ≠ 0 ∧ ∀ x ∈ body, 0 ≤ ⟪inward, x - point⟫

/-- A support point with a nonzero normal belongs to the frontier. -/
theorem IsInwardSupport.mem_frontier {body : Set E} {p n : E}
    (h : IsInwardSupport body p n) : p ∈ frontier body := by
  apply (mem_frontier_iff_notMem_interior h.1).2
  intro hp
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp)
  let t := ε / (2 * ‖n‖)
  have hn : 0 < ‖n‖ := norm_pos_iff.mpr h.2.1
  have ht : 0 < t := div_pos hε (mul_pos (by norm_num) hn)
  have hdist : dist (p - t • n) p = ε / 2 := by
    rw [dist_eq_norm]
    have he : p - t • n - p = -(t • n) := by abel
    rw [he, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    dsimp [t]
    field_simp [hn.ne']
  have hmem := hball (Metric.mem_ball.mpr (show dist (p - t • n) p < ε by
    rw [hdist]
    linarith))
  have hsign := h.2.2 _ hmem
  have he : p - t • n - p = -(t • n) := by abel
  rw [he, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at hsign
  have hpos := mul_pos ht (pow_pos hn 2)
  linarith

/-- Every two-sided differentiable body curve through a support point has
velocity perpendicular to the support normal. -/
theorem IsInwardSupport.inner_velocity_eq_zero {body : Set E} {p n : E}
    (h : IsInwardSupport body p n) {curve : ℝ → E} {v : E}
    (hp : curve 0 = p) (hv : HasDerivAt curve v 0)
    (hmem : ∀ᶠ t in nhds (0 : ℝ), curve t ∈ body) : ⟪n, v⟫ = 0 := by
  let L := innerSL ℝ n
  have hmin : IsLocalMin (fun t => L (curve t - p)) 0 := by
    filter_upwards [hmem] with t ht
    simpa [hp, L] using h.2.2 (curve t) ht
  have hd : HasDerivAt (fun t => L (curve t - p)) (L v) 0 :=
    L.hasFDerivAt.comp_hasDerivAt 0 (hv.sub_const p)
  exact hmin.hasDerivAt_eq_zero hd

/-- A compact body invariant under a half-turn has perpendicular antipodal
supports if it contains a point off the rotation axis. No convexity is needed. -/
theorem exists_perpendicular_antipodal_supports
    (body : Set E) (origin axis : E) (hunit : ‖axis‖ = 1)
    (hcompact : IsCompact body)
    (hoff : ∃ x ∈ body, transverseDisplacement origin axis x ≠ 0)
    (hhalf : ∀ x ∈ body, x - (2 : ℝ) • transverseDisplacement origin axis x ∈ body) :
    ∃ center radial : E, ⟪axis, radial⟫ = 0 ∧
      IsInwardSupport body (center + radial) (-radial) ∧
      IsInwardSupport body (center - radial) radial := by
  let P := transverseDisplacement origin axis
  have hcont : Continuous P := by
    unfold P transverseDisplacement
    exact (continuous_id.sub continuous_const).sub
      ((continuous_const.inner (continuous_id.sub continuous_const)).smul continuous_const)
  obtain ⟨x, hx, hxoff⟩ := hoff
  obtain ⟨p, hp, hmax⟩ := hcompact.exists_isMaxOn ⟨x, hx⟩ hcont.norm.continuousOn
  let u := P p
  have hmax' : ∀ y ∈ body, ‖P y‖ ≤ ‖u‖ := fun y hy => hmax hy
  have hne : u ≠ 0 := by
    intro hu
    have h := hmax' x hx
    rw [hu, norm_zero] at h
    exact hxoff (norm_eq_zero.mp (le_antisymm h (norm_nonneg _)))
  have horth : ⟪axis, u⟫ = 0 := by
    dsimp only [u, P, transverseDisplacement]
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hunit]
    ring
  have horth' : ⟪u, axis⟫ = 0 := (real_inner_comm _ _).trans horth
  have heval (y : E) : ⟪u, y - p⟫ = ⟪u, P y⟫ - ‖u‖ ^ 2 := by
    have hproj (z : E) : ⟪u, P z⟫ = ⟪u, z - origin⟫ := by
      dsimp only [P, transverseDisplacement]
      rw [inner_sub_right, real_inner_smul_right, horth', mul_zero, sub_zero]
    rw [← real_inner_self_eq_norm_sq, hproj y]
    change ⟪u, y - p⟫ = ⟪u, y - origin⟫ - ⟪u, P p⟫
    rw [hproj p, ← inner_sub_right]
    congr 1
    abel
  refine ⟨p - u, u, horth, ⟨by simpa using hp, neg_ne_zero.mpr hne, ?_⟩,
    ⟨?_, hne, ?_⟩⟩
  · intro y hy
    rw [inner_neg_left, sub_add_cancel, heval]
    have h := (real_inner_le_norm u (P y)).trans
      (mul_le_mul_of_nonneg_left (hmax' y hy) (norm_nonneg u))
    nlinarith
  · convert hhalf p hp using 1
    change p - u - u = p - (2 : ℝ) • u
    module
  · intro y hy
    have he : y - (p - u - u) = (y - p) + u + u := by abel
    rw [he, inner_add_right, inner_add_right, heval, real_inner_self_eq_norm_sq]
    have h := real_inner_le_norm (-u) (P y)
    rw [inner_neg_left, norm_neg] at h
    have hprod := mul_le_mul_of_nonneg_left (hmax' y hy) (norm_nonneg u)
    nlinarith

open LeanSolid.Math Matrix

/-- In Cartesian coordinates the Rodrigues orbit at angle π is exactly the
half-turn used in the support construction. -/
theorem rotationOrbit_pi_eq_halfTurn (origin axis point : Vector 3)
    (hunit : ‖(EuclideanSpace.equiv (Fin 3) ℝ).symm axis‖ = 1) :
    let e := (EuclideanSpace.equiv (Fin 3) ℝ).symm
    e (rotationOrbit origin axis point Real.pi) =
      e point - (2 : ℝ) • transverseDisplacement (e origin) (e axis) (e point) := by
  let e := (EuclideanSpace.equiv (Fin 3) ℝ).symm
  have hInner (u v : Vector 3) : ⟪e u, e v⟫ = u ⬝ᵥ v := by
    simp [e, PiLp.inner_apply, dotProduct, mul_comm]
  have hdot : axis ⬝ᵥ axis = 1 := by
    rw [← hInner, real_inner_self_eq_norm_sq, hunit, one_pow]
  have hspeed : angularSpeed axis = 1 := by rw [angularSpeed, hdot, Real.sqrt_one]
  change e (rotationOrbit origin axis point Real.pi) = _
  simp only [rotationOrbit, axialPart, hspeed, hdot, one_mul, div_one, Real.cos_pi,
    Real.sin_pi, zero_smul, add_zero, neg_one_smul, map_add, map_sub, map_neg,
    map_smul, transverseDisplacement, ← hInner]
  module

/-- Any body preserved by its unit-speed Rodrigues rotations is preserved by
the half-turn about that axis. -/
theorem halfTurn_mem_of_rotationOrbit_mem
    (body : Set (EuclideanSpace ℝ (Fin 3))) (origin axis : Vector 3)
    (hunit : ‖(EuclideanSpace.equiv (Fin 3) ℝ).symm axis‖ = 1)
    (hrot : let e := (EuclideanSpace.equiv (Fin 3) ℝ).symm
      ∀ x : Vector 3, e x ∈ body → ∀ t : ℝ, e (rotationOrbit origin axis x t) ∈ body) :
    let e := (EuclideanSpace.equiv (Fin 3) ℝ).symm
    ∀ x ∈ body, x - (2 : ℝ) • transverseDisplacement (e origin) (e axis) x ∈ body := by
  let e := (EuclideanSpace.equiv (Fin 3) ℝ).symm
  change ∀ x ∈ body, x - (2 : ℝ) • transverseDisplacement (e origin) (e axis) x ∈ body
  intro x hx
  change ∀ y : Vector 3, e y ∈ body → ∀ t : ℝ, e (rotationOrbit origin axis y t) ∈ body at hrot
  have h := hrot (e.symm x) (by simpa only [e.apply_symm_apply] using hx) Real.pi
  have he := rotationOrbit_pi_eq_halfTurn origin axis (e.symm x) hunit
  change e (rotationOrbit origin axis (e.symm x) Real.pi) =
    e (e.symm x) - (2 : ℝ) • transverseDisplacement (e origin) (e axis) (e (e.symm x)) at he
  rw [he] at h
  simpa only [e.apply_symm_apply] using h

/-- A half-turn symmetric body with an admissible radial pair on its axis
admits a four-contact Coulomb grasp for every positive coefficient. The two
new contacts use unit inward support normals. -/
theorem exists_four_contact_coulombClosure_of_halfTurn
    (body : Set (EuclideanSpace ℝ (Fin 3))) (origin n : Vector 3)
    (r : ℝ) (hr : 0 < r)
    (hunit : ‖(EuclideanSpace.equiv (Fin 3) ℝ).symm n‖ = 1)
    (hcompact : IsCompact body)
    (hoff : ∃ x ∈ body, transverseDisplacement
      ((EuclideanSpace.equiv (Fin 3) ℝ).symm origin)
      ((EuclideanSpace.equiv (Fin 3) ℝ).symm n) x ≠ 0)
    (hhalf : ∀ x ∈ body, x - (2 : ℝ) • transverseDisplacement
      ((EuclideanSpace.equiv (Fin 3) ℝ).symm origin)
      ((EuclideanSpace.equiv (Fin 3) ℝ).symm n) x ∈ body)
    {μ : ℝ} (hμ : 0 < μ) :
    ∃ point inward : Fin 4 → Vector 3,
      point 0 = origin - r • n ∧ point 1 = origin + r • n ∧
      inward 0 = n ∧ inward 1 = -n ∧
      (∀ i, ‖(EuclideanSpace.equiv (Fin 3) ℝ).symm (inward i)‖ = 1) ∧
      IsInwardSupport body ((EuclideanSpace.equiv (Fin 3) ℝ).symm (point 2))
        ((EuclideanSpace.equiv (Fin 3) ℝ).symm (inward 2)) ∧
      IsInwardSupport body ((EuclideanSpace.equiv (Fin 3) ℝ).symm (point 3))
        ((EuclideanSpace.equiv (Fin 3) ℝ).symm (inward 3)) ∧
      IsSpatialCoulombClosure origin point inward μ := by
  let e := (EuclideanSpace.equiv (Fin 3) ℝ).symm
  have hInner (u v : Vector 3) : ⟪e u, e v⟫ = u ⬝ᵥ v := by
    simp [e, PiLp.inner_apply, dotProduct, mul_comm]
  obtain ⟨c, u, horth, hp, hm⟩ :=
    exists_perpendicular_antipodal_supports body (e origin) (e n) hunit hcompact hoff hhalf
  let s := ‖u‖
  have hs : 0 < s := norm_pos_iff.mpr hm.2.1
  let v := s⁻¹ • u
  have hvnorm : ‖v‖ = 1 := by
    change ‖s⁻¹ • u‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs)]
    exact inv_mul_cancel₀ hs.ne'
  have hsv : s • v = u := by
    change s • (s⁻¹ • u) = u
    rw [smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
  have hsupport (p w : EuclideanSpace ℝ (Fin 3)) (h : IsInwardSupport body p w) :
      IsInwardSupport body p (s⁻¹ • w) := by
    refine ⟨h.1, smul_ne_zero (inv_ne_zero hs.ne') h.2.1, ?_⟩
    intro x hx
    rw [real_inner_smul_left]
    exact mul_nonneg (inv_nonneg.mpr hs.le) (h.2.2 x hx)
  let point : Fin 4 → Vector 3 := ![origin - r • n, origin + r • n,
    e.symm (c - u), e.symm (c + u)]
  let inward : Fin 4 → Vector 3 := ![n, -n, e.symm v, e.symm (-v)]
  refine ⟨point, inward, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · change ∀ i, ‖e (inward i)‖ = 1
    intro i
    fin_cases i
    · exact hunit
    · change ‖e (-n)‖ = 1
      rw [map_neg, norm_neg, hunit]
    · change ‖e (e.symm v)‖ = 1
      rw [e.apply_symm_apply, hvnorm]
    · change ‖e (e.symm (-v))‖ = 1
      rw [e.apply_symm_apply, norm_neg, hvnorm]
  · change IsInwardSupport body (e (e.symm (c - u))) (e (e.symm v))
    simpa only [e.apply_symm_apply] using hsupport _ _ hm
  · change IsInwardSupport body (e (e.symm (c + u))) (e (e.symm (-v)))
    simpa only [e.apply_symm_apply, smul_neg] using hsupport _ _ hp
  · apply spatialCoulombClosure_of_two_antipodal_pairs origin (e.symm c) point inward
      r s hr hs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hμ
    · change origin - r • n - origin = -(r • n)
      abel
    · change origin + r • n - origin = r • n
      abel
    · change e.symm (c - u) - e.symm c = -(s • e.symm v)
      rw [map_sub, ← map_smul, hsv]
      abel
    · change e.symm (c + u) - e.symm c = s • e.symm v
      rw [map_add, ← map_smul, hsv]
      abel
    · rfl
    · change e.symm (-v) = -e.symm v
      rw [map_neg]
    · change n ≠ 0
      intro he
      rw [he, map_zero, norm_zero] at hunit
      exact zero_ne_one hunit
    · change e.symm v ≠ 0
      intro he
      have he' := congrArg e he
      rw [e.apply_symm_apply, map_zero] at he'
      rw [he', norm_zero] at hvnorm
      exact zero_ne_one hvnorm
    · change e.symm v ⬝ᵥ n = 0
      rw [← hInner, e.apply_symm_apply, real_inner_comm]
      change ⟪e n, s⁻¹ • u⟫ = 0
      rw [real_inner_smul_right, horth, mul_zero]

/-- A body with interior cannot lie on a rotation axis. -/
theorem exists_offAxis_point_of_interior_nonempty
    (body : Set (Vector 3)) (origin axis : Vector 3) (haxis : axis ≠ 0)
    (hinterior : (interior body).Nonempty) :
    ∃ q ∈ body, crossProduct axis (q - origin) ≠ 0 := by
  obtain ⟨p, hp⟩ := hinterior
  by_cases hpOff : crossProduct axis (p - origin) ≠ 0
  · exact ⟨p, interior_subset hp, hpOff⟩
  push Not at hpOff
  have hdir : ∃ v : Vector 3, crossProduct axis v ≠ 0 := by
    by_contra! h
    have h0 := congrFun (h (![0, 1, 0] : Vector 3)) (2 : Fin 3)
    have h1 := congrFun (h (![1, 0, 0] : Vector 3)) (2 : Fin 3)
    have h2 := congrFun (h (![1, 0, 0] : Vector 3)) (1 : Fin 3)
    simp [cross_apply] at h0 h1 h2
    apply haxis
    ext i
    fin_cases i <;> assumption
  obtain ⟨v, hv⟩ := hdir
  let path : ℝ → Vector 3 := fun t => p + t • v
  have hpath : Continuous path := continuous_const.add (continuous_id.smul continuous_const)
  have hc := hpath.continuousAt (x := (0 : ℝ))
  change Filter.Tendsto path (nhds (0 : ℝ)) (nhds (path 0)) at hc
  have hp0 : path 0 = p := by simp [path]
  rw [hp0] at hc
  have hnear := hc.eventually (mem_interior_iff_mem_nhds.mp hp)
  have hevent : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), path t ∈ body ∧ 0 < t := by
    filter_upwards [hnear.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht htpos
    exact ⟨ht, htpos⟩
  obtain ⟨t, htBody, ht⟩ := hevent.exists
  refine ⟨path t, htBody, ?_⟩
  have he : path t - origin = (p - origin) + t • v := by
    dsimp [path]
    abel
  rw [he, map_add, map_smul, hpOff, zero_add]
  exact smul_ne_zero ht.ne' hv

/-- A compact body containing an off-axis point also has an off-axis
frontier point. Maximize a linear functional of the rotation velocity. -/
theorem exists_offAxis_frontier_of_isCompact
    (body : Set (Vector 3)) (origin axis q : Vector 3)
    (hcompact : IsCompact body) (hq : q ∈ body)
    (hoff : crossProduct axis (q - origin) ≠ 0) :
    ∃ p ∈ frontier body, crossProduct axis (p - origin) ≠ 0 := by
  let u := crossProduct axis (q - origin)
  let L := crossProduct axis
  let level : Vector 3 → ℝ := fun x => u ⬝ᵥ L (x - origin)
  have hlevel : Continuous level := by
    unfold level L
    simp only [dotProduct, cross_apply, Fin.sum_univ_three, Pi.sub_apply]
    fun_prop
  obtain ⟨p, hp, hmax⟩ := hcompact.exists_isMaxOn ⟨q, hq⟩ hlevel.continuousOn
  have hu : 0 < u ⬝ᵥ u := by
    have hnon : 0 ≤ u ⬝ᵥ u := Finset.sum_nonneg fun i _ => mul_self_nonneg (u i)
    exact lt_of_le_of_ne hnon (fun hz => hoff (dotProduct_self_eq_zero.mp hz.symm))
  have hpval : 0 < level p := hu.trans_le (hmax hq)
  refine ⟨p, (mem_frontier_iff_notMem_interior hp).2 ?_, ?_⟩
  · intro hi
    let path : ℝ → Vector 3 := fun t => p + t • (q - origin)
    have hpath : Continuous path := by
      unfold path
      exact continuous_const.add (continuous_id.smul continuous_const)
    have hnear : ∀ᶠ t in nhds (0 : ℝ), path t ∈ body := by
      have hc := hpath.continuousAt (x := (0 : ℝ))
      change Filter.Tendsto path (nhds (0 : ℝ)) (nhds (path 0)) at hc
      have hp0 : path 0 = p := by simp [path]
      rw [hp0] at hc
      exact hc.eventually (mem_interior_iff_mem_nhds.mp hi)
    have hevent : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), path t ∈ body ∧ 0 < t := by
      filter_upwards [hnear.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht htpos
      exact ⟨ht, htpos⟩
    obtain ⟨t, htb, ht⟩ := hevent.exists
    have hlt : level p < level (path t) := by
      have he : path t - origin = (p - origin) + t • (q - origin) := by
        dsimp [path]
        abel
      change level p < u ⬝ᵥ L (path t - origin)
      rw [he, map_add, map_smul, dotProduct_add, dotProduct_smul, smul_eq_mul]
      change level p < level p + t * (u ⬝ᵥ u)
      linarith [mul_pos ht hu]
    exact (not_lt_of_ge (hmax htb)) hlt
  · intro hz
    have he : level p = 0 := by
      change u ⬝ᵥ crossProduct axis (p - origin) = 0
      rw [hz, dotProduct_zero]
    exact hpval.ne' he

/-- A curve in a local union of two inward inequalities has a first-order
rate of each sign among the two defining functions. -/
theorem derivative_rates_bracket_zero_of_local_union
    {f g : ℝ → ℝ} {a b : ℝ} (hf : HasDerivAt f a 0) (hg : HasDerivAt g b 0)
    (h : ∀ᶠ t in nhds (0 : ℝ), f 0 ≤ f t ∨ g 0 ≤ g t) :
    min a b ≤ 0 ∧ 0 ≤ max a b := by
  constructor
  · by_contra! hpos
    have ha := (lt_min_iff.mp hpos).1
    have hb := (lt_min_iff.mp hpos).2
    have hslope (k : ℝ → ℝ) (d : ℝ) (hd : HasDerivAt k d 0) (hdpos : 0 < d) :
        ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Iio 0), 0 < slope k 0 t :=
      ((hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl (0 : ℝ))).mp
        hd.hasDerivWithinAt).eventually (IsOpen.mem_nhds isOpen_Ioi hdpos)
    have hfalse : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Iio 0), False := by
      filter_upwards [h.filter_mono nhdsWithin_le_nhds, hslope f a hf ha, hslope g b hg hb,
        self_mem_nhdsWithin] with t ht hfa hgb hneg
      have htneg : t < 0 := hneg
      rw [slope_def_field, sub_zero] at hfa hgb
      exact ht.elim (fun hle => (not_lt_of_ge (div_nonpos_of_nonneg_of_nonpos
        (sub_nonneg.mpr hle) htneg.le)) hfa)
        (fun hle => (not_lt_of_ge (div_nonpos_of_nonneg_of_nonpos
          (sub_nonneg.mpr hle) htneg.le)) hgb)
    exact hfalse.exists.elim (fun _ hf => hf)
  · exact nonneg_max_derivative_of_right_local_union hf hg (h.filter_mono nhdsWithin_le_nhds)

/-- Two scalar rates bracketing zero admit a zero convex combination. -/
theorem exists_convexCombination_eq_zero_of_min_max {a b : ℝ}
    (hmin : min a b ≤ 0) (hmax : 0 ≤ max a b) :
    ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ s * a + (1 - s) * b = 0 := by
  have combine (x y : ℝ) (hx : x ≤ 0) (hy : 0 ≤ y) :
      ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ s * x + (1 - s) * y = 0 := by
    by_cases h : x = y
    · have hy' : y = 0 := le_antisymm (h ▸ hx) hy
      exact ⟨0, le_rfl, zero_le_one, by simp [hy']⟩
    · have hd : 0 < y - x := sub_pos.mpr (lt_of_le_of_ne (hx.trans hy) h)
      refine ⟨y / (y - x), div_nonneg hy hd.le, (div_le_one₀ hd).mpr (by linarith), ?_⟩
      field_simp [hd.ne']
      ring
  rcases le_total a b with hab | hba
  · exact combine a b (by simpa [min_eq_left hab] using hmin)
      (by simpa [max_eq_right hab] using hmax)
  · obtain ⟨s, hs, hs₁, he⟩ := combine b a (by simpa [min_eq_right hba] using hmin)
      (by simpa [max_eq_left hba] using hmax)
    exact ⟨1 - s, by linarith, by linarith, by linarith⟩

/-- At a concave dihedral contact described by the local union of two
inward face inequalities, an allowed convex combination of the two normals
annihilates the rotation velocity. A strict common inward direction
ensures that the combined normal is nonzero. -/
theorem exists_concave_contact_normal_of_local_union_and_rotation
    (body : Set (Vector 3)) (origin axis p n₁ n₂ : Vector 3) (haxis : axis ≠ 0)
    (f g : Vector 3 → ℝ) (Df Dg : Vector 3 →L[ℝ] ℝ)
    (hf : HasFDerivAt f Df p) (hg : HasFDerivAt g Dg p)
    (hDf : ∀ v, Df v = n₁ ⬝ᵥ v) (hDg : ∀ v, Dg v = n₂ ⬝ᵥ v)
    (hunion : ∀ᶠ x in nhdsWithin p body, f p ≤ f x ∨ g p ≤ g x)
    (horbit : ∀ t, rotationOrbit origin axis p t ∈ body)
    (hcommon : ∃ v : Vector 3, 0 < n₁ ⬝ᵥ v ∧ 0 < n₂ ⬝ᵥ v) :
    ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧
      (s • n₁ + (1 - s) • n₂ : Vector 3) ≠ 0 ∧
      (s • n₁ + (1 - s) • n₂) ⬝ᵥ crossProduct axis (p - origin) = 0 := by
  let curve := rotationOrbit origin axis p
  let velocity := crossProduct axis (p - origin)
  have hzero : curve 0 = p := rotationOrbit_zero origin axis p
  have hcurve : HasDerivAt curve velocity 0 := by
    apply hasDerivAt_pi.mpr
    intro j
    have h := rotationOrbit_isTrajectory origin axis p haxis 0 j
    simpa only [curve, velocity, rotationOrbit_zero, rigidVelocity, zero_add] using h
  have htends : Filter.Tendsto curve (nhds (0 : ℝ)) (nhdsWithin p body) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, Filter.Eventually.of_forall horbit⟩
    have hc := hcurve.continuousAt
    change Filter.Tendsto curve (nhds (0 : ℝ)) (nhds (curve 0)) at hc
    rwa [hzero] at hc
  have hfg : ∀ᶠ t in nhds (0 : ℝ), (f ∘ curve) 0 ≤ (f ∘ curve) t ∨
      (g ∘ curve) 0 ≤ (g ∘ curve) t := by
    simpa only [Function.comp_apply, hzero] using htends.eventually hunion
  have hfd := hf.comp_hasDerivAt_of_eq 0 hcurve hzero.symm
  have hgd := hg.comp_hasDerivAt_of_eq 0 hcurve hzero.symm
  obtain ⟨hl, hu⟩ := derivative_rates_bracket_zero_of_local_union hfd hgd hfg
  obtain ⟨s, hs, hs₁, he⟩ := exists_convexCombination_eq_zero_of_min_max hl hu
  rw [hDf, hDg] at he
  refine ⟨s, hs, hs₁, ?_, ?_⟩
  · obtain ⟨v, hv₁, hv₂⟩ := hcommon
    intro hz
    have hz' := congrArg (fun w : Vector 3 => w ⬝ᵥ v) hz
    change (s • n₁ + (1 - s) • n₂) ⬝ᵥ v = 0 ⬝ᵥ v at hz'
    rw [add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul,
      zero_dotProduct] at hz'
    by_cases h : s = 0
    · simp [h, hv₂.ne'] at hz'
    · have hp := mul_pos (lt_of_le_of_ne hs (Ne.symm h)) hv₁
      have hq := mul_nonneg (sub_nonneg.mpr hs₁) hv₂.le
      linarith
  · rw [add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    exact he

/-- A concave off-axis dihedral contact can supplement the axial pair with
an admissible combination of the two incident face normals. -/
theorem exists_spatialCoulombClosure_of_antipodal_pair_and_concave_rotation_face
    (body : Set (Vector 3)) (origin : Vector 3) (point : Fin 3 → Vector 3)
    (axis n₁ n₂ : Vector 3) (r : ℝ) (hr : 0 < r) (haxis : axis ≠ 0)
    (h0 : point 0 - origin = -(r • axis)) (h1 : point 1 - origin = r • axis)
    (hoff : crossProduct axis (point 2 - origin) ≠ 0)
    (f g : Vector 3 → ℝ) (Df Dg : Vector 3 →L[ℝ] ℝ)
    (hf : HasFDerivAt f Df (point 2)) (hg : HasFDerivAt g Dg (point 2))
    (hDf : ∀ v, Df v = n₁ ⬝ᵥ v) (hDg : ∀ v, Dg v = n₂ ⬝ᵥ v)
    (hunion : ∀ᶠ x in nhdsWithin (point 2) body, f (point 2) ≤ f x ∨ g (point 2) ≤ g x)
    (horbit : ∀ t, rotationOrbit origin axis (point 2) t ∈ body)
    (hcommon : ∃ v : Vector 3, 0 < n₁ ⬝ᵥ v ∧ 0 < n₂ ⬝ᵥ v)
    {μ : ℝ} (hμ : 0 < μ) :
    ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ (s • n₁ + (1 - s) • n₂ : Vector 3) ≠ 0 ∧
      IsSpatialCoulombClosure origin point ![axis, -axis, s • n₁ + (1 - s) • n₂] μ := by
  obtain ⟨s, hs, hs₁, hn, ht⟩ := exists_concave_contact_normal_of_local_union_and_rotation
    body origin axis (point 2) n₁ n₂ haxis f g Df Dg hf hg hDf hDg hunion horbit hcommon
  exact ⟨s, hs, hs₁, hn, spatialCoulombClosure_of_antipodal_pair_and_meridian_contact
    origin point _ r hr haxis rfl h0 h1 hoff ht hμ⟩

/-- An inward face inequality satisfied by the body near the contact makes
its derivative vanish along a two-sided rotation orbit in that body. -/
theorem contact_normal_dot_eq_zero_of_local_face_and_rotation
    (body : Set (Vector 3)) (origin axis p n : Vector 3) (haxis : axis ≠ 0)
    (level : Vector 3 → ℝ) (D : Vector 3 →L[ℝ] ℝ)
    (hlevel : HasFDerivAt level D p) (hD : ∀ v, D v = n ⬝ᵥ v)
    (hface : IsLocalMinOn level body p)
    (horbit : ∀ t, rotationOrbit origin axis p t ∈ body) :
    n ⬝ᵥ crossProduct axis (p - origin) = 0 := by
  let curve := rotationOrbit origin axis p
  have hzero : curve 0 = p := rotationOrbit_zero origin axis p
  have hcurve : HasDerivAt curve (crossProduct axis (p - origin)) 0 := by
    apply hasDerivAt_pi.mpr
    intro j
    have h := rotationOrbit_isTrajectory origin axis p haxis 0 j
    simpa only [curve, rotationOrbit_zero, rigidVelocity, zero_add] using h
  have hmono : Filter.Tendsto curve (nhds (0 : ℝ)) (nhdsWithin p body) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, Filter.Eventually.of_forall horbit⟩
    have hc := hcurve.continuousAt
    change Filter.Tendsto curve (nhds (0 : ℝ)) (nhds (curve 0)) at hc
    rwa [hzero] at hc
  have hmin : IsLocalMin (level ∘ curve) 0 := by
    have h := hmono.eventually hface
    change ∀ᶠ t in nhds (0 : ℝ), level (curve 0) ≤ level (curve t)
    simpa only [hzero] using h
  have hderiv := hlevel.comp_hasDerivAt_of_eq 0 hcurve hzero.symm
  rw [← hD]
  exact hmin.hasDerivAt_eq_zero hderiv

/-- An admissible off-axis contact on a local inward face inequality
supplements an axial antipodal pair. This applies to each incident face of
a convex dihedral edge described by an intersection of two inequalities. -/
theorem spatialCoulombClosure_of_antipodal_pair_and_local_rotation_face
    (body : Set (Vector 3)) (origin : Vector 3) (point inward : Fin 3 → Vector 3)
    (r : ℝ) (hr : 0 < r) (hn : inward 0 ≠ 0) (hOpp : inward 1 = -inward 0)
    (h0 : point 0 - origin = -(r • inward 0))
    (h1 : point 1 - origin = r • inward 0)
    (hoff : crossProduct (inward 0) (point 2 - origin) ≠ 0)
    (level : Vector 3 → ℝ) (D : Vector 3 →L[ℝ] ℝ)
    (hlevel : HasFDerivAt level D (point 2))
    (hD : ∀ v, D v = inward 2 ⬝ᵥ v)
    (hface : IsLocalMinOn level body (point 2))
    (horbit : ∀ t, rotationOrbit origin (inward 0) (point 2) t ∈ body)
    {μ : ℝ} (hμ : 0 < μ) : IsSpatialCoulombClosure origin point inward μ := by
  apply spatialCoulombClosure_of_antipodal_pair_and_meridian_contact
    origin point inward r hr hn hOpp h0 h1 hoff ?_ hμ
  exact contact_normal_dot_eq_zero_of_local_face_and_rotation
    body origin (inward 0) (point 2) (inward 2) hn level D hlevel hD hface horbit

/-- The compact-body selection step for an axial pair. A local contact
theorem may supply the admissible azimuthally tangent normal at the chosen
frontier point, without requiring that point to support the whole body. -/
theorem exists_three_contact_coulombClosure_of_compact_axial_pair
    (body : Set (Vector 3)) (admissible : Vector 3 → Vector 3 → Prop)
    (origin axis q : Vector 3) (r : ℝ)
    (hcompact : IsCompact body) (hq : q ∈ body)
    (hoff : crossProduct axis (q - origin) ≠ 0)
    (hr : 0 < r) (haxis : axis ≠ 0)
    (hfirst : admissible (origin - r • axis) axis)
    (hsecond : admissible (origin + r • axis) (-axis))
    (hcontact : ∀ p ∈ frontier body, crossProduct axis (p - origin) ≠ 0 →
      ∃ n : Vector 3, admissible p n ∧ n ⬝ᵥ crossProduct axis (p - origin) = 0)
    {μ : ℝ} (hμ : 0 < μ) :
    ∃ point inward : Fin 3 → Vector 3, point 2 ∈ frontier body ∧
      (∀ i, admissible (point i) (inward i)) ∧
      IsSpatialCoulombClosure origin point inward μ := by
  obtain ⟨p, hp, hpOff⟩ := exists_offAxis_frontier_of_isCompact
    body origin axis q hcompact hq hoff
  obtain ⟨n, hn, ht⟩ := hcontact p hp hpOff
  let point : Fin 3 → Vector 3 := ![origin - r • axis, origin + r • axis, p]
  let inward : Fin 3 → Vector 3 := ![axis, -axis, n]
  refine ⟨point, inward, hp, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact hfirst
    · exact hsecond
    · exact hn
  · apply spatialCoulombClosure_of_antipodal_pair_and_meridian_contact
      origin point inward r hr haxis rfl ?_ ?_ hpOff ht hμ
    · change origin - r • axis - origin = -(r • axis)
      abel
    · change origin + r • axis - origin = r • axis
      abel

/-- Three contacts suffice in the symmetric antipodal branch when off-axis
boundary points have one of the stated local models. A single inward
inequality covers a smooth face or either face at a convex edge. A union
covers a concave edge, with the paper's convex combinations admissible. -/
theorem exists_three_contact_coulombClosure_of_rotation_local_models
    (body : Set (Vector 3)) (admissible : Vector 3 → Vector 3 → Prop)
    (origin axis : Vector 3) (r : ℝ)
    (hcompact : IsCompact body) (hinterior : (interior body).Nonempty)
    (hr : 0 < r) (haxis : axis ≠ 0)
    (hfirst : admissible (origin - r • axis) axis)
    (hsecond : admissible (origin + r • axis) (-axis))
    (hsym : ∀ p ∈ body, ∀ t, rotationOrbit origin axis p t ∈ body)
    (hlocal : ∀ p ∈ frontier body, crossProduct axis (p - origin) ≠ 0 →
      (∃ (n : Vector 3) (f : Vector 3 → ℝ) (D : Vector 3 →L[ℝ] ℝ),
        admissible p n ∧ HasFDerivAt f D p ∧
        (∀ v, D v = n ⬝ᵥ v) ∧ IsLocalMinOn f body p) ∨
      (∃ (n₁ n₂ : Vector 3) (f g : Vector 3 → ℝ) (Df Dg : Vector 3 →L[ℝ] ℝ),
        (∀ s : ℝ, 0 ≤ s → s ≤ 1 → admissible p (s • n₁ + (1 - s) • n₂)) ∧
        HasFDerivAt f Df p ∧ HasFDerivAt g Dg p ∧
        (∀ v, Df v = n₁ ⬝ᵥ v) ∧ (∀ v, Dg v = n₂ ⬝ᵥ v) ∧
        (∀ᶠ x in nhdsWithin p body, f p ≤ f x ∨ g p ≤ g x) ∧
        ∃ v : Vector 3, 0 < n₁ ⬝ᵥ v ∧ 0 < n₂ ⬝ᵥ v))
    {μ : ℝ} (hμ : 0 < μ) :
    ∃ point inward : Fin 3 → Vector 3, point 2 ∈ frontier body ∧
      (∀ i, admissible (point i) (inward i)) ∧
      IsSpatialCoulombClosure origin point inward μ := by
  obtain ⟨q, hq, hoff⟩ := exists_offAxis_point_of_interior_nonempty body origin axis haxis hinterior
  apply exists_three_contact_coulombClosure_of_compact_axial_pair body admissible
    origin axis q r hcompact hq hoff hr haxis hfirst hsecond ?_ hμ
  intro p hp hpOff
  have hpBody : p ∈ body := by
    have hc : p ∈ closure body := frontier_subset_closure hp
    rwa [hcompact.isClosed.closure_eq] at hc
  have horbit := hsym p hpBody
  rcases hlocal p hp hpOff with ⟨n, f, D, hn, hdf, hD, hface⟩ |
      ⟨n₁, n₂, f, g, Df, Dg, hadm, hdf, hdg, hDf, hDg, hh, hcommon⟩
  · exact ⟨n, hn, contact_normal_dot_eq_zero_of_local_face_and_rotation
      body origin axis p n haxis f D hdf hD hface horbit⟩
  · obtain ⟨s, hs, hs₁, _, htan⟩ := exists_concave_contact_normal_of_local_union_and_rotation
      body origin axis p n₁ n₂ haxis f g Df Dg hdf hdg hDf hDg hh horbit hcommon
    exact ⟨s • n₁ + (1 - s) • n₂, hadm s hs hs₁, htan⟩

/-- An admissible off-axis finger whose rotation orbit lies in its
differentiable defining face is enough to supplement the axial pair. -/
theorem spatialCoulombClosure_of_antipodal_pair_and_rotation_face
    (origin : Vector 3) (point inward : Fin 3 → Vector 3) (r : ℝ)
    (hr : 0 < r) (hn : inward 0 ≠ 0) (hOpp : inward 1 = -inward 0)
    (h0 : point 0 - origin = -(r • inward 0))
    (h1 : point 1 - origin = r • inward 0)
    (hoff : crossProduct (inward 0) (point 2 - origin) ≠ 0)
    (level : Vector 3 → ℝ) (D : Vector 3 →L[ℝ] ℝ)
    (hlevel : HasFDerivAt level D (point 2))
    (hD : ∀ v, D v = inward 2 ⬝ᵥ v)
    (horbit : ∀ t, level (rotationOrbit origin (inward 0) (point 2) t) = level (point 2))
    {μ : ℝ} (hμ : 0 < μ) : IsSpatialCoulombClosure origin point inward μ := by
  apply spatialCoulombClosure_of_antipodal_pair_and_meridian_contact
    origin point inward r hr hn hOpp h0 h1 hoff ?_ hμ
  apply contact_normal_dot_eq_zero_of_boundary_curve
    (rotationOrbit_zero origin (inward 0) (point 2)) ?_ hlevel hD horbit
  intro j
  have h := rotationOrbit_isTrajectory origin (inward 0) (point 2) hn 0 j
  simpa only [rotationOrbit_zero, rigidVelocity, zero_add] using h

/-- In the regular sublevel model, failure of symmetry about the original
antipodal pair's axis supplies the two extra fingers required by the
four-contact construction. -/
theorem exists_four_contact_coulombClosure_of_sublevel_not_axisymmetric {ι : Type*}
    (origin : Vector 3) (point inward : ι → Vector 3) (p q : ι) (r : ℝ)
    (hr : 0 < r) (hn : inward p ≠ 0) (hopposite : inward q = -inward p)
    (hp : point p - origin = -(r • inward p)) (hq : point q - origin = r • inward p)
    (level : Vector 3 → ℝ) (D : Vector 3 → Vector 3 →L[ℝ] ℝ)
    (hlevel : ∀ x, HasFDerivAt level (D x) x)
    (hcontact : ∀ x, level x = 0 →
      ∃ i, point i = x ∧ ∃ scale : ℝ, 0 < scale ∧
        ∀ v, D x v = -(scale * (inward i ⬝ᵥ v)))
    (C : ℝ) (hdistance : ∀ x, 0 < level x →
      ∃ y, level y = 0 ∧ dist x y ≤ C * level x)
    (Lforward Lreverse : NNReal)
    (hLforward : LipschitzWith Lforward (fun x => D x (rigidVelocity origin 0 (inward p) x)))
    (hLreverse : LipschitzWith Lreverse (fun x => D x (rigidVelocity origin 0 (-inward p) x)))
    (hNoSym : ¬ ∀ x t, level (rotationOrbit origin (inward p) x t) ≤ 0 ↔ level x ≤ 0)
    {μ : ℝ} (hμ : 0 < μ) :
    ∃ contact : Fin 4 → ι, contact 0 = p ∧ contact 1 = q ∧
      IsSpatialCoulombClosure origin (fun i => point (contact i)) (fun i => inward (contact i)) μ := by
  obtain ⟨⟨pos, hpos⟩, ⟨neg, hneg⟩⟩ := exists_opposite_axial_moments_of_sublevel_not_axisymmetric
    origin (inward p) hn point inward level D hlevel hcontact C hdistance Lforward Lreverse hLforward hLreverse hNoSym
  let contact : Fin 4 → ι := ![p, q, pos, neg]
  exact ⟨contact, rfl, rfl, spatialCoulombClosure_of_antipodal_pair_and_opposite_axial_moments
    origin _ _ r hr hn hopposite hp hq hpos hneg hμ⟩

/-- The full antipodal case for a regular defining sublevel set. The
symmetric branch uses three contacts and the asymmetric branch four. -/
theorem exists_contact_coulombClosure_of_regular_sublevel_and_antipodal_pair {ι : Type*}
    (origin : Vector 3) (point inward : ι → Vector 3) (p q : ι) (r : ℝ)
    (hr : 0 < r) (hn : inward p ≠ 0) (hopposite : inward q = -inward p)
    (hp : point p - origin = -(r • inward p)) (hq : point q - origin = r • inward p)
    (level : Vector 3 → ℝ) (D : Vector 3 → Vector 3 →L[ℝ] ℝ)
    (hlevel : ∀ x, HasFDerivAt level (D x) x)
    (hcontact : ∀ x, level x = 0 →
      ∃ i, point i = x ∧ ∃ scale : ℝ, 0 < scale ∧
        ∀ v, D x v = -(scale * (inward i ⬝ᵥ v)))
    (hcompact : IsCompact {x | level x ≤ 0})
    (hinterior : (interior {x | level x ≤ 0}).Nonempty)
    (C : ℝ) (hdistance : ∀ x, 0 < level x →
      ∃ y, level y = 0 ∧ dist x y ≤ C * level x)
    (Lforward Lreverse : NNReal)
    (hLforward : LipschitzWith Lforward (fun x => D x (rigidVelocity origin 0 (inward p) x)))
    (hLreverse : LipschitzWith Lreverse (fun x => D x (rigidVelocity origin 0 (-inward p) x)))
    {μ : ℝ} (hμ : 0 < μ) :
    ∃ count : ℕ, count ≤ 4 ∧ ∃ contact : Fin count → ι,
      IsSpatialCoulombClosure origin (fun i => point (contact i)) (fun i => inward (contact i)) μ := by
  by_cases hsym : ∀ x t, level (rotationOrbit origin (inward p) x t) ≤ 0 ↔ level x ≤ 0
  · let body := {x | level x ≤ 0}
    let allowed (x n : Vector 3) := ∃ i, point i = x ∧ inward i = n
    have hfirst : allowed (origin - r • inward p) (inward p) := by
      refine ⟨p, ?_, rfl⟩
      calc
        point p = (point p - origin) + origin := (sub_add_cancel _ _).symm
        _ = origin - r • inward p := by rw [hp]; abel
    have hsecond : allowed (origin + r • inward p) (-inward p) := by
      refine ⟨q, ?_, hopposite⟩
      calc
        point q = (point q - origin) + origin := (sub_add_cancel _ _).symm
        _ = origin + r • inward p := by rw [hq, add_comm]
    obtain ⟨x, hx, hxOff⟩ := exists_offAxis_point_of_interior_nonempty body origin (inward p) hn hinterior
    have hface (y : Vector 3) (hy : y ∈ frontier body) :
        ∃ n, allowed y n ∧ n ⬝ᵥ crossProduct (inward p) (y - origin) = 0 := by
      have hyBody : y ∈ body := hcompact.isClosed.frontier_subset hy
      have hyNonpos : level y ≤ 0 := hyBody
      have hyLevel : level y = 0 := by
        apply le_antisymm hyNonpos
        by_contra! hneg
        have hcont : Continuous level := continuous_iff_continuousAt.mpr
          (fun z => (hlevel z).continuousAt)
        have hstrict : IsOpen {z | level z < 0} := isOpen_lt hcont continuous_const
        exact ((mem_frontier_iff_notMem_interior hyBody).1 hy)
          (interior_maximal (fun z hz => (show level z < 0 from hz).le) hstrict hneg)
      obtain ⟨i, hi, c, hc, hD⟩ := hcontact y hyLevel
      have hnormal (v : Vector 3) : (-D y) v = (c • inward i) ⬝ᵥ v := by
        rw [neg_apply, hD, neg_neg, smul_dotProduct, smul_eq_mul]
      have hmin : IsLocalMinOn (-level) body y := by
        filter_upwards [self_mem_nhdsWithin (s := body) (a := y)] with z hz
        change -level y ≤ -level z
        rw [hyLevel, neg_zero]
        exact neg_nonneg.mpr hz
      have htan := contact_normal_dot_eq_zero_of_local_face_and_rotation
        body origin (inward p) y (c • inward i) hn (-level) (-D y)
        (hlevel y).neg hnormal hmin (fun t => (hsym y t).2 hyNonpos)
      rw [smul_dotProduct, smul_eq_mul] at htan
      exact ⟨inward i, ⟨i, hi, rfl⟩, (mul_eq_zero.mp htan).resolve_left hc.ne'⟩
    obtain ⟨ps, ns, _, hallowed, hclosure⟩ :=
      exists_three_contact_coulombClosure_of_compact_axial_pair body allowed
        origin (inward p) x r hcompact hx hxOff hr hn hfirst hsecond
        (fun y hy _ => hface y hy) hμ
    choose contact hpoint hinward using hallowed
    refine ⟨3, by decide, contact, ?_⟩
    have hp' : (fun i => point (contact i)) = ps := funext hpoint
    have hn' : (fun i => inward (contact i)) = ns := funext hinward
    rwa [hp', hn']
  · obtain ⟨contact, _, _, hclosure⟩ :=
      exists_four_contact_coulombClosure_of_sublevel_not_axisymmetric
        origin point inward p q r hr hn hopposite hp hq level D hlevel hcontact C
        hdistance Lforward Lreverse hLforward hLreverse hsym hμ
    exact ⟨4, le_rfl, contact, hclosure⟩

end LeanSolid.RigidBody.Grasping
