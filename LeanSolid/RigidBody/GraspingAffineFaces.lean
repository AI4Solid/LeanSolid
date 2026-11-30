module

public import LeanSolid.RigidBody.GraspingFaces
public import LeanSolid.RigidBody.GraspingRotation
public import LeanSolid.RigidBody.GraspingInvariance
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-! # Finite affine halfspace bodies -/

@[expose] public section

noncomputable section

namespace LeanSolid.RigidBody.Grasping

open LeanSolid.Math Matrix Set Filter
open scoped NNReal

variable {ι : Type*}

/-- A halfspace level normalized to have value minus one at the common center. -/
def affineFaceLevel (center : Vector 3) (normal : Vector 3 →L[ℝ] ℝ) (x : Vector 3) : ℝ :=
  normal (x - center) - 1

/-- An intersection of affine halfspaces sharing a strict interior point. -/
def affineFaceBody (center : Vector 3) (normal : ι → Vector 3 →L[ℝ] ℝ) : Set (Vector 3) :=
  {x | ∀ i, affineFaceLevel center (normal i) x ≤ 0}

theorem center_mem_affineFaceBody (center : Vector 3) (normal : ι → Vector 3 →L[ℝ] ℝ) :
    center ∈ affineFaceBody center normal := by
  intro i
  simp [affineFaceLevel]

/-- An arbitrary affine halfspace system with a strict common point can be
normalized to the coordinates used by the face-witness theorem. -/
theorem affineFaceBody_eq_halfspaces_of_strict (center : Vector 3)
    (normal : ι → Vector 3 →L[ℝ] ℝ) (bound : ι → ℝ)
    (hstrict : ∀ i, normal i center < bound i) :
    affineFaceBody center (fun i => (bound i - normal i center)⁻¹ • normal i) =
      {x | ∀ i, normal i x ≤ bound i} := by
  ext x
  change (∀ i, affineFaceLevel center ((bound i - normal i center)⁻¹ • normal i) x ≤ 0) ↔
    ∀ i, normal i x ≤ bound i
  apply forall_congr'
  intro i
  have hgap : 0 < bound i - normal i center := sub_pos.mpr (hstrict i)
  rw [affineFaceLevel, smul_apply, smul_eq_mul,
    ← div_eq_inv_mul, sub_nonpos, div_le_iff₀ hgap, one_mul, map_sub, sub_le_sub_iff_right]

/-- The segment from an exterior point to the common center meets every
maximally violated face at the same feasible point. The distance constant is
uniform because the feasible body is bounded. -/
theorem affineFaceBody_has_face_witnesses (center : Vector 3)
    (normal : ι → Vector 3 →L[ℝ] ℝ)
    (hbounded : Bornology.IsBounded (affineFaceBody center normal)) :
    ∃ C : ℝ, ∀ i x, 0 < affineFaceLevel center (normal i) x →
      (∀ j, affineFaceLevel center (normal j) x ≤ affineFaceLevel center (normal i) x) →
      ∃ y ∈ affineFaceBody center normal, affineFaceLevel center (normal i) y = 0 ∧
        dist x y ≤ C * affineFaceLevel center (normal i) x := by
  obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp hbounded
  refine ⟨B + ‖center‖, fun i x hpos hmax => ?_⟩
  let m := affineFaceLevel center (normal i) x
  have hm : 0 < m := hpos
  have hden : 0 < 1 + m := by linarith
  let y := center + (1 + m)⁻¹ • (x - center)
  have hy : y - center = (1 + m)⁻¹ • (x - center) := by
    simp only [y, add_sub_cancel_left]
  have hi : normal i (x - center) = 1 + m := by
    dsimp only [m, affineFaceLevel]
    ring
  have hyLevel (j : ι) : affineFaceLevel center (normal j) y =
      (1 + m)⁻¹ * normal j (x - center) - 1 := by
    rw [affineFaceLevel, hy, map_smul, smul_eq_mul]
  have hyBody : y ∈ affineFaceBody center normal := by
    intro j
    have hj := hmax j
    change normal j (x - center) - 1 ≤ m at hj
    rw [hyLevel, sub_nonpos]
    calc
      _ ≤ (1 + m)⁻¹ * (1 + m) :=
        mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hden.le)
      _ = 1 := inv_mul_cancel₀ hden.ne'
  have hyFace : affineFaceLevel center (normal i) y = 0 := by
    rw [hyLevel, hi, inv_mul_cancel₀ hden.ne', sub_self]
  refine ⟨y, hyBody, hyFace, ?_⟩
  have hscale : (1 + m) • (y - center) = x - center := by
    rw [hy, smul_smul, mul_inv_cancel₀ hden.ne', one_smul]
  have hdiff : x - y = m • (y - center) := by
    rw [add_smul, one_smul] at hscale
    have he := congrArg (fun v : Vector 3 => v - (y - center)) hscale
    simpa only [add_sub_cancel_left, sub_sub_sub_cancel_right] using he.symm
  rw [dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos hm]
  calc
    _ ≤ m * (‖y‖ + ‖center‖) := mul_le_mul_of_nonneg_left (norm_sub_le _ _) hm.le
    _ ≤ m * (B + ‖center‖) := mul_le_mul_of_nonneg_left (add_le_add (hB y hyBody) le_rfl) hm.le
    _ = _ := mul_comm _ _

/-- Inward or tangent rigid velocity on the active faces of a bounded finite
affine intersection guarantees forward invariance, including at ties. -/
theorem rigidTrajectory_stays_in_affineFaceBody [Fintype ι]
    (center : Vector 3) (normal : ι → Vector 3 →L[ℝ] ℝ)
    (hbounded : Bornology.IsBounded (affineFaceBody center normal))
    (origin linear angular : Vector 3) (path : ℝ → Vector 3)
    (hpath : IsRigidVelocityTrajectory origin linear angular path)
    (hboundary : ∀ i y, y ∈ affineFaceBody center normal →
      affineFaceLevel center (normal i) y = 0 →
      normal i (rigidVelocity origin linear angular y) ≤ 0)
    (hstart : path 0 ∈ affineFaceBody center normal) :
    ∀ t, 0 ≤ t → path t ∈ affineFaceBody center normal := by
  let cross := (crossProduct angular).toContinuousLinearMap
  let rateLinear (i : ι) := (normal i).comp cross
  let L : ℝ≥0 := Finset.univ.sup fun i => ‖rateLinear i‖₊
  have hL (i : ι) : LipschitzWith L (fun x => normal i (rigidVelocity origin linear angular x)) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have he : normal i (rigidVelocity origin linear angular x) -
        normal i (rigidVelocity origin linear angular y) = rateLinear i (x - y) := by
      simp only [rigidVelocity, map_add, add_sub_add_left_eq_sub, ← map_sub, rateLinear,
        ContinuousLinearMap.comp_apply, cross, sub_sub_sub_cancel_right]
      rfl
    rw [dist_eq_norm, he]
    have hi : ‖rateLinear i‖₊ ≤ L :=
      Finset.le_sup (f := fun j => ‖rateLinear j‖₊) (Finset.mem_univ i)
    rw [dist_eq_norm x y]
    exact ((rateLinear i).le_opNorm (x - y)).trans
      (mul_le_mul_of_nonneg_right (show ‖rateLinear i‖ ≤ (L : ℝ) from hi) (norm_nonneg _))
  have hlevel (i : ι) (x : Vector 3) :
      HasFDerivAt (affineFaceLevel center (normal i)) (normal i) x := by
    have h := ((normal i).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const center)).sub_const 1
    change HasFDerivAt (affineFaceLevel center (normal i)) _ x at h
    simpa only [ContinuousLinearMap.comp_id] using h
  obtain ⟨C, hC⟩ := affineFaceBody_has_face_witnesses center normal hbounded
  exact rigidTrajectory_stays_in_finite_sublevels_of_face_witnesses origin linear angular path hpath
    (fun i => affineFaceLevel center (normal i)) (fun i _ => normal i) hlevel L C hL hboundary
    hC hstart

/-- Every active face normal is represented by an available inward contact,
up to a positive scale. Redundant halfspaces are allowed. -/
def AffineFaceContacts (center : Vector 3) (normal : ι → Vector 3 →L[ℝ] ℝ)
    {κ : Type*} (point inward : κ → Vector 3) : Prop :=
  ∀ i x, x ∈ affineFaceBody center normal → affineFaceLevel center (normal i) x = 0 →
    ∃ j, point j = x ∧ ∃ scale : ℝ, 0 < scale ∧
      ∀ v, normal i v = -(scale * (inward j ⬝ᵥ v))

/-- Theorem 2 for bounded finite affine halfspace bodies with complete active
face contacts. If positive spanning fails, the whole body is rotationally symmetric. -/
theorem exists_affineFaceBody_rotation_symmetry_of_not_positiveSpanning [Fintype ι]
    (center : Vector 3) (normal : ι → Vector 3 →L[ℝ] ℝ)
    (hbounded : Bornology.IsBounded (affineFaceBody center normal))
    {κ : Type*} (origin : Vector 3) (point inward : κ → Vector 3)
    (hcontact : AffineFaceContacts center normal point inward)
    (h : ¬ IsPositiveSpanning (fun i => spatialFinger origin (point i) (inward i))) :
    ∃ axis angular : Vector 3, angular ≠ 0 ∧
      ∀ x t, rotationOrbit axis angular x t ∈ affineFaceBody center normal ↔
        x ∈ affineFaceBody center normal := by
  obtain ⟨linear, angular, hnonzero, hside⟩ :=
    exists_oneSided_twist_of_not_positiveSpanning origin point inward h
  have hboundary (i : ι) (x : Vector 3) (hx : x ∈ affineFaceBody center normal)
      (hface : affineFaceLevel center (normal i) x = 0) :
      normal i (rigidVelocity origin (-linear) (-angular) x) ≤ 0 := by
    obtain ⟨j, hj, scale, hscale, hnormal⟩ := hcontact i x hx hface
    have hneg : rigidVelocity origin (-linear) (-angular) x =
        -rigidVelocity origin linear angular x := by
      simp only [rigidVelocity, map_neg, LinearMap.neg_apply, neg_add]
    rw [hneg, hnormal, dotProduct_neg, mul_neg, neg_neg, ← hj]
    exact mul_nonpos_of_nonneg_of_nonpos hscale.le (hside j)
  obtain ⟨path, hstart, hp⟩ := exists_rigidVelocityTrajectory origin (-linear) (-angular) center
  have hin := rigidTrajectory_stays_in_affineFaceBody center normal hbounded origin (-linear)
    (-angular) path hp hboundary (hstart.symm ▸ center_mem_affineFaceBody center normal)
  have hne : -linear ≠ 0 ∨ -angular ≠ 0 := by simpa only [neg_ne_zero] using hnonzero
  obtain ⟨hω, axis, haxis⟩ := exists_rotation_axis_of_bounded_trajectory _ hbounded origin
    (-linear) (-angular) hne path hin hp
  refine ⟨axis, -angular, hω, fun x t => ?_⟩
  have preserves (y : Vector 3) (hy : y ∈ affineFaceBody center normal) (s : ℝ) :
      rotationOrbit axis (-angular) y s ∈ affineFaceBody center normal := by
    have ht : IsRigidVelocityTrajectory origin (-linear) (-angular)
        (rotationOrbit axis (-angular) y) := by
      intro u i
      rw [haxis]
      simpa only [rigidVelocity, zero_add] using
        rotationOrbit_isTrajectory axis (-angular) y hω u i
    have hf := rigidTrajectory_stays_in_affineFaceBody center normal hbounded origin (-linear)
      (-angular) _ ht hboundary (by simpa using hy)
    exact mem_of_forward_mem_of_periodic
      (div_pos (mul_pos zero_lt_two Real.pi_pos) (angularSpeed_pos hω))
      (rotationOrbit_periodic axis (-angular) y hω) hf s
  refine ⟨fun hx => ?_, fun hx => preserves x hx t⟩
  have hy := preserves (rotationOrbit axis (-angular) x t) hx (-t)
  rw [← rotationOrbit_add axis (-angular) x hω, neg_add_cancel, rotationOrbit_zero] at hy
  exact hy

/-- The twelve-contact bound for a bounded finite affine body with no
continuous rotational symmetry, using complete active face contacts. -/
theorem exists_affineFaceBody_formClosure_card_le_twelve [Fintype ι]
    (center : Vector 3) (normal : ι → Vector 3 →L[ℝ] ℝ)
    (hbounded : Bornology.IsBounded (affineFaceBody center normal))
    {κ : Type*} (origin : Vector 3) (point inward : κ → Vector 3)
    (hcontact : AffineFaceContacts center normal point inward)
    (hNoSymmetry : ¬ ∃ axis angular : Vector 3, angular ≠ 0 ∧
      ∀ x t, rotationOrbit axis angular x t ∈ affineFaceBody center normal ↔
        x ∈ affineFaceBody center normal) :
    ∃ s : Finset κ, s.card ≤ 12 ∧
      IsFormClosure (fun i : s => spatialFinger origin (point i) (inward i)) := by
  apply exists_spatial_formClosure_card_le_twelve
    (fun i => spatialFinger origin (point i) (inward i))
  by_contra h
  exact hNoSymmetry
    (exists_affineFaceBody_rotation_symmetry_of_not_positiveSpanning center normal hbounded
      origin point inward hcontact h)

/-- The canonical contacts of an affine body consist of a feasible point
and one active face at that point. Distinct faces at a corner give distinct
contact directions. -/
abbrev AffineFaceContact (center : Vector 3) (normal : ι → Vector 3 →L[ℝ] ℝ) :=
  {p : ι × Vector 3 // p.2 ∈ affineFaceBody center normal ∧
    affineFaceLevel center (normal p.1) p.2 = 0}

/-- The inward force direction for an active face, normalized by its
Euclidean magnitude. -/
def affineFaceContactInward (center : Vector 3) (normal : ι → Vector 3 →L[ℝ] ℝ)
    (p : AffineFaceContact center normal) : Vector 3 :=
  let outward : Vector 3 := fun i => normal p.val.1 (Pi.single i 1)
  (-1 / angularSpeed outward) • outward

private theorem affineFaceContact_derivative
    (center : Vector 3) (normal : ι → Vector 3 →L[ℝ] ℝ)
    (p : AffineFaceContact center normal) :
    ∃ scale : ℝ, 0 < scale ∧
      ∀ v, normal p.val.1 v = -(scale * (affineFaceContactInward center normal p ⬝ᵥ v)) := by
  let i := p.val.1
  let x := p.val.2
  have hface : affineFaceLevel center (normal i) x = 0 := p.property.2
  let outward : Vector 3 := fun j => normal i (Pi.single j 1)
  have hdot (v : Vector 3) : normal i v = outward ⬝ᵥ v := by
    have h := congrArg (normal i) (pi_eq_sum_univ' v)
    simpa only [map_sum, map_smul, smul_eq_mul, dotProduct, outward, mul_comm] using h
  have hnonzero : outward ≠ 0 := by
    intro hz
    have h := hdot (x - center)
    rw [hz, zero_dotProduct] at h
    rw [affineFaceLevel, h] at hface
    norm_num at hface
  have hs := angularSpeed_pos hnonzero
  refine ⟨angularSpeed outward, hs, fun v => ?_⟩
  change normal i v = -(angularSpeed outward *
    (((-1 / angularSpeed outward) • outward) ⬝ᵥ v))
  rw [hdot, smul_dotProduct, smul_eq_mul, ← mul_assoc, ← mul_div_assoc,
    mul_div_cancel_left₀ _ hs.ne']
  ring

theorem canonical_affineFaceContacts (center : Vector 3) (normal : ι → Vector 3 →L[ℝ] ℝ) :
    AffineFaceContacts center normal
      (fun p : AffineFaceContact center normal => p.val.2) (affineFaceContactInward center normal) := by
  intro i x hx hface
  let p : AffineFaceContact center normal := ⟨(i, x), hx, hface⟩
  exact ⟨p, rfl, affineFaceContact_derivative center normal p⟩

/-- The twelve-contact result specialized to the canonical boundary contacts
of a bounded affine body. -/
theorem exists_canonical_affineFace_formClosure_card_le_twelve [Fintype ι]
    (center : Vector 3) (normal : ι → Vector 3 →L[ℝ] ℝ)
    (hbounded : Bornology.IsBounded (affineFaceBody center normal)) (origin : Vector 3)
    (hNoSymmetry : ¬ ∃ axis angular : Vector 3, angular ≠ 0 ∧
      ∀ x t, rotationOrbit axis angular x t ∈ affineFaceBody center normal ↔
        x ∈ affineFaceBody center normal) :
    ∃ s : Finset (AffineFaceContact center normal), s.card ≤ 12 ∧
      IsFormClosure (fun i : s =>
        spatialFinger origin i.val.val.2 (affineFaceContactInward center normal i.val)) :=
  exists_affineFaceBody_formClosure_card_le_twelve center normal hbounded origin
    (fun p : AffineFaceContact center normal => p.val.2)
    (affineFaceContactInward center normal) (canonical_affineFaceContacts center normal) hNoSymmetry

private theorem isClosed_affineFaceBody (center : Vector 3) (normal : ι → Vector 3 →L[ℝ] ℝ) :
    IsClosed (affineFaceBody center normal) := by
  have he : affineFaceBody center normal =
      ⋂ i, {x : Vector 3 | affineFaceLevel center (normal i) x ≤ 0} := by
    ext x
    simp [affineFaceBody]
  rw [he]
  exact isClosed_iInter fun i => isClosed_le
    (((normal i).continuous.comp (continuous_id.sub continuous_const)).sub continuous_const)
    continuous_const

/-- Active affine faces give the finite local inner faces at every point
of the frontier, including vertices with multiple active faces. -/
theorem affineFaceBody_hasInnerContactFaces {ι : Type} [Fintype ι]
    (center : Vector 3) (normal : ι → Vector 3 →L[ℝ] ℝ) :
    let e := EuclideanSpace.equiv (Fin 3) ℝ
    HasInnerContactFaces (e ⁻¹' affineFaceBody center normal)
      (fun p : AffineFaceContact center normal => p.val.2) (affineFaceContactInward center normal) := by
  classical
  let e := EuclideanSpace.equiv (Fin 3) ℝ
  let E := EuclideanSpace ℝ (Fin 3)
  dsimp only [HasInnerContactFaces]
  intro p hp
  have hpB : e p ∈ affineFaceBody center normal :=
    ((isClosed_affineFaceBody center normal).preimage e.continuous).frontier_subset hp
  let J := {i : ι // affineFaceLevel center (normal i) (e p) = 0}
  let K := {i : ι // affineFaceLevel center (normal i) (e p) ≠ 0}
  let face (j : J) (y : E) := -(normal j.val (e y - center))
  let D (j : J) := (-normal j.val).comp e.toContinuousLinearMap
  let w := e.symm center - p
  refine ⟨J, inferInstance, face, D, w, ?_, ?_, ?_, ?_⟩
  · intro j
    have h := ((-normal j.val).hasFDerivAt.comp p
      (e.toContinuousLinearMap.hasFDerivAt.sub_const center))
    change HasFDerivAt (fun y : E => (-normal j.val) (e y - center)) (D j) p at h
    simpa only [face, neg_apply] using h
  · have hinactive : ∀ᶠ y in nhds p,
        ∀ j : K, affineFaceLevel center (normal j.val) (e y) < 0 := by
      rw [Filter.eventually_all]
      intro j
      have hc : Continuous (fun y : E => affineFaceLevel center (normal j.val) (e y)) :=
        ((normal j.val).continuous.comp (e.continuous.sub continuous_const)).sub continuous_const
      exact hc.continuousAt.eventually
        (IsOpen.mem_nhds isOpen_Iio (lt_of_le_of_ne (hpB j.val) j.property))
    filter_upwards [hinactive] with y hy hall i
    by_cases hi : affineFaceLevel center (normal i) (e p) = 0
    · have h := hall ⟨i, hi⟩
      change -normal i (e p - center) ≤ -normal i (e y - center) at h
      dsimp [affineFaceLevel] at hi ⊢
      linarith
    · exact (hy ⟨i, hi⟩).le
  · intro j
    change 0 < -normal j.val (e (e.symm center - p))
    rw [map_sub e, e.apply_symm_apply, ← neg_sub, map_neg, neg_neg]
    have hj := j.property
    change normal j.val (e p - center) - 1 = 0 at hj
    linarith
  · intro j
    let i : AffineFaceContact center normal := ⟨(j.val, e p), hpB, j.property⟩
    obtain ⟨c, hc, he⟩ := affineFaceContact_derivative center normal i
    refine ⟨i, rfl, c, hc, fun v => ?_⟩
    change -normal i.val.1 (e v) = c * (affineFaceContactInward center normal i ⬝ᵥ e v)
    rw [he, neg_neg]

/-- Every canonical affine finger has its own inward defining inequality,
even at a vertex where several faces are active. -/
theorem affineFaceContact_mem_regularInwardContactGraph
    (center : Vector 3) (normal : ι → Vector 3 →L[ℝ] ℝ)
    (p : AffineFaceContact center normal) :
    (p.val.2, affineFaceContactInward center normal p) ∈
      regularInwardContactGraph (affineFaceBody center normal) := by
  obtain ⟨c, hc, he⟩ := affineFaceContact_derivative center normal p
  let face (x : Vector 3) := (-c⁻¹) * normal p.val.1 (x - center)
  let D := (-c⁻¹) • normal p.val.1
  refine ⟨p.property.1, face, D, ?_, ?_, ?_⟩
  · have hd := (normal p.val.1).hasFDerivAt.comp p.val.2
      ((hasFDerivAt_id p.val.2).sub_const center)
    have hm := hd.const_mul (-c⁻¹)
    simpa only [face, D, Function.comp_apply, id_eq, ContinuousLinearMap.comp_id] using hm
  · intro v
    change (-c⁻¹) * normal p.val.1 v = _
    rw [he, mul_neg, neg_mul, neg_neg, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
  · filter_upwards [self_mem_nhdsWithin] with y hy
    have hle := hy p.val.1
    have hp := p.property.2
    change normal p.val.1 (y - center) - 1 ≤ 0 at hle
    change normal p.val.1 (p.val.2 - center) - 1 = 0 at hp
    exact mul_le_mul_of_nonpos_left (by linarith) (neg_nonpos.mpr (inv_nonneg.mpr hc.le))

/-- The canonical contacts of a bounded affine halfspace body satisfy
the twelve-finger criterion in both directions. -/
theorem exists_canonical_affineFace_formClosure_card_le_twelve_iff {ι : Type} [Fintype ι]
    (center : Vector 3) (normal : ι → Vector 3 →L[ℝ] ℝ)
    (hbounded : Bornology.IsBounded (affineFaceBody center normal)) (origin : Vector 3) :
    (∃ s : Finset (AffineFaceContact center normal), s.card ≤ 12 ∧
      IsFormClosure (fun i : s =>
        spatialFinger origin i.val.val.2 (affineFaceContactInward center normal i.val))) ↔
      (∀ axisPoint axis : Vector 3, axis ≠ 0 →
        ¬ ∀ x t, rotationOrbit axisPoint axis x t ∈ affineFaceBody center normal ↔
          x ∈ affineFaceBody center normal) := by
  let e := EuclideanSpace.equiv (Fin 3) ℝ
  let B := e ⁻¹' affineFaceBody center normal
  have hcompact : IsCompact (affineFaceBody center normal) :=
    Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_affineFaceBody center normal, hbounded⟩
  have hB : IsCompact B := e.toHomeomorph.isCompact_preimage.mpr hcompact
  have hne : B.Nonempty := ⟨e.symm center, by
    change e (e.symm center) ∈ affineFaceBody center normal
    rw [e.apply_symm_apply]
    exact center_mem_affineFaceBody center normal⟩
  have hgraph : e.symm ⁻¹' B = affineFaceBody center normal := by
    ext x
    change e (e.symm x) ∈ affineFaceBody center normal ↔ x ∈ affineFaceBody center normal
    rw [e.apply_symm_apply]
  have hnormal (p : AffineFaceContact center normal) :
      affineFaceContactInward center normal p ∈ convexHull ℝ
        {u | (p.val.2, u) ∈ closure (regularInwardContactGraph (e.symm ⁻¹' B))} := by
    apply subset_convexHull ℝ
    change (p.val.2, affineFaceContactInward center normal p) ∈
      closure (regularInwardContactGraph (e.symm ⁻¹' B))
    rw [hgraph]
    exact subset_closure (affineFaceContact_mem_regularInwardContactGraph center normal p)
  have h := exists_spatial_formClosure_card_le_twelve_iff_no_rotation_symmetry
    B hB hne origin (fun p : AffineFaceContact center normal => p.val.2)
    (affineFaceContactInward center normal) (affineFaceBody_hasInnerContactFaces center normal) hnormal
  have hmem (x : Vector 3) : (EuclideanSpace.equiv (Fin 3) ℝ).symm x ∈ B ↔
      x ∈ affineFaceBody center normal := by
    change e (e.symm x) ∈ affineFaceBody center normal ↔ _
    rw [e.apply_symm_apply]
  simpa only [hmem] using h

/-- For a finite union of affine pieces, it suffices at each frontier point
to have one incident piece whose active face fingers are available on the
union. The piece can depend on the point. -/
theorem affineFaceUnion_hasInnerContactFaces {κ ι : Type} [Fintype ι]
    {σ : Type*} (center : κ → Vector 3) (normal : κ → ι → Vector 3 →L[ℝ] ℝ)
    (point inward : σ → Vector 3)
    (hcontact : ∀ x ∈ frontier (⋃ k, affineFaceBody (center k) (normal k)),
      ∃ k, x ∈ affineFaceBody (center k) (normal k) ∧
        ∀ p : AffineFaceContact (center k) (normal k), p.val.2 = x →
          ∃ i, point i = x ∧ inward i = affineFaceContactInward (center k) (normal k) p) :
    let e := EuclideanSpace.equiv (Fin 3) ℝ
    HasInnerContactFaces (e ⁻¹' (⋃ k, affineFaceBody (center k) (normal k))) point inward := by
  let e := EuclideanSpace.equiv (Fin 3) ℝ
  let U := ⋃ k, affineFaceBody (center k) (normal k)
  dsimp only [HasInnerContactFaces]
  intro p hp
  have hpFront : e p ∈ frontier U := by
    change p ∈ e.toHomeomorph ⁻¹' frontier U
    rw [e.toHomeomorph.preimage_frontier]
    exact hp
  obtain ⟨k, hk, hmatch⟩ := hcontact (e p) hpFront
  have hsub : e ⁻¹' affineFaceBody (center k) (normal k) ⊆ e ⁻¹' U :=
    preimage_mono (subset_iUnion (fun k => affineFaceBody (center k) (normal k)) k)
  have hpPiece : p ∈ frontier (e ⁻¹' affineFaceBody (center k) (normal k)) := by
    refine (mem_frontier_iff_notMem_interior (show p ∈ e ⁻¹' affineFaceBody (center k) (normal k) from hk)).2 ?_
    intro hint
    exact hp.2 (interior_mono hsub hint)
  have hlocal := affineFaceBody_hasInnerContactFaces (center k) (normal k)
  obtain ⟨J, _, face, D, w, hderiv, hbody, hw, hfaces⟩ := hlocal p hpPiece
  refine ⟨J, inferInstance, face, D, w, hderiv,
    hbody.mono (fun _ hy hf => hsub (hy hf)), hw, ?_⟩
  intro j
  obtain ⟨q, hq, c, hc, hD⟩ := hfaces j
  obtain ⟨i, hi, hin⟩ := hmatch q hq
  exact ⟨i, hi, c, hc, fun v => by rw [hin]; exact hD v⟩

/-- The frictionless twelve-finger upper bound for finite unions of bounded
affine pieces with the incident-piece contact condition. -/
theorem exists_affineFaceUnion_formClosure_card_le_twelve
    {κ ι : Type} [Fintype κ] [Nonempty κ] [Fintype ι] {σ : Type*}
    (center : κ → Vector 3) (normal : κ → ι → Vector 3 →L[ℝ] ℝ)
    (hbounded : ∀ k, Bornology.IsBounded (affineFaceBody (center k) (normal k)))
    (origin : Vector 3) (point inward : σ → Vector 3)
    (hcontact : ∀ x ∈ frontier (⋃ k, affineFaceBody (center k) (normal k)),
      ∃ k, x ∈ affineFaceBody (center k) (normal k) ∧
        ∀ p : AffineFaceContact (center k) (normal k), p.val.2 = x →
          ∃ i, point i = x ∧ inward i = affineFaceContactInward (center k) (normal k) p)
    (hNoSym : ∀ axisPoint axis : Vector 3, axis ≠ 0 →
      ¬ ∀ x t, rotationOrbit axisPoint axis x t ∈ (⋃ k, affineFaceBody (center k) (normal k)) ↔
        x ∈ (⋃ k, affineFaceBody (center k) (normal k))) :
    ∃ s : Finset σ, s.card ≤ 12 ∧ IsFormClosure (fun i : s =>
      spatialFinger origin (point i) (inward i)) := by
  let e := EuclideanSpace.equiv (Fin 3) ℝ
  let U := ⋃ k, affineFaceBody (center k) (normal k)
  let B := e ⁻¹' U
  have hU : IsCompact U := isCompact_iUnion fun k =>
    Metric.isCompact_iff_isClosed_bounded.mpr
      ⟨isClosed_affineFaceBody (center k) (normal k), hbounded k⟩
  have hB : IsCompact B := e.toHomeomorph.isCompact_preimage.mpr hU
  obtain ⟨k⟩ := (inferInstance : Nonempty κ)
  have hne : B.Nonempty := ⟨e.symm (center k), by
    change e (e.symm (center k)) ∈ U
    rw [e.apply_symm_apply]
    exact mem_iUnion.mpr ⟨k, center_mem_affineFaceBody (center k) (normal k)⟩⟩
  apply exists_spatial_formClosure_card_le_twelve_of_inner_faces B hB hne origin point inward
    (affineFaceUnion_hasInnerContactFaces center normal point inward hcontact)
  change ∀ axisPoint axis : Vector 3, axis ≠ 0 →
    ¬ ∀ x t, e.symm (rotationOrbit axisPoint axis x t) ∈ B ↔ e.symm x ∈ B
  intro axisPoint axis haxis hs
  apply hNoSym axisPoint axis haxis
  intro x t
  have h := hs x t
  change e (e.symm (rotationOrbit axisPoint axis x t)) ∈ U ↔ e (e.symm x) ∈ U at h
  simpa only [e.apply_symm_apply] using h

/-- Exposed points of a fixed affine face can approach a seam. Their
constant inward normal then belongs to the limiting contact graph of the
whole body at the seam, even if that face inequality fails locally there. -/
theorem affineFaceContact_mem_closure_regularGraph_of_exposed_approach
    (body : Set (Vector 3)) (center : Vector 3) (normal : ι → Vector 3 →L[ℝ] ℝ)
    (p : AffineFaceContact center normal)
    (happroach : p.val.2 ∈ closure {x | x ∈ body ∧ x ∈ affineFaceBody center normal ∧
      affineFaceLevel center (normal p.val.1) x = 0 ∧
      ∀ᶠ y in nhdsWithin x body, y ∈ affineFaceBody center normal}) :
    (p.val.2, affineFaceContactInward center normal p) ∈ closure (regularInwardContactGraph body) := by
  let exposed := {x | x ∈ body ∧ x ∈ affineFaceBody center normal ∧
    affineFaceLevel center (normal p.val.1) x = 0 ∧
    ∀ᶠ y in nhdsWithin x body, y ∈ affineFaceBody center normal}
  let lift (x : Vector 3) := (x, affineFaceContactInward center normal p)
  have hlift : Continuous lift := continuous_id.prodMk continuous_const
  have hsubset : lift '' exposed ⊆ regularInwardContactGraph body := by
    rintro _ ⟨x, ⟨hx, hpiece, hactive, hlocal⟩, rfl⟩
    let q : AffineFaceContact center normal := ⟨(p.val.1, x), hpiece, hactive⟩
    exact regularInwardContactGraph_of_local_subset (affineFaceBody center normal) body x
      (affineFaceContactInward center normal p) hx
      (affineFaceContact_mem_regularInwardContactGraph center normal q) hlocal
  have himage := image_closure_subset_closure_image hlift
    (show lift p.val.2 ∈ lift '' closure exposed from ⟨p.val.2, happroach, rfl⟩)
  exact closure_mono hsubset himage

/-- If both incident facet normals arise by exposed approach, any allowed
concave convex combination belongs to the normal hull at the seam. -/
theorem convexCombination_mem_limit_normals_of_affine_faces
    (body : Set (Vector 3)) (p n m : Vector 3) (a b : ℝ)
    (hn : (p, n) ∈ closure (regularInwardContactGraph body))
    (hm : (p, m) ∈ closure (regularInwardContactGraph body))
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a • n + b • m ∈ convexHull ℝ {u | (p, u) ∈ closure (regularInwardContactGraph body)} := by
  let normals : Set (Vector 3) := {u | (p, u) ∈ closure (regularInwardContactGraph body)}
  exact (convex_convexHull ℝ normals)
    (subset_convexHull ℝ normals hn) (subset_convexHull ℝ normals hm) ha hb hab

/-- Near a point outside every other closed piece, a finite union locally
lies inside the selected piece. -/
theorem eventually_mem_piece_of_mem_finiteUnion_unique {κ : Type*} [Finite κ]
    (piece : κ → Set (Vector 3)) (hclosed : ∀ k, IsClosed (piece k))
    (k : κ) (x : Vector 3) (hunique : ∀ j, j ≠ k → x ∉ piece j) :
    ∀ᶠ y in nhdsWithin x (⋃ j, piece j), y ∈ piece k := by
  classical
  let other := ⋂ j : {j : κ // j ≠ k}, (piece j.val)ᶜ
  have hopen : IsOpen other := isOpen_iInter_of_finite fun j => (hclosed j.val).isOpen_compl
  have hx : x ∈ other := mem_iInter.mpr fun j => hunique j.val j.property
  have hnear : ∀ᶠ y in nhdsWithin x (⋃ j, piece j), y ∈ other :=
    (show ∀ᶠ y in nhds x, y ∈ other from hopen.mem_nhds hx).filter_mono nhdsWithin_le_nhds
  filter_upwards [hnear, self_mem_nhdsWithin] with y hy hyUnion
  obtain ⟨j, hj⟩ := mem_iUnion.mp hyUnion
  by_cases h : j = k
  · exact h ▸ hj
  · exact ((mem_iInter.mp hy ⟨j, h⟩) hj).elim

/-- An affine seam normal is a limiting contact normal if the seam point
is approached by points on its face belonging to no other piece. -/
theorem affineFaceUnion_mem_closure_regularGraph_of_unique_piece_approach
    {κ ι : Type*} [Finite κ] (center : κ → Vector 3)
    (normal : κ → ι → Vector 3 →L[ℝ] ℝ) (k : κ)
    (p : AffineFaceContact (center k) (normal k))
    (happroach : p.val.2 ∈ closure {x | x ∈ affineFaceBody (center k) (normal k) ∧
      affineFaceLevel (center k) (normal k p.val.1) x = 0 ∧
      ∀ j, j ≠ k → x ∉ affineFaceBody (center j) (normal j)}) :
    (p.val.2, affineFaceContactInward (center k) (normal k) p) ∈
      closure (regularInwardContactGraph (⋃ j, affineFaceBody (center j) (normal j))) := by
  apply affineFaceContact_mem_closure_regularGraph_of_exposed_approach
  apply closure_mono ?_ happroach
  intro x hx
  rcases hx with ⟨hpiece, hface, hunique⟩
  refine ⟨mem_iUnion.mpr ⟨k, hpiece⟩, hpiece, hface, ?_⟩
  exact eventually_mem_piece_of_mem_finiteUnion_unique
    (fun j => affineFaceBody (center j) (normal j))
    (fun j => isClosed_affineFaceBody (center j) (normal j)) k x hunique

/-- A straight segment within the selected face certifies exposed
approach if, for every other piece, one of its inequalities is already
nonnegative at the seam and is strictly violated at the far endpoint. -/
theorem affineFaceUnion_mem_closure_regularGraph_of_exposed_segment
    {κ ι : Type*} [Finite κ] (center : κ → Vector 3)
    (normal : κ → ι → Vector 3 →L[ℝ] ℝ) (k : κ)
    (p : AffineFaceContact (center k) (normal k)) (q : Vector 3)
    (hq : q ∈ affineFaceBody (center k) (normal k))
    (hqFace : affineFaceLevel (center k) (normal k p.val.1) q = 0)
    (hout : ∀ j, j ≠ k → ∃ i,
      0 ≤ affineFaceLevel (center j) (normal j i) p.val.2 ∧
      0 < affineFaceLevel (center j) (normal j i) q) :
    (p.val.2, affineFaceContactInward (center k) (normal k) p) ∈
      closure (regularInwardContactGraph (⋃ j, affineFaceBody (center j) (normal j))) := by
  apply affineFaceUnion_mem_closure_regularGraph_of_unique_piece_approach
  let x := p.val.2
  let path (t : ℝ) := (1 - t) • x + t • q
  have hc : Continuous path :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have htends : Tendsto path (nhdsWithin (0 : ℝ) (Ioi 0)) (nhds x) :=
    (hc.tendsto' _ _ (by simp [path])).mono_left nhdsWithin_le_nhds
  apply mem_closure_of_tendsto htends
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht
  have hlin (j : κ) (i : ι) :
      affineFaceLevel (center j) (normal j i) (path t) =
        (1 - t) * affineFaceLevel (center j) (normal j i) x +
          t * affineFaceLevel (center j) (normal j i) q := by
    have hsub : path t - center j = (1 - t) • (x - center j) + t • (q - center j) := by
      dsimp [path]
      module
    rw [affineFaceLevel, hsub, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    unfold affineFaceLevel
    ring
  refine ⟨?_, ?_, ?_⟩
  · intro i
    rw [hlin]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.2.le) (p.property.1 i))
      (mul_nonpos_of_nonneg_of_nonpos ht.1.le (hq i))
  · rw [hlin, p.property.2, hqFace, mul_zero, mul_zero, add_zero]
  · intro j hj hmem
    obtain ⟨i, hi, hiq⟩ := hout j hj
    have hpos : 0 < affineFaceLevel (center j) (normal j i) (path t) := by
      rw [hlin]
      exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2.le) hi) (mul_pos ht.1 hiq)
    exact hpos.not_ge (hmem i)

end LeanSolid.RigidBody.Grasping
