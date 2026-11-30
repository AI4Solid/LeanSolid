module

public import LeanSolid.RigidBody.GraspingAxisymmetric
public import Mathlib.Analysis.Convex.Strict
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-! # Support points and widths of convex bodies -/

@[expose] public section

noncomputable section

namespace LeanSolid.RigidBody.Grasping

open Set Filter
open scoped Topology NNReal

section SupportWidth

open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A body containing a closed ball of radius `r` and having all its
directional widths bounded by the diameter is exactly that ball. -/
theorem eq_closedBall_of_support_width_le_diameter
    (body : Set E) (center : E) (r : ℝ) (hr : 0 ≤ r)
    (hball : Metric.closedBall center r ⊆ body)
    (hwidth : ∀ n : E, ‖n‖ = 1 → ∀ x ∈ body, ∀ y ∈ body, ⟪n, x - y⟫ ≤ 2 * r) :
    body = Metric.closedBall center r := by
  apply Set.Subset.antisymm _ hball
  intro x hx
  rw [Metric.mem_closedBall, dist_eq_norm]
  by_contra! hout
  let d := ‖x - center‖
  have hd : 0 < d := hr.trans_lt hout
  let n := d⁻¹ • (x - center)
  have hn : ‖n‖ = 1 := by
    change ‖d⁻¹ • (x - center)‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd)]
    exact inv_mul_cancel₀ hd.ne'
  have hdir : d • n = x - center := by
    change d • (d⁻¹ • (x - center)) = x - center
    rw [smul_smul, mul_inv_cancel₀ hd.ne', one_smul]
  let y := center - r • n
  have hy : y ∈ Metric.closedBall center r := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have he : y - center = -(r • n) := by dsimp [y]; abel
    rw [he, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr, hn, mul_one]
  have hh := hwidth n hn x hx y (hball hy)
  have he : x - y = (d + r) • n := by
    rw [add_smul, hdir]
    dsimp [y]
    abel
  rw [he, real_inner_smul_right, real_inner_self_eq_norm_sq, hn, one_pow, mul_one] at hh
  exact hout.not_ge (by linarith [hh])

/-- The width of a body is the same, attained support separation in
each unit direction. -/
def HasConstantSupportWidth (body : Set E) (width : ℝ) : Prop :=
  ∀ n : E, ‖n‖ = 1 →
    (∀ x ∈ body, ∀ y ∈ body, ⟪n, x - y⟫ ≤ width) ∧
    ∃ x ∈ body, ∃ y ∈ body, ⟪n, x - y⟫ = width

/-- An inscribed ball in a constant-width body cannot have an opposite
pair of supporting contacts unless the body is the ball itself. -/
theorem eq_closedBall_of_constant_width_and_antipodal_supports
    (body : Set E) (center axis : E) (r width : ℝ) (hr : 0 ≤ r)
    (haxis : ‖axis‖ = 1) (hball : Metric.closedBall center r ⊆ body)
    (hwidth : HasConstantSupportWidth body width)
    (hupper : ∀ x ∈ body, ⟪axis, x - center⟫ ≤ r)
    (hlower : ∀ x ∈ body, -r ≤ ⟪axis, x - center⟫) :
    body = Metric.closedBall center r := by
  obtain ⟨_, x, hx, y, hy, he⟩ := hwidth axis haxis
  have he' : x - y = (x - center) - (y - center) := by abel
  rw [he', inner_sub_right] at he
  have hle : width ≤ 2 * r := by linarith [hupper x hx, hlower y hy]
  exact eq_closedBall_of_support_width_le_diameter body center r hr hball
    (fun n hn u hu v hv => ((hwidth n hn).1 u hu v hv).trans hle)

/-- The support-width result expressed directly in terms of the two
inward supporting contacts on a diameter. -/
theorem eq_closedBall_of_constant_width_and_diametral_contacts
    (body : Set E) (center axis : E) (r width : ℝ) (hr : 0 ≤ r)
    (haxis : ‖axis‖ = 1) (hball : Metric.closedBall center r ⊆ body)
    (hwidth : HasConstantSupportWidth body width)
    (hfront : IsInwardSupport body (center + r • axis) (-axis))
    (hback : IsInwardSupport body (center - r • axis) axis) :
    body = Metric.closedBall center r := by
  apply eq_closedBall_of_constant_width_and_antipodal_supports body center axis r width
    hr haxis hball hwidth
  · intro x hx
    have h := hfront.2.2 x hx
    have he : x - (center + r • axis) = x - center - r • axis := by abel
    rw [he, inner_neg_left, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, haxis, one_pow, mul_one] at h
    linarith
  · intro x hx
    have h := hback.2.2 x hx
    have he : x - (center - r • axis) = x - center + r • axis := by abel
    rw [he, inner_add_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, haxis, one_pow, mul_one] at h
    linarith

/-- In a nonball of constant support width every inscribed ball has
diameter strictly smaller than the width. -/
theorem diameter_lt_constant_width_of_ne_closedBall
    (body : Set E) (center : E) (r width : ℝ) (hr : 0 ≤ r)
    (hball : Metric.closedBall center r ⊆ body)
    (hwidth : HasConstantSupportWidth body width) (hne : body ≠ Metric.closedBall center r) :
    2 * r < width := by
  by_contra! hle
  exact hne (eq_closedBall_of_support_width_le_diameter body center r hr hball
    (fun n hn x hx y hy => ((hwidth n hn).1 x hx y hy).trans hle))

/-- A differentiable inward defining inequality on a convex body is a
global supporting inequality for its inward normal. -/
theorem isInwardSupport_of_convex_local_face
    (body : Set E) (hconvex : Convex ℝ body) (p n : E)
    (hp : p ∈ body) (hn : n ≠ 0) (f : E → ℝ) (c : ℝ) (hc : 0 < c)
    (hderiv : HasFDerivAt f (c • innerSL ℝ n) p) (hmin : IsLocalMinOn f body p) :
    IsInwardSupport body p n := by
  refine ⟨hp, hn, fun x hx => ?_⟩
  have ht := sub_mem_posTangentConeAt_of_segment_subset (hconvex.segment_subset hp hx)
  have h := hmin.hasFDerivWithinAt_nonneg hderiv.hasFDerivWithinAt ht
  change 0 ≤ c * ⟪n, x - p⟫ at h
  exact nonneg_of_mul_nonneg_right h hc

/-- In a strictly convex body a support plane meets the body at only
one point: otherwise the midpoint would be both interior and supported. -/
theorem IsInwardSupport.inner_pos_of_strictConvex
    {body : Set E} {p n q : E} (hs : IsInwardSupport body p n)
    (hconvex : StrictConvex ℝ body) (hq : q ∈ body) (hne : q ≠ p) :
    0 < ⟪n, q - p⟫ := by
  have hnonneg := hs.2.2 q hq
  by_contra! hle
  have hz : ⟪n, q - p⟫ = 0 := le_antisymm hle hnonneg
  let z := (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q
  have hzint : z ∈ interior body :=
    hconvex hs.1 hq (Ne.symm hne) (by norm_num) (by norm_num) (by norm_num)
  have he : z - p = (1 / 2 : ℝ) • (q - p) := by
    dsimp [z]
    module
  have hzn : ⟪n, z - p⟫ = 0 := by rw [he, real_inner_smul_right, hz, mul_zero]
  have hsupport : IsInwardSupport body z n := by
    refine ⟨interior_subset hzint, hs.2.1, fun x hx => ?_⟩
    have he' : x - z = (x - p) - (z - p) := by abel
    rw [he', inner_sub_right, hzn, sub_zero]
    exact hs.2.2 x hx
  exact hsupport.mem_frontier.2 hzint

/-- For a compact strictly convex body, the global inward supporting
point depends continuously on any continuous family of nonzero normals. -/
theorem exists_continuous_support_points_of_strictConvex
    {T : Type*} [TopologicalSpace T] (body : Set E)
    (hcompact : IsCompact body) (hne : body.Nonempty) (hconvex : StrictConvex ℝ body)
    (normal : T → E) (hc : Continuous normal) (hn : ∀ t, normal t ≠ 0) :
    ∃ point : T → E, Continuous point ∧ ∀ t, IsInwardSupport body (point t) (normal t) := by
  classical
  have exists_support (t : T) : ∃ p : body, IsInwardSupport body p.val (normal t) := by
    have hcont : Continuous (fun x : E => ⟪normal t, x⟫) := continuous_const.inner continuous_id
    obtain ⟨p, hp, hmin⟩ := hcompact.exists_isMinOn hne hcont.continuousOn
    refine ⟨⟨p, hp⟩, hp, hn t, fun x hx => ?_⟩
    rw [inner_sub_right]
    exact sub_nonneg.mpr (hmin hx)
  choose point hp using exists_support
  have unique (t : T) (q : body) (hq : IsInwardSupport body q.val (normal t)) :
      point t = q := by
    apply Subtype.ext
    by_contra he
    have h₁ := (hp t).inner_pos_of_strictConvex hconvex q.property (Ne.symm he)
    have h₂ := hq.2.2 (point t).val (point t).property
    rw [← neg_sub, inner_neg_right] at h₂
    linarith
  have : CompactSpace body := isCompact_iff_compactSpace.mp hcompact
  have graph_eq : point.graph =
      ⋂ q : body, {z : T × body | 0 ≤ ⟪normal z.1, q.val - z.2.val⟫} := by
    ext z
    constructor
    · intro hz
      change point z.1 = z.2 at hz
      apply mem_iInter.mpr
      intro q
      change 0 ≤ ⟪normal z.1, q.val - z.2.val⟫
      rw [← hz]
      exact (hp z.1).2.2 q.val q.property
    · intro hz
      change point z.1 = z.2
      apply unique
      exact ⟨z.2.property, hn z.1, fun q hq => mem_iInter.mp hz ⟨q, hq⟩⟩
  have hgraph : IsClosed point.graph := by
    rw [graph_eq]
    exact isClosed_iInter fun q => isClosed_le continuous_const
      ((hc.comp continuous_fst).inner (continuous_const.sub (continuous_subtype_val.comp continuous_snd)))
  exact ⟨fun t => (point t).val, continuous_subtype_val.comp (continuous_of_isClosed_graph hgraph), hp⟩

/-- Changes in the supporting value can be bounded using only the old and
new supporting points. Their velocities need not exist. -/
theorem supportValue_increment_bounds
    {body : Set E} {p q n m : E}
    (hp : IsInwardSupport body p n) (hq : IsInwardSupport body q m) :
    ⟪m - n, q⟫ ≤ ⟪m, q⟫ - ⟪n, p⟫ ∧
      ⟪m, q⟫ - ⟪n, p⟫ ≤ ⟪m - n, p⟫ := by
  have hpq := hp.2.2 q hq.1
  have hqp := hq.2.2 p hp.1
  rw [inner_sub_right] at hpq hqp
  simp only [inner_sub_left]
  exact ⟨by linarith, by linarith⟩

/-- After the first-order normal increment is removed, the change of
the supporting value is bounded by the product of the normal displacement
and the support-point displacement. -/
theorem supportValue_increment_error_le
    {body : Set E} {p q n m : E}
    (hp : IsInwardSupport body p n) (hq : IsInwardSupport body q m) :
    |(⟪m, q⟫ - ⟪n, p⟫) - ⟪m - n, p⟫| ≤ ‖m - n‖ * ‖q - p‖ := by
  obtain ⟨hl, hu⟩ := supportValue_increment_bounds hp hq
  rw [abs_of_nonpos (sub_nonpos.mpr hu)]
  have hcs := real_inner_le_norm (m - n) (p - q)
  rw [inner_sub_right] at hcs
  rw [norm_sub_rev p q] at hcs
  linarith

/-- The derivative of the supporting value depends only on the derivative
of its normal and the current supporting point. Continuity of the point
selection is enough. -/
theorem supportValue_hasDerivAt_of_continuous_support
    (body : Set E) (point normal : ℝ → E) (velocity : E) (t : ℝ)
    (hsupport : ∀ s, IsInwardSupport body (point s) (normal s))
    (hp : ContinuousAt point t) (hn : HasDerivAt normal velocity t) :
    HasDerivAt (fun s => ⟪normal s, point s⟫) ⟪velocity, point t⟫ t := by
  let f (s : ℝ) := ⟪normal s, point s⟫
  let g (s : ℝ) := ⟪normal s, point t⟫
  let rem (s : ℝ) := (f s - f t) - (g s - g t)
  have hg : HasDerivAt g ⟪velocity, point t⟫ t := by
    have h := (innerSL ℝ (point t)).hasFDerivAt.comp_hasDerivAt t hn
    change HasDerivAt (fun s => ⟪point t, normal s⟫) ⟪point t, velocity⟫ t at h
    simpa only [g, real_inner_comm (point t)] using h
  have hr : Asymptotics.IsLittleO (nhds t) rem (fun s => s - t) := by
    apply Asymptotics.isLittleO_iff.mpr
    intro ε hε
    obtain ⟨C, hC, hbound⟩ := hn.isBigO_sub.exists_pos
    have hnear : ∀ᶠ s in nhds t, ‖point s - point t‖ < ε / C := by
      have hc : ContinuousAt (fun s => ‖point s - point t‖) t :=
        (hp.sub continuousAt_const).norm
      have hmem : ‖point t - point t‖ < ε / C := by simpa using div_pos hε hC
      exact hc.eventually (IsOpen.mem_nhds isOpen_Iio hmem)
    filter_upwards [hnear, hbound.bound] with s hs hb
    have herror : ‖rem s‖ ≤ ‖normal s - normal t‖ * ‖point s - point t‖ := by
      rw [Real.norm_eq_abs]
      change |(⟪normal s, point s⟫ - ⟪normal t, point t⟫) -
        (⟪normal s, point t⟫ - ⟪normal t, point t⟫)| ≤ _
      rw [← inner_sub_left]
      exact supportValue_increment_error_le (hsupport t) (hsupport s)
    calc
      ‖rem s‖ ≤ ‖normal s - normal t‖ * ‖point s - point t‖ := herror
      _ ≤ (C * ‖s - t‖) * (ε / C) :=
        mul_le_mul hb hs.le (norm_nonneg _) (mul_nonneg hC.le (norm_nonneg _))
      _ = ε * ‖s - t‖ := by field_simp [hC.ne']
  apply HasDerivAt.of_isLittleO
  have h := hr.add hg.isLittleO
  apply h.congr_left
  intro s
  dsimp only [rem]
  abel

/-- A closed convex body with a constant centered support value in
every unit direction is a closed ball. -/
theorem eq_closedBall_of_constant_centered_support [FiniteDimensional ℝ E]
    (body : Set E) (hclosed : IsClosed body) (hconvex : Convex ℝ body)
    (center axis : E) (haxis : ‖axis‖ = 1) (value : ℝ)
    (hsupport : ∀ n : E, ‖n‖ = 1 →
      ∃ p, IsInwardSupport body p n ∧ ⟪n, p - center⟫ = value) :
    ∃ r ≥ (0 : ℝ), body = Metric.closedBall center r := by
  have hlow (n : E) (hn : ‖n‖ = 1) (x : E) (hx : x ∈ body) :
      value ≤ ⟪n, x - center⟫ := by
    obtain ⟨p, hp, hv⟩ := hsupport n hn
    have h := hp.2.2 x hx
    have he : x - p = (x - center) - (p - center) := by abel
    rw [he, inner_sub_right, hv] at h
    exact sub_nonneg.mp h
  obtain ⟨p, hp, _⟩ := hsupport axis haxis
  have hv : value ≤ 0 := by
    have ha := hlow axis haxis p hp.1
    have hb := hlow (-axis) (by rw [norm_neg, haxis]) p hp.1
    rw [inner_neg_left] at hb
    linarith
  refine ⟨-value, neg_nonneg.mpr hv, Set.Subset.antisymm ?_ ?_⟩
  · intro x hx
    rw [Metric.mem_closedBall, dist_eq_norm]
    by_contra! hout
    let d := ‖x - center‖
    have hd : 0 < d := (neg_nonneg.mpr hv).trans_lt hout
    let n := d⁻¹ • (x - center)
    have hn : ‖n‖ = 1 := by
      change ‖d⁻¹ • (x - center)‖ = 1
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd)]
      exact inv_mul_cancel₀ hd.ne'
    have he : x - center = d • n := by
      change x - center = d • (d⁻¹ • (x - center))
      rw [smul_smul, mul_inv_cancel₀ hd.ne', one_smul]
    have hb := hlow (-n) (by rwa [norm_neg]) x hx
    rw [he, inner_neg_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
      hn, one_pow, mul_one] at hb
    exact hout.not_ge (by linarith [hb])
  · intro x hx
    by_contra hout
    obtain ⟨F, k, hk, hF⟩ := geometric_hahn_banach_closed_point hconvex hclosed hout
    have hFn : F ≠ 0 := by
      intro he
      have h := hk p hp.1
      rw [he] at h hF
      change 0 < k at h
      change k < 0 at hF
      linarith
    let v := (InnerProductSpace.toDual ℝ E).symm F
    have hinner (y : E) : ⟪v, y⟫ = F y := InnerProductSpace.toDual_symm_apply
    have hvn : 0 < ‖v‖ := by
      apply norm_pos_iff.mpr
      intro he
      apply hFn
      apply (InnerProductSpace.toDual ℝ E).symm.injective
      rw [map_zero]
      exact he
    let n := -(‖v‖⁻¹ • v)
    have hn : ‖n‖ = 1 := by
      dsimp [n]
      rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hvn),
        inv_mul_cancel₀ hvn.ne']
    obtain ⟨q, hq, hval⟩ := hsupport n hn
    have hlt : F q < F x := (hk q hq.1).trans hF
    have hcmp : ⟪n, x - center⟫ < ⟪n, q - center⟫ := by
      change ⟪-(‖v‖⁻¹ • v), x - center⟫ < ⟪-(‖v‖⁻¹ • v), q - center⟫
      rw [inner_neg_left, inner_neg_left, real_inner_smul_left, real_inner_smul_left,
        hinner, hinner, map_sub, map_sub, neg_lt_neg_iff]
      exact mul_lt_mul_of_pos_left (sub_lt_sub_right hlt _) (inv_pos.mpr hvn)
    have hnorm : ‖x - center‖ ≤ -value := by rwa [Metric.mem_closedBall, dist_eq_norm] at hx
    have hcs := real_inner_le_norm (-n) (x - center)
    rw [inner_neg_left, norm_neg, hn, one_mul] at hcs
    rw [hval] at hcmp
    linarith

end SupportWidth

end LeanSolid.RigidBody.Grasping
