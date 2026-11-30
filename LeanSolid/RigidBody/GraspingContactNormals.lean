module

public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Admissibility of inscribed-ball contact directions -/

@[expose] public section

noncomputable section

namespace LeanSolid.RigidBody.Grasping

open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- If a closed ball passes through a point and lies in an inward halfspace
through that point, the inward direction is the radial direction. -/
theorem inward_eq_radial_of_closedBall_in_halfspace
    (center p n : E) (r : ℝ) (hr : 0 < r)
    (hp : ‖center - p‖ = r) (hn : ‖n‖ = 1)
    (hside : ∀ x ∈ Metric.closedBall center r, 0 ≤ ⟪n, x - p⟫) :
    center - p = r • n := by
  have he : center - r • n - center = -(r • n) := by abel
  have hx : center - r • n ∈ Metric.closedBall center r := by
    rw [Metric.mem_closedBall, dist_eq_norm, he, norm_neg, norm_smul,
      Real.norm_eq_abs, abs_of_pos hr, hn, mul_one]
  have h := hside _ hx
  have he' : center - r • n - p = (center - p) - r • n := by abel
  rw [he', inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    hn, one_pow, mul_one] at h
  have hupper := real_inner_le_norm n (center - p)
  rw [hn, hp, one_mul] at hupper
  have hinner : ⟪n, center - p⟫ = r := by linarith
  have hinner' : ⟪center - p, n⟫ = r := (real_inner_comm _ _).trans hinner
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  have hsq : ‖(center - p) - r • n‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, hp, norm_smul, Real.norm_eq_abs, abs_of_pos hr, hn,
      mul_one, real_inner_smul_right, hinner']
    ring
  exact (pow_eq_zero_iff (by decide : 2 ≠ 0)).mp hsq

/-- A local supporting halfspace at a ball contact already contains the
whole ball, by taking a sufficiently short segment toward any ball point. -/
theorem closedBall_in_halfspace_of_local
    (center p n : E) (r ε : ℝ) (hε : 0 < ε)
    (hp : p ∈ Metric.closedBall center r)
    (hside : ∀ x ∈ Metric.closedBall center r, dist x p < ε → 0 ≤ ⟪n, x - p⟫) :
    ∀ x ∈ Metric.closedBall center r, 0 ≤ ⟪n, x - p⟫ := by
  intro x hx
  let t := min 1 (ε / (2 * (‖x - p‖ + 1)))
  have hd : 0 < 2 * (‖x - p‖ + 1) := by
    have := norm_nonneg (x - p)
    linarith
  have ht : 0 < t := lt_min (by norm_num) (div_pos hε hd)
  have ht₁ : t ≤ 1 := min_le_left _ _
  have htε : t * (2 * (‖x - p‖ + 1)) ≤ ε :=
    (le_div_iff₀ hd).mp (min_le_right _ _)
  let y := (1 - t) • p + t • x
  have hy : y ∈ Metric.closedBall center r :=
    convex_closedBall center r hp hx (sub_nonneg.mpr ht₁) ht.le (sub_add_cancel 1 t)
  have he : y - p = t • (x - p) := by
    dsimp [y]
    module
  have hdist : dist y p < ε := by
    rw [dist_eq_norm, he, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    nlinarith [mul_nonneg ht.le (norm_nonneg (x - p))]
  have h := hside _ hy hdist
  rw [he, real_inner_smul_right] at h
  exact nonneg_of_mul_nonneg_right h ht

/-- Smooth tangent halfspaces and individual convex face halfspaces may be
checked only in a neighborhood of the contact. -/
theorem inward_eq_radial_of_local_halfspace
    (center p n : E) (r ε : ℝ) (hr : 0 < r) (hε : 0 < ε)
    (hp : ‖center - p‖ = r) (hn : ‖n‖ = 1)
    (hside : ∀ x ∈ Metric.closedBall center r, dist x p < ε → 0 ≤ ⟪n, x - p⟫) :
    center - p = r • n := by
  have hmem : p ∈ Metric.closedBall center r := by
    rw [Metric.mem_closedBall, dist_comm, dist_eq_norm, hp]
  exact inward_eq_radial_of_closedBall_in_halfspace center p n r hr hp hn
    (closedBall_in_halfspace_of_local center p n r ε hε hmem hside)

/-- A differentiable local defining inequality for a face forces the inward
unit normal to be radial at an inscribed-ball contact. The positive factor
allows an arbitrary nonzero scale for the derivative. -/
theorem inward_eq_radial_of_local_face_minimum
    (center p n : E) (r a : ℝ) (hr : 0 < r) (ha : 0 < a)
    (hp : ‖center - p‖ = r) (hn : ‖n‖ = 1)
    (level : E → ℝ) (hmin : IsLocalMinOn level (Metric.closedBall center r) p)
    (hderiv : HasFDerivAt level (a • innerSL ℝ n) p) :
    center - p = r • n := by
  have hmem : p ∈ Metric.closedBall center r := by
    rw [Metric.mem_closedBall, dist_comm, dist_eq_norm, hp]
  apply inward_eq_radial_of_closedBall_in_halfspace center p n r hr hp hn
  intro x hx
  have hdir := sub_mem_posTangentConeAt_of_segment_subset
    ((convex_closedBall center r).segment_subset hmem hx)
  have h := hmin.hasFDerivWithinAt_nonneg hderiv.hasFDerivWithinAt hdir
  change 0 ≤ a * ⟪n, x - p⟫ at h
  exact nonneg_of_mul_nonneg_right h ha

/-- Two distinct unit face normals cannot both support an inscribed ball
through the same point of contact. This is the convex-corner obstruction
when the two face halfspaces locally contain the body. -/
theorem not_two_distinct_face_normals_of_closedBall_in_halfspaces
    (center p n m : E) (r : ℝ) (hr : 0 < r)
    (hp : ‖center - p‖ = r) (hn : ‖n‖ = 1) (hm : ‖m‖ = 1)
    (hne : n ≠ m)
    (hsideN : ∀ x ∈ Metric.closedBall center r, 0 ≤ ⟪n, x - p⟫)
    (hsideM : ∀ x ∈ Metric.closedBall center r, 0 ≤ ⟪m, x - p⟫) : False := by
  apply hne
  have he := (inward_eq_radial_of_closedBall_in_halfspace center p n r hr hp hn hsideN).symm.trans
    (inward_eq_radial_of_closedBall_in_halfspace center p m r hr hp hm hsideM)
  have h := congrArg (fun x : E => r⁻¹ • x) he
  simpa only [smul_smul, inv_mul_cancel₀ hr.ne', one_smul] using h

/-- Convex dihedral contacts with distinct smooth face normals cannot be
contacts of an inscribed ball when both local face inequalities hold on it. -/
theorem not_two_distinct_face_normals_of_local_face_minima
    (center p n m : E) (r a b : ℝ)
    (hr : 0 < r) (ha : 0 < a) (hb : 0 < b)
    (hp : ‖center - p‖ = r) (hn : ‖n‖ = 1) (hm : ‖m‖ = 1)
    (hne : n ≠ m) (first second : E → ℝ)
    (hfirst : IsLocalMinOn first (Metric.closedBall center r) p)
    (hsecond : IsLocalMinOn second (Metric.closedBall center r) p)
    (hdf : HasFDerivAt first (a • innerSL ℝ n) p)
    (hds : HasFDerivAt second (b • innerSL ℝ m) p) : False := by
  apply hne
  have h₁ := inward_eq_radial_of_local_face_minimum center p n r a hr ha hp hn first hfirst hdf
  have h₂ := inward_eq_radial_of_local_face_minimum center p m r b hr hb hp hm second hsecond hds
  have h := congrArg (fun x : E => r⁻¹ • x) (h₁.symm.trans h₂)
  simpa only [smul_smul, inv_mul_cancel₀ hr.ne', one_smul] using h

/-- On the positive side, two differentiable inequalities whose union holds
cannot both have a strictly negative first-order rate. -/
theorem nonneg_max_derivative_of_right_local_union
    {f g : ℝ → ℝ} {a b : ℝ} (hf : HasDerivAt f a 0) (hg : HasDerivAt g b 0)
    (h : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), f 0 ≤ f t ∨ g 0 ≤ g t) :
    0 ≤ max a b := by
  by_contra! hneg
  have ha := (max_lt_iff.mp hneg).1
  have hb := (max_lt_iff.mp hneg).2
  have hslope (k : ℝ → ℝ) (d : ℝ) (hd : HasDerivAt k d 0) (hdneg : d < 0) :
      ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), slope k 0 t < 0 :=
    hd.hasDerivWithinAt.limsup_slope_le' (lt_irrefl (0 : ℝ)) hdneg
  have hfalse : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), False := by
    filter_upwards [h, hslope f a hf ha, hslope g b hg hb, self_mem_nhdsWithin]
      with t ht hfa hgb hpos
    have htpos : 0 < t := hpos
    rw [slope_def_field, sub_zero] at hfa hgb
    exact ht.elim (fun hle => (not_lt_of_ge (div_nonneg (sub_nonneg.mpr hle) htpos.le)) hfa)
      (fun hle => (not_lt_of_ge (div_nonneg (sub_nonneg.mpr hle) htpos.le)) hgb)
  exact hfalse.exists.elim (fun _ hf => hf)

/-- At an inscribed-ball contact in a local union of two inward inequalities,
every strictly inward radial direction has nonnegative derivative on at
least one incident face. -/
theorem nonneg_max_face_rate_of_ball_contact_local_union
    (center p v : E) (r : ℝ) (hr : 0 < r) (hp : ‖center - p‖ = r)
    (hv : 0 < ⟪center - p, v⟫)
    (f g : E → ℝ) (Df Dg : E →L[ℝ] ℝ)
    (hf : HasFDerivAt f Df p) (hg : HasFDerivAt g Dg p)
    (hunion : ∀ᶠ x in nhdsWithin p (Metric.closedBall center r), f p ≤ f x ∨ g p ≤ g x) :
    0 ≤ max (Df v) (Dg v) := by
  let path : ℝ → E := fun t => p + t • v
  have hp0 : path 0 = p := by simp [path]
  have hpath : HasDerivAt path v 0 := by
    simpa [path] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
  have hnear : Filter.Tendsto path (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (nhdsWithin p (Metric.closedBall center r)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · apply Filter.Tendsto.mono_left ?_ nhdsWithin_le_nhds
      have hc := hpath.continuousAt
      change Filter.Tendsto path (nhds (0 : ℝ)) (nhds (path 0)) at hc
      rwa [hp0] at hc
    · have hsmall : ∀ᶠ t in nhds (0 : ℝ), t * ‖v‖ ^ 2 < 2 * ⟪center - p, v⟫ := by
        have hcont : Continuous fun t : ℝ => t * ‖v‖ ^ 2 :=
          continuous_id.mul continuous_const
        have hbound : (0 : ℝ) * ‖v‖ ^ 2 < 2 * ⟪center - p, v⟫ := by linarith
        exact hcont.continuousAt.eventually (IsOpen.mem_nhds isOpen_Iio hbound)
      filter_upwards [hsmall.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
        with t ht htpos
      have ht' : 0 < t := htpos
      rw [Metric.mem_closedBall, dist_eq_norm]
      have he : path t - center = t • v - (center - p) := by dsimp [path]; abel
      have hi : ⟪v, center - p⟫ = ⟪center - p, v⟫ := real_inner_comm _ _
      have hs : ‖path t - center‖ ^ 2 ≤ r ^ 2 := by
        rw [he, norm_sub_sq_real, hp, norm_smul, Real.norm_eq_abs, abs_of_pos ht',
          real_inner_smul_left, hi]
        nlinarith [mul_neg_of_pos_of_neg ht' (sub_neg.mpr ht)]
      nlinarith [norm_nonneg (path t - center)]
  have hfg : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      (f ∘ path) 0 ≤ (f ∘ path) t ∨ (g ∘ path) 0 ≤ (g ∘ path) t := by
    simpa only [Function.comp_apply, hp0] using hnear.eventually hunion
  exact nonneg_max_derivative_of_right_local_union
    (hf.comp_hasDerivAt_of_eq 0 hpath hp0.symm)
    (hg.comp_hasDerivAt_of_eq 0 hpath hp0.symm) hfg

/-- If every strictly inward direction has a nonnegative rate on at least
one of two faces, the radial vector is a positive multiple of a convex
combination of the face normals. The common inward direction excludes the
zero vector from the segment between the two normals. -/
theorem exists_radial_eq_smul_convexCombination_of_face_rates
    [FiniteDimensional ℝ E] (d n m : E) (hd : d ≠ 0)
    (hcommon : ∃ v : E, 0 < ⟪n, v⟫ ∧ 0 < ⟪m, v⟫)
    (hrates : ∀ v : E, 0 < ⟪d, v⟫ → 0 ≤ max ⟪n, v⟫ ⟪m, v⟫) :
    ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b = 1 ∧ 0 < c ∧ a • n + b • m = c • d := by
  let ray := (fun t : ℝ => t • d) '' Set.Ici 0
  let normals := segment ℝ n m
  have hrayClosed : IsClosed ray := (isClosedEmbedding_smul_left hd).isClosedMap _ isClosed_Ici
  have hrayConvex : Convex ℝ ray := by
    let L : ℝ →ₗ[ℝ] E := LinearMap.toSpanSingleton ℝ E d
    exact (convex_Ici (0 : ℝ)).linear_image L
  have hnormalCompact : IsCompact normals := by
    unfold normals
    rw [segment_eq_image]
    exact isCompact_Icc.image ((continuous_const.sub continuous_id).smul continuous_const |>.add
      (continuous_id.smul continuous_const))
  have hmeet : ¬ Disjoint normals ray := by
    intro hdisj
    obtain ⟨F, a, b, hF, hab, hG⟩ := geometric_hahn_banach_compact_closed
      (convex_segment (𝕜 := ℝ) n m) hnormalCompact hrayConvex hrayClosed hdisj
    have hzero : (0 : E) ∈ ray := ⟨0, le_rfl, zero_smul ℝ d⟩
    have hb : b < 0 := by simpa only [map_zero] using hG 0 hzero
    have hfn : F n < 0 := (hF n (left_mem_segment ℝ n m)).trans (hab.trans hb)
    have hfm : F m < 0 := (hF m (right_mem_segment ℝ n m)).trans (hab.trans hb)
    have hfd : 0 ≤ F d := by
      by_contra! hneg
      let t := b / F d
      have ht : 0 ≤ t := by
        dsimp [t]
        rw [div_eq_mul_inv]
        exact mul_nonneg_of_nonpos_of_nonpos hb.le (inv_nonpos.mpr hneg.le)
      have h := hG (t • d) ⟨t, ht, rfl⟩
      rw [map_smul, smul_eq_mul] at h
      have he : t * F d = b := div_mul_cancel₀ b hneg.ne
      exact (lt_irrefl b) (h.trans_le he.le)
    let v := (InnerProductSpace.toDual ℝ E).symm F
    have hV (x : E) : ⟪x, v⟫ = F x :=
      (real_inner_comm _ _).trans InnerProductSpace.toDual_symm_apply
    let perturb : ℝ → E := fun t => v + t • d
    have hcont : Continuous perturb := continuous_const.add (continuous_id.smul continuous_const)
    have negative (x : E) (hx : F x < 0) :
        ∀ᶠ t in nhds (0 : ℝ), ⟪x, perturb t⟫ < 0 := by
      have hc : Continuous (fun t => ⟪x, perturb t⟫) := continuous_const.inner hcont
      have h0 : ⟪x, perturb 0⟫ < 0 := by simpa [perturb, hV x] using hx
      exact hc.continuousAt.eventually (IsOpen.mem_nhds isOpen_Iio h0)
    have hevent : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        ⟪n, perturb t⟫ < 0 ∧ ⟪m, perturb t⟫ < 0 ∧ 0 < t := by
      filter_upwards [(negative n hfn).filter_mono nhdsWithin_le_nhds,
        (negative m hfm).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
        with t hn hm ht
      exact ⟨hn, hm, ht⟩
    obtain ⟨t, hn, hm, ht⟩ := hevent.exists
    have hpos : 0 < ⟪d, perturb t⟫ := by
      change 0 < ⟪d, v + t • d⟫
      rw [inner_add_right, hV, real_inner_smul_right, real_inner_self_eq_norm_sq]
      exact add_pos_of_nonneg_of_pos hfd (mul_pos ht (pow_pos (norm_pos_iff.mpr hd) 2))
    exact (not_lt_of_ge (hrates _ hpos)) (max_lt hn hm)
  obtain ⟨w, hw, hwr⟩ := Set.not_disjoint_iff.mp hmeet
  obtain ⟨c, hc, rfl⟩ := hwr
  obtain ⟨a, b, ha, hb, hab, he⟩ := hw
  obtain ⟨v, hn, hm⟩ := hcommon
  have hcpos : 0 < c := by
    by_contra! hnot
    have hcz : c = 0 := le_antisymm hnot hc
    have h := congrArg (fun x : E => ⟪x, v⟫) he
    change ⟪a • n + b • m, v⟫ = ⟪c • d, v⟫ at h
    rw [hcz, zero_smul, inner_zero_left, inner_add_left, real_inner_smul_left,
      real_inner_smul_left] at h
    by_cases haz : a = 0
    · have hb₁ : b = 1 := by linarith
      simp [haz, hb₁, hm.ne'] at h
    · have hpa := mul_pos (lt_of_le_of_ne ha (Ne.symm haz)) hn
      have hpb := mul_nonneg hb hm.le
      linarith
  exact ⟨a, b, c, ha, hb, hab, hcpos, he⟩

/-- The radial direction of an inscribed ball at a concave edge lies in the
positive cone of the two incident normals, under the local union model. -/
theorem exists_radial_eq_smul_convexCombination_of_ball_local_union
    [FiniteDimensional ℝ E] (center p n m : E) (r : ℝ)
    (hr : 0 < r) (hp : ‖center - p‖ = r)
    (f g : E → ℝ) (Df Dg : E →L[ℝ] ℝ)
    (hf : HasFDerivAt f Df p) (hg : HasFDerivAt g Dg p)
    (hDf : ∀ v, Df v = ⟪n, v⟫) (hDg : ∀ v, Dg v = ⟪m, v⟫)
    (hunion : ∀ᶠ x in nhdsWithin p (Metric.closedBall center r), f p ≤ f x ∨ g p ≤ g x)
    (hcommon : ∃ v : E, 0 < ⟪n, v⟫ ∧ 0 < ⟪m, v⟫) :
    ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b = 1 ∧ 0 < c ∧
      a • n + b • m = c • (center - p) := by
  have hd : center - p ≠ 0 := norm_pos_iff.mp (hp ▸ hr)
  apply exists_radial_eq_smul_convexCombination_of_face_rates _ n m hd hcommon
  intro v hv
  rw [← hDf, ← hDg]
  exact nonneg_max_face_rate_of_ball_contact_local_union center p v r hr hp hv
    f g Df Dg hf hg hunion

/-- Two unit normals that are not opposite have a strict common inward
direction, namely their sum. -/
theorem exists_common_inward_of_unit_normals (n m : E)
    (hn : ‖n‖ = 1) (hm : ‖m‖ = 1) (hopp : n ≠ -m) :
    ∃ v : E, 0 < ⟪n, v⟫ ∧ 0 < ⟪m, v⟫ := by
  have hne : n + m ≠ 0 := fun h => hopp (eq_neg_of_add_eq_zero_left h)
  have hsq := pow_pos (norm_pos_iff.mpr hne) 2
  rw [norm_add_sq_real, hn, hm] at hsq
  refine ⟨n + m, ?_, ?_⟩
  · rw [inner_add_right, real_inner_self_eq_norm_sq, hn]
    linarith
  · have he : ⟪m, n⟫ = ⟪n, m⟫ := real_inner_comm _ _
    rw [inner_add_right, real_inner_self_eq_norm_sq, hm, he]
    linarith

/-- Local inward inequalities and the associated admissible face normals at
a smooth point, convex edge, or concave edge. At a concave edge every
convex combination of the two incident normals is admissible. -/
def HasLocalContactModel (body : Set E) (admissible : E → E → Prop) (p : E) : Prop :=
      (∃ (n : E) (f : E → ℝ) (c : ℝ), admissible p n ∧ ‖n‖ = 1 ∧ 0 < c ∧
        HasFDerivAt f (c • innerSL ℝ n) p ∧ IsLocalMinOn f body p) ∨
      (∃ (n m : E) (f g : E → ℝ) (c d : ℝ),
        ‖n‖ = 1 ∧ ‖m‖ = 1 ∧ n ≠ -m ∧ 0 < c ∧ 0 < d ∧
        HasFDerivAt f (c • innerSL ℝ n) p ∧ HasFDerivAt g (d • innerSL ℝ m) p ∧
        (∀ᶠ x in nhdsWithin p body, f p ≤ f x ∨ g p ≤ g x) ∧
        ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 → admissible p (a • n + b • m))

/-- A local smooth face or a regular concave union provides an admissible
finger on the inward radial ray of an inscribed ball. Either incident
inequality at a convex edge can be used in the first alternative. -/
theorem exists_admissible_radial_ray_of_ball_local_models
    [FiniteDimensional ℝ E] (body : Set E) (admissible : E → E → Prop)
    (center p : E) (r : ℝ) (hr : 0 < r) (hp : ‖center - p‖ = r)
    (hball : Metric.closedBall center r ⊆ body)
    (hlocal : HasLocalContactModel body admissible p) :
    ∃ scale > (0 : ℝ), admissible p (scale • (center - p)) := by
  have hmono := nhdsWithin_mono p hball
  rcases hlocal with ⟨n, f, c, hadm, hn, hc, hf, hmin⟩ |
    ⟨n, m, f, g, c, d, hn, hm, hopp, hc, hd, hf, hg, hunion, hadm⟩
  · have he := inward_eq_radial_of_local_face_minimum center p n r c hr hc hp hn
      f (hmin.filter_mono hmono) hf
    refine ⟨r⁻¹, inv_pos.mpr hr, ?_⟩
    rw [he, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
    exact hadm
  · have hD (v : E) (hv : 0 < ⟪center - p, v⟫) :
        0 ≤ max ⟪n, v⟫ ⟪m, v⟫ := by
      have h := nonneg_max_face_rate_of_ball_contact_local_union center p v r hr hp hv
        f g _ _ hf hg (hunion.filter_mono hmono)
      change 0 ≤ max (c * ⟪n, v⟫) (d * ⟪m, v⟫) at h
      by_contra! hnMax
      exact (not_lt_of_ge h) (max_lt
        (mul_neg_of_pos_of_neg hc (max_lt_iff.mp hnMax).1)
        (mul_neg_of_pos_of_neg hd (max_lt_iff.mp hnMax).2))
    have hne : center - p ≠ 0 := norm_pos_iff.mp (hp ▸ hr)
    obtain ⟨a, b, scale, ha, hb, hab, hs, he⟩ :=
      exists_radial_eq_smul_convexCombination_of_face_rates (center - p) n m hne
        (exists_common_inward_of_unit_normals n m hn hm hopp) hD
    exact ⟨scale, hs, he ▸ hadm a b ha hb hab⟩

end LeanSolid.RigidBody.Grasping
