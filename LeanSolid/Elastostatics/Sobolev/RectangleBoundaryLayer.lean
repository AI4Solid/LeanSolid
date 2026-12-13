module

public import LeanSolid.Elastostatics.Sobolev.RectangleDomainWeak
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Tactic.Positivity

/-! # Bottom boundary layers in the rectangular domain graph -/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped ContDiff InnerProductSpace Topology

namespace LeanSolid.Elastostatics.Rectangle

open LeanSolid.Math LeanSolid.Elastostatics.Sobolev

private abbrev H (a b L : ℝ) := Domain.H1 (coordinateBody_isBounded a b L)

private theorem body_mono {a b d L : ℝ} (hd : d ≤ L) :
    coordinateBody a b d ⊆ coordinateBody a b L :=
  preimage_mono (prod_mono Subset.rfl (fun _ h => ⟨h.1, h.2.trans hd⟩))

private def layerScalar {a b d L : ℝ} (hd : d ≤ L) :
    Domain.Scalar (coordinateBody a b L) →L[ℝ] Domain.Scalar (coordinateBody a b d) :=
  Lp.LpToLpOfMeasureLeSMul (c := 1) (by simp) (by
    rw [one_smul]
    exact Measure.restrict_mono (body_mono hd) le_rfl)

private theorem layerScalar_ae {a b d L : ℝ} (hd : d ≤ L)
    (u : Domain.Scalar (coordinateBody a b L)) :
    ⇑(layerScalar hd u) =ᵐ[volume.restrict (coordinateBody a b d)] ⇑u :=
  Lp.coeFn_LpToLpOfMeasureLeSMul _ _ _

private theorem layerScalar_toLp {a b d L : ℝ} (hd : d ≤ L)
    {f : (Fin 2 → ℝ) → ℝ}
    (hL : MemLp f 2 (volume.restrict (coordinateBody a b L)))
    (hD : MemLp f 2 (volume.restrict (coordinateBody a b d))) :
    layerScalar hd (hL.toLp f) = hD.toLp f := by
  apply Lp.ext
  exact (layerScalar_ae hd (hL.toLp f)).trans
    ((hL.coeFn_toLp.filter_mono (ae_mono (Measure.restrict_mono (body_mono hd) le_rfl))).trans
      hD.coeFn_toLp.symm)

private theorem layerScalar_smooth {a b d L : ℝ} (hd : d ≤ L)
    (w : Domain.smoothFields 2) (i j : Fin 2) :
    let G := Domain.smoothGraph (coordinateBody_isBounded a b L) w
    let J := Domain.smoothGraph (coordinateBody_isBounded a b d) w
    layerScalar hd (G.fst i) = J.fst i ∧ layerScalar hd (G.snd i j) = J.snd i j :=
  ⟨layerScalar_toLp hd (Domain.smoothComponent (coordinateBody_isBounded a b L) w i)
      (Domain.smoothComponent (coordinateBody_isBounded a b d) w i),
    layerScalar_toLp hd (Domain.smoothDerivative (coordinateBody_isBounded a b L) w i j)
      (Domain.smoothDerivative (coordinateBody_isBounded a b d) w i j)⟩

private theorem bottomTrace_smooth_height_eq {a b d L : ℝ} (hd : 0 < d) (hL : 0 < L)
    (w : Domain.smoothFields 2) (i : Fin 2) :
    domainBottomTrace hd (Domain.smoothInH1 (coordinateBody_isBounded a b d) w) i =
      domainBottomTrace hL (Domain.smoothInH1 (coordinateBody_isBounded a b L) w) i :=
  Lp.ext ((domainBottomTrace_smooth_ae (a := a) (b := b) hd w i).trans
    (domainBottomTrace_smooth_ae (a := a) (b := b) hL w i).symm)

/-- The bottom-strip estimate holds on the completed H¹ graph. -/
private theorem layer_bound {a b d L : ℝ} (hd : 0 < d) (hdL : d ≤ L)
    (U : H a b L) (i : Fin 2) :
    ‖layerScalar hdL (U.val.fst i)‖ ^ 2 ≤
      2 * d * ‖domainBottomTrace (hd.trans_le hdL) U i‖ ^ 2 +
        8 * d ^ 2 * ‖layerScalar hdL (U.val.snd i 1)‖ ^ 2 := by
  refine (Domain.denseRange_smoothInH1 (coordinateBody_isBounded a b L)).induction ?_ ?_ U
  · rintro _ ⟨w, rfl⟩
    have hb := smoothGraph_bottom_layer_bound (a := a) (b := b) hd w i
    dsimp only at hb
    change ‖layerScalar hdL ((Domain.smoothInH1 (coordinateBody_isBounded a b L) w).val.fst i)‖ ^ 2 ≤ _
    change ‖layerScalar hdL ((Domain.smoothGraph (coordinateBody_isBounded a b L) w).fst i)‖ ^ 2 ≤
      2 * d * ‖domainBottomTrace (hd.trans_le hdL) (Domain.smoothInH1 (coordinateBody_isBounded a b L) w) i‖ ^ 2 +
        8 * d ^ 2 * ‖layerScalar hdL ((Domain.smoothGraph (coordinateBody_isBounded a b L) w).snd i 1)‖ ^ 2
    rw [(layerScalar_smooth hdL w i 1).1, (layerScalar_smooth hdL w i 1).2,
      ← bottomTrace_smooth_height_eq hd (hd.trans_le hdL) w i]
    exact hb
  · exact isClosed_le (by fun_prop) (by fun_prop)

private theorem body_measurable (a b L : ℝ) : MeasurableSet (coordinateBody a b L) :=
  (measurableSet_Icc.prod measurableSet_Ioc).preimage MeasurableEquiv.finTwoArrow.measurable

private theorem sq_norm_scalar {Ω : Set (Fin 2 → ℝ)} (u : Domain.Scalar Ω) :
    ‖u‖ ^ 2 = ∫ x in Ω, u x ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [Real.inner_apply, pow_two]

private theorem sq_norm_layer {a b d L : ℝ} (hdL : d ≤ L)
    (u : Domain.Scalar (coordinateBody a b L)) :
    ‖layerScalar hdL u‖ ^ 2 =
      ∫ x, (coordinateBody a b d).indicator (fun x => u x ^ 2) x
        ∂(volume.restrict (coordinateBody a b L)) := by
  rw [sq_norm_scalar, integral_indicator (body_measurable a b d),
    Measure.restrict_restrict_of_subset (body_mono hdL)]
  apply integral_congr_ae
  filter_upwards [layerScalar_ae hdL u] with x hx
  rw [hx]

private def layerWidth (L : ℝ) (n : ℕ) : ℝ := L / ((n : ℝ) + 1)

private theorem layerWidth_pos {L : ℝ} (hL : 0 < L) (n : ℕ) :
    0 < layerWidth L n := by unfold layerWidth; positivity

private theorem layerWidth_le {L : ℝ} (hL : 0 < L) (n : ℕ) :
    layerWidth L n ≤ L := by
  apply div_le_self hL.le
  exact le_add_of_nonneg_left (Nat.cast_nonneg n)

private theorem layerWidth_tendsto (L : ℝ) : Tendsto (layerWidth L) atTop (𝓝 0) := by
  change Tendsto (fun n : ℕ => L / ((n : ℝ) + 1)) atTop (𝓝 0)
  simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
    (tendsto_const_div_atTop_nhds_zero_nat L).comp (tendsto_add_atTop_nat 1)

private theorem sq_norm_layer_tendsto {a b L : ℝ} (hL : 0 < L)
    (u : Domain.Scalar (coordinateBody a b L)) :
    Tendsto (fun n => ‖layerScalar (layerWidth_le hL n) u‖ ^ 2) atTop (𝓝 0) := by
  let μ := volume.restrict (coordinateBody a b L)
  let B := fun x : Fin 2 → ℝ => u x ^ 2
  let f (n : ℕ) := (coordinateBody a b (layerWidth L n)).indicator B
  have hB : Integrable B μ := (Lp.memLp u).integrable_sq
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 0) := by
    filter_upwards [ae_restrict_mem (μ := volume) (body_measurable a b L)] with x hx
    have hx1 : 0 < x 1 := hx.2.1
    apply tendsto_const_nhds.congr'
    filter_upwards [(layerWidth_tendsto L).eventually (gt_mem_nhds hx1)] with n hn
    exact (indicator_of_notMem (fun h : x ∈ coordinateBody a b (layerWidth L n) =>
      (not_le_of_gt hn) h.2.2) _).symm
  have hconv := tendsto_integral_of_dominated_convergence B
    (fun n => (hB.indicator (body_measurable a b (layerWidth L n))).aestronglyMeasurable)
    hB (fun n => Eventually.of_forall fun x => by
      by_cases hx : x ∈ coordinateBody a b (layerWidth L n)
      · rw [indicator_of_mem hx, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      · rw [indicator_of_notMem hx, norm_zero]
        exact sq_nonneg _) hlim
  simpa only [integral_zero, sq_norm_layer] using hconv

private theorem smooth_norm_sq_le_layer {a b d L A : ℝ} (hdL : d ≤ L)
    {f : (Fin 2 → ℝ) → ℝ} (hf : MemLp f 2 (volume.restrict (coordinateBody a b L)))
    (u v : Domain.Scalar (coordinateBody a b L))
    (h : ∀ᵐ x ∂volume.restrict (coordinateBody a b L),
      f x ^ 2 ≤ (coordinateBody a b d).indicator
        (fun x => 2 * u x ^ 2 + A * v x ^ 2) x) :
    ‖hf.toLp f‖ ^ 2 ≤ 2 * ‖layerScalar hdL u‖ ^ 2 + A * ‖layerScalar hdL v‖ ^ 2 := by
  let μ := volume.restrict (coordinateBody a b L)
  let S := coordinateBody a b d
  have hu := ((Lp.memLp u).integrable_sq).indicator (body_measurable a b d)
  have hv := ((Lp.memLp v).integrable_sq).indicator (body_measurable a b d)
  have hF : ‖hf.toLp f‖ ^ 2 = ∫ x, f x ^ 2 ∂μ := by
    rw [sq_norm_scalar]
    exact integral_congr_ae (hf.coeFn_toLp.mono (fun x hx => congrArg (fun y : ℝ => y ^ 2) hx))
  have heq (x) : S.indicator (fun x => 2 * u x ^ 2 + A * v x ^ 2) x =
      2 * S.indicator (fun x => u x ^ 2) x + A * S.indicator (fun x => v x ^ 2) x := by
    by_cases hx : x ∈ S <;> simp [hx]
  have h' : ∀ᵐ x ∂μ, f x ^ 2 ≤
      2 * S.indicator (fun x => u x ^ 2) x + A * S.indicator (fun x => v x ^ 2) x := by
    filter_upwards [h] with x hx
    change f x ^ 2 ≤ S.indicator (fun x => 2 * u x ^ 2 + A * v x ^ 2) x at hx
    rwa [heq] at hx
  have hi : (∫ x, f x ^ 2 ∂μ) ≤
      ∫ x, (2 * S.indicator (fun x => u x ^ 2) x + A * S.indicator (fun x => v x ^ 2) x) ∂μ :=
    integral_mono_ae hf.integrable_sq ((hu.const_mul 2).add (hv.const_mul A)) h'
  rw [integral_add (hu.const_mul 2) (hv.const_mul A), integral_const_mul, integral_const_mul] at hi
  rw [hF, sq_norm_layer, sq_norm_layer]
  exact hi

private def boundaryBump : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩

private def cutoffLinear (d : ℝ) : (Fin 2 → ℝ) →L[ℝ] ℝ :=
  d⁻¹ • ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)

private def cutoff (d : ℝ) (x : Fin 2 → ℝ) : ℝ := boundaryBump (cutoffLinear d x)

private theorem cutoff_smooth (d : ℝ) : ContDiff ℝ ∞ (cutoff d) :=
  boundaryBump.contDiff.comp (cutoffLinear d).contDiff

private theorem cutoff_zero {d : ℝ} (hd : 0 < d) {x : Fin 2 → ℝ} (hx : d < x 1) :
    cutoff d x = 0 := by
  by_contra hzero
  have h : cutoffLinear d x ∈ Function.support (boundaryBump : ℝ → ℝ) := hzero
  rw [boundaryBump.support_eq] at h
  change dist (d⁻¹ * x 1) (0 : ℝ) < 1 at h
  rw [Real.dist_eq, sub_zero, abs_of_pos (mul_pos (inv_pos.mpr hd) (hd.trans hx)),
    inv_mul_lt_iff₀ hd, mul_one] at h
  exact (not_lt_of_ge hx.le) h

private theorem cutoff_partial_zero {d : ℝ} (hd : 0 < d) {x : Fin 2 → ℝ}
    (hx : d < x 1) (j : Fin 2) : partialDeriv (cutoff d) j x = 0 := by
  have heq : cutoff d =ᶠ[𝓝 x] (fun _ => 0) := by
    filter_upwards [((continuous_apply (1 : Fin 2)).continuousAt).preimage_mem_nhds
      (Ioi_mem_nhds hx)] with y hy
    exact cutoff_zero hd hy
  unfold partialDeriv
  rw [heq.fderiv_eq]
  simp

private theorem cutoff_one {d : ℝ} (x : Fin 2 → ℝ) (hx : x 1 = 0) : cutoff d x = 1 := by
  have he : cutoffLinear d x = 0 := by simp [cutoffLinear, hx]
  unfold cutoff
  rw [he]
  exact boundaryBump.one_of_mem_closedBall (Metric.mem_closedBall_self boundaryBump.rIn_pos.le)

private theorem cutoff_partial_bound {C d : ℝ} (hC : 0 ≤ C)
    (hB : ∀ x, ‖fderiv ℝ (boundaryBump : ℝ → ℝ) x‖ ≤ C)
    (hd : 0 < d) (x : Fin 2 → ℝ) (j : Fin 2) :
    ‖partialDeriv (cutoff d) j x‖ ≤ C / d := by
  have hf := ((boundaryBump.contDiff (n := 1)).differentiable one_ne_zero
    (cutoffLinear d x)).hasFDerivAt
  have h := (hf.comp x (cutoffLinear d).hasFDerivAt).fderiv
  unfold partialDeriv
  change ‖fderiv ℝ ((boundaryBump : ℝ → ℝ) ∘ cutoffLinear d) x (Pi.single j 1)‖ ≤ _
  rw [h, ContinuousLinearMap.comp_apply]
  have hA : ‖cutoffLinear d (Pi.single j 1)‖ ≤ d⁻¹ := by
    change ‖d⁻¹ * (Pi.single j (1 : ℝ) : Fin 2 → ℝ) 1‖ ≤ _
    by_cases hj : (1 : Fin 2) = j
    · simp [Pi.single, hj, Real.norm_eq_abs, abs_of_pos hd]
    · simp [Pi.single, hj, inv_nonneg.mpr hd.le]
  calc
    _ ≤ ‖fderiv ℝ (boundaryBump : ℝ → ℝ) (cutoffLinear d x)‖ *
        ‖cutoffLinear d (Pi.single j 1)‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ C * d⁻¹ := mul_le_mul (hB _) hA (norm_nonneg _) hC
    _ = C / d := by rw [div_eq_mul_inv]

private def cutoffField (d : ℝ) (w : Domain.smoothFields 2) : Domain.smoothFields 2 :=
  ⟨fun i x => cutoff d x * w.val i x, fun i => (cutoff_smooth d).mul (w.property i)⟩

private theorem cutoff_sq_le_one (d : ℝ) (x : Fin 2 → ℝ) : cutoff d x ^ 2 ≤ 1 := by
  have h₀ : 0 ≤ cutoff d x := boundaryBump.nonneg
  have h₁ : cutoff d x ≤ 1 := boundaryBump.le_one
  simpa only [one_pow] using (sq_le_sq₀ h₀ zero_le_one).mpr h₁

private theorem above_layer_of_mem {a b d L : ℝ} {x : Fin 2 → ℝ}
    (hx : x ∈ coordinateBody a b L) (ho : x ∉ coordinateBody a b d) : d < x 1 := by
  exact lt_of_not_ge fun h => ho ⟨hx.1, hx.2.1, h⟩

private def cutoffCost {a b L d : ℝ} (hL : 0 < L) (hdL : d ≤ L)
    (C : ℝ) (U : H a b L) : ℝ :=
  (∑ i, 2 * ‖layerScalar hdL (U.val.fst i)‖ ^ 2) +
    ∑ i, ∑ j, (2 * ‖layerScalar hdL (U.val.snd i j)‖ ^ 2 +
      4 * C ^ 2 / d * ‖domainBottomTrace hL U i‖ ^ 2 +
      16 * C ^ 2 * ‖layerScalar hdL (U.val.snd i 1)‖ ^ 2)

private theorem cutoffCost_continuous {a b L d : ℝ} (hL : 0 < L) (hdL : d ≤ L) (C : ℝ) :
    Continuous (cutoffCost (a := a) (b := b) hL hdL C) := by
  unfold cutoffCost
  fun_prop

private theorem cutoffCost_tendsto {a b L C : ℝ} (hL : 0 < L) {U : H a b L}
    (hU : domainBottomTrace hL U = 0) :
    Tendsto (fun n => cutoffCost hL (layerWidth_le hL n) C U) atTop (𝓝 0) := by
  have htr (i : Fin 2) : domainBottomTrace hL U i = 0 := by rw [hU]; rfl
  simp only [cutoffCost, htr, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, add_zero]
  have hd (i j : Fin 2) :
      Tendsto (fun n => 2 * ‖layerScalar (layerWidth_le hL n) (U.val.snd i j)‖ ^ 2 +
        16 * C ^ 2 * ‖layerScalar (layerWidth_le hL n) (U.val.snd i 1)‖ ^ 2)
        atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using
      ((tendsto_const_nhds (x := (2 : ℝ))).mul (sq_norm_layer_tendsto hL (U.val.snd i j))).add
        ((tendsto_const_nhds (x := 16 * C ^ 2)).mul (sq_norm_layer_tendsto hL (U.val.snd i 1)))
  have hv (i : Fin 2) :
      Tendsto (fun n => 2 * ‖layerScalar (layerWidth_le hL n) (U.val.fst i)‖ ^ 2)
        atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_const_nhds (x := (2 : ℝ))).mul (sq_norm_layer_tendsto hL (U.val.fst i))
  simpa only [Finset.sum_const_zero, add_zero] using
    (tendsto_finsetSum Finset.univ (fun i _ => hv i)).add
      (tendsto_finsetSum Finset.univ (fun i _ =>
        show Tendsto (fun n => ∑ j, _) atTop (𝓝 0) from by
          simpa only [Finset.sum_const_zero] using
            tendsto_finsetSum Finset.univ (fun j _ => hd i j)))

set_option maxHeartbeats 800000 in
private theorem norm_cutoffField_sq_le {a b d L C : ℝ} (hd : 0 < d) (hdL : d ≤ L)
    (hC : 0 ≤ C) (hB : ∀ x, ‖fderiv ℝ (boundaryBump : ℝ → ℝ) x‖ ≤ C)
    (w : Domain.smoothFields 2) :
    ‖Domain.smoothInH1 (coordinateBody_isBounded a b L) (cutoffField d w)‖ ^ 2 ≤
      cutoffCost (a := a) (b := b) (hd.trans_le hdL) hdL C (Domain.smoothInH1 (coordinateBody_isBounded a b L) w) := by
  let h := coordinateBody_isBounded a b L
  let G := Domain.smoothGraph h w
  let W : H a b L := Domain.smoothInH1 (coordinateBody_isBounded a b L) w
  let V := Domain.smoothGraph h (cutoffField d w)
  have hval (i : Fin 2) :
      ‖V.fst i‖ ^ 2 ≤ 2 * ‖layerScalar hdL (G.fst i)‖ ^ 2 := by
    change ‖(Domain.smoothComponent h (cutoffField d w) i).toLp _‖ ^ 2 ≤ _
    refine le_trans (smooth_norm_sq_le_layer (A := 0) hdL
      (Domain.smoothComponent h (cutoffField d w) i) (G.fst i) (G.fst i) ?_) ?_
    · filter_upwards [ae_restrict_mem (μ := volume) (body_measurable a b L),
        (Domain.smoothComponent h w i).coeFn_toLp] with x hx hr
      change (cutoff d x * w.val i x) ^ 2 ≤ (coordinateBody a b d).indicator _ x
      by_cases hs : x ∈ coordinateBody a b d
      · rw [indicator_of_mem hs]
        change (cutoff d x * w.val i x) ^ 2 ≤ 2 * ((G.fst i) x) ^ 2 + 0 * _
        change (G.fst i) x = w.val i x at hr
        rw [hr, mul_pow]
        exact (mul_le_mul_of_nonneg_right (cutoff_sq_le_one d x) (sq_nonneg _)).trans
          (by nlinarith only [sq_nonneg (w.val i x)])
      · rw [indicator_of_notMem hs, cutoff_zero hd (above_layer_of_mem hx hs)]
        simp
    · simp
  have hgrad (i j : Fin 2) :
      ‖V.snd i j‖ ^ 2 ≤ 2 * ‖layerScalar hdL (G.snd i j)‖ ^ 2 +
        4 * C ^ 2 / d * ‖domainBottomTrace (hd.trans_le hdL) W i‖ ^ 2 +
        16 * C ^ 2 * ‖layerScalar hdL (G.snd i 1)‖ ^ 2 := by
    have hg :
        ‖V.snd i j‖ ^ 2 ≤ 2 * ‖layerScalar hdL (G.snd i j)‖ ^ 2 +
          2 * (C / d) ^ 2 * ‖layerScalar hdL (G.fst i)‖ ^ 2 := by
      apply smooth_norm_sq_le_layer (A := 2 * (C / d) ^ 2) hdL
        (Domain.smoothDerivative h (cutoffField d w) i j)
      have hp := partial_mul ((cutoff_smooth d).differentiable (by simp))
        ((w.property i).differentiable (by simp)) j
      filter_upwards [ae_restrict_mem (μ := volume) (body_measurable a b L),
        (Domain.smoothComponent h w i).coeFn_toLp,
        (Domain.smoothDerivative h w i j).coeFn_toLp] with x hx hv hg
      change (partialDeriv (fun y => cutoff d y * w.val i y) j x) ^ 2 ≤ _
      rw [hp]
      by_cases hs : x ∈ coordinateBody a b d
      · rw [indicator_of_mem hs]
        change (partialDeriv (cutoff d) j x * w.val i x +
          cutoff d x * partialDeriv (w.val i) j x) ^ 2 ≤
          2 * ((G.snd i j) x) ^ 2 + 2 * (C / d) ^ 2 * ((G.fst i) x) ^ 2
        change (G.fst i) x = w.val i x at hv
        change (G.snd i j) x = partialDeriv (w.val i) j x at hg
        rw [hv, hg]
        have hcut : (cutoff d x * partialDeriv (w.val i) j x) ^ 2 ≤
            partialDeriv (w.val i) j x ^ 2 := by
          rw [mul_pow]
          simpa only [one_mul] using
            mul_le_mul_of_nonneg_right (cutoff_sq_le_one d x) (sq_nonneg _)
        have hdc : (partialDeriv (cutoff d) j x * w.val i x) ^ 2 ≤
            (C / d) ^ 2 * w.val i x ^ 2 := by
          rw [mul_pow]
          apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
          have hc := cutoff_partial_bound hC hB hd x j
          rw [Real.norm_eq_abs] at hc
          simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (div_nonneg hC hd.le)).mpr hc
        nlinarith only [hcut, hdc, sq_nonneg
          (partialDeriv (cutoff d) j x * w.val i x -
            cutoff d x * partialDeriv (w.val i) j x)]
      · have ho := above_layer_of_mem hx hs
        rw [indicator_of_notMem hs]
        change (partialDeriv (cutoff d) j x * w.val i x +
          cutoff d x * partialDeriv (w.val i) j x) ^ 2 ≤ 0
        rw [cutoff_zero hd ho, cutoff_partial_zero hd ho j]
        simp
    have hb := layer_bound hd hdL W i
    change ‖layerScalar hdL (G.fst i)‖ ^ 2 ≤
      2 * d * ‖domainBottomTrace (hd.trans_le hdL) W i‖ ^ 2 +
        8 * d ^ 2 * ‖layerScalar hdL (G.snd i 1)‖ ^ 2 at hb
    refine hg.trans ?_
    calc
      _ ≤ 2 * ‖layerScalar hdL (G.snd i j)‖ ^ 2 + 2 * (C / d) ^ 2 *
          (2 * d * ‖domainBottomTrace (hd.trans_le hdL) W i‖ ^ 2 +
            8 * d ^ 2 * ‖layerScalar hdL (G.snd i 1)‖ ^ 2) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hb (by positivity))
      _ = _ := by field_simp [hd.ne']; ring
  change ‖V‖ ^ 2 ≤ cutoffCost _ hdL C W
  rw [WithLp.prod_norm_sq_eq_of_L2]
  simp only [PiLp.norm_sq_eq_of_L2, cutoffCost]
  exact add_le_add (Finset.sum_le_sum fun i _ => hval i)
    (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hgrad i j)

set_option maxHeartbeats 800000 in
/-- The zero-bottom-trace subspace of the domain H¹ graph is exactly the
closed image of the original bottom-fixed rectangular completion. -/
theorem embeddedBottomFixedSpace_eq_ker_domainBottomTrace {a b L : ℝ}
    (hab : a < b) (hL : 0 < L) :
    embeddedBottomFixedSpace L hab = (domainBottomTrace hL).toLinearMap.ker := by
  refine le_antisymm (bottomFixedToH1_range_closed_le_ker hab hL).2 ?_
  intro U hU
  change domainBottomTrace hL U = 0 at hU
  have hclosed : IsClosed (embeddedBottomFixedSpace L hab : Set (H a b L)) :=
    (bottomFixedToH1_range_closed_le_ker hab hL).1
  apply hclosed.closure_subset_iff.mpr (subset_rfl : (embeddedBottomFixedSpace L hab :
    Set (H a b L)) ⊆ embeddedBottomFixedSpace L hab)
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨C, hC⟩ := (boundaryBump.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    ((boundaryBump.contDiff (n := 1)).continuous_fderiv one_ne_zero)
  have hC₀ : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  obtain ⟨n, hn⟩ := ((cutoffCost_tendsto (C := C) hL hU).eventually
    (Iio_mem_nhds (show (0 : ℝ) < (ε / 2) ^ 2 by positivity))).exists
  let d := layerWidth L n
  have hd : 0 < d := layerWidth_pos hL n
  have hdL : d ≤ L := layerWidth_le hL n
  have hnear : Metric.ball U (ε / 2) ∩
      (cutoffCost (a := a) (b := b) hL hdL C) ⁻¹' Iio ((ε / 2) ^ 2) ∈ 𝓝 U :=
    inter_mem (Metric.ball_mem_nhds U (half_pos hε))
      ((cutoffCost_continuous hL hdL C).continuousAt.preimage_mem_nhds (Iio_mem_nhds hn))
  obtain ⟨w, hw⟩ := (Domain.denseRange_smoothInH1 (coordinateBody_isBounded a b L)).mem_nhds hnear
  let v := w - cutoffField d w
  refine ⟨Domain.smoothInH1 (coordinateBody_isBounded a b L) v, ?_, ?_⟩
  · apply smoothGraph_mem_embeddedBottomFixedSpace hab v
    intro i x _
    let p := (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm (x, 0)
    have hp : p 1 = 0 := rfl
    change w.val i p - cutoff d p * w.val i p = 0
    rw [cutoff_one p hp, one_mul, sub_self]
  · have herr : dist (Domain.smoothInH1 (coordinateBody_isBounded a b L) w) (Domain.smoothInH1 (coordinateBody_isBounded a b L) v) < ε / 2 := by
      rw [dist_eq_norm, ← map_sub]
      change ‖Domain.smoothInH1 (coordinateBody_isBounded a b L) (w - (w - cutoffField d w))‖ < _
      rw [sub_sub_cancel]
      apply (sq_lt_sq₀ (norm_nonneg _) (by positivity)).mp
      exact (norm_cutoffField_sq_le hd hdL hC₀ hC w).trans_lt hw.2
    exact (dist_triangle U (Domain.smoothInH1 (coordinateBody_isBounded a b L) w) (Domain.smoothInH1 (coordinateBody_isBounded a b L) v)).trans_lt
      (by have ha := hw.1; rw [Metric.mem_ball, dist_comm] at ha; linarith)

/-- The mixed Lamé problem has a unique weak solution on the full subspace of
domain H¹ displacements with zero bottom trace. -/
theorem existsUnique_bottomTraceZeroRectangle_positive_energy {a b L μ lam : ℝ}
    (hab : a < b) (hL : 0 < L) (hμ : 0 < μ) (hbulk : 0 < lam + μ)
    (t : Vec (Edge a b)) (body : (domainBottomTrace hL).toLinearMap.ker →L[ℝ] ℝ) :
    ∃! U : (domainBottomTrace hL).toLinearMap.ker,
      ∀ V : (domainBottomTrace hL).toLinearMap.ker,
        domainPlanarLamePairing μ lam U.val.val V.val.val =
          body V + domainTopTractionLoad hL t V.val := by
  have transfer (K : Submodule ℝ (Domain.H1 (coordinateBody_isBounded a b L)))
      (hK : embeddedBottomFixedSpace L hab = K) (load : K →L[ℝ] ℝ) :
      ∃! U : K, ∀ V : K, domainPlanarLamePairing μ lam U.val.val V.val.val =
        load V + domainTopTractionLoad hL t V.val := by
    subst K
    exact existsUnique_embeddedRectangle_positive_energy hab hL hμ hbulk t load
  exact transfer _ (embeddedBottomFixedSpace_eq_ker_domainBottomTrace hab hL) body

/-- The original nonnegative first Lamé parameter case. -/
theorem existsUnique_bottomTraceZeroRectangleWeakSolution {a b L μ lam : ℝ}
    (hab : a < b) (hL : 0 < L) (hμ : 0 < μ) (hlam : 0 ≤ lam)
    (t : Vec (Edge a b)) (body : (domainBottomTrace hL).toLinearMap.ker →L[ℝ] ℝ) :
    ∃! U : (domainBottomTrace hL).toLinearMap.ker,
      ∀ V : (domainBottomTrace hL).toLinearMap.ker,
        domainPlanarLamePairing μ lam U.val.val V.val.val =
          body V + domainTopTractionLoad hL t V.val :=
  existsUnique_bottomTraceZeroRectangle_positive_energy hab hL hμ (add_pos_of_nonneg_of_pos hlam hμ) t body

end LeanSolid.Elastostatics.Rectangle
