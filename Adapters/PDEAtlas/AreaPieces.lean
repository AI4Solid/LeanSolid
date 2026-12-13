/-
Copyright (c) 2022 Sébastien Gouëzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Gouëzel
-/
/-
Copyright (c) 2026 PDEAtlas Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PDEAtlas Team
-/
/- LeanSolid adaptations of Mathlib MeasureTheory/Function/Jacobian and
PDEAtlas AreaFormula/{LinearApproximation,Localization,C1}. Allow rectangular derivatives
and replace strict differentiability by approximation on a measurable piece. -/
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import PDE.Analysis.MeasureTheory.AreaFormula.C1

open MeasureTheory MeasureTheory.Measure Metric Filter Set Module Asymptotics
open scoped NNReal ENNReal Topology Pointwise
namespace LeanSolid.PDEAtlas
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {s : Set E} {f : E → F}

/-- If a differentiable function `f` is approximated by a linear map `A` on a set `s`, up to `δ`,
then at almost every `x` in `s` one has `‖f' x - A‖ ≤ δ`. -/
theorem norm_derivative_error (μ : Measure E) [IsAddHaarMeasure μ] {A : E →L[ℝ] F} {δ : ℝ≥0}
    (hf : ApproximatesLinearOn f A s δ) (hs : MeasurableSet s) (f' : E → E →L[ℝ] F)
    (hf' : ∀ x ∈ s, HasFDerivWithinAt f (f' x) s x) : ∀ᵐ x ∂μ.restrict s, ‖f' x - A‖₊ ≤ δ := by
  /- The conclusion will hold at the Lebesgue density points of `s` (which have full measure).
    At such a point `x`, for any `z` and any `ε > 0` one has for small `r`
    that `{x} + r • closedBall z ε` intersects `s`. At a point `y` in the intersection,
    `f y - f x` is close both to `f' x (r z)` (by differentiability) and to `A (r z)`
    (by linear approximation), so these two quantities are close, i.e., `(f' x - A) z` is small. -/
  filter_upwards [Besicovitch.ae_tendsto_measure_inter_div μ s, ae_restrict_mem hs]
  -- start from a Lebesgue density point `x`, belonging to `s`.
  intro x hx xs
  -- consider an arbitrary vector `z`.
  apply ContinuousLinearMap.opNorm_le_bound _ δ.2 fun z => ?_
  -- to show that `‖(f' x - A) z‖ ≤ δ ‖z‖`, it suffices to do it up to some error that vanishes
  -- asymptotically in terms of `ε > 0`.
  suffices H : ∀ ε, 0 < ε → ‖(f' x - A) z‖ ≤ (δ + ε) * (‖z‖ + ε) + ‖f' x - A‖ * ε by
    have :
      Tendsto (fun ε : ℝ => ((δ : ℝ) + ε) * (‖z‖ + ε) + ‖f' x - A‖ * ε) (𝓝[>] 0)
        (𝓝 ((δ + 0) * (‖z‖ + 0) + ‖f' x - A‖ * 0)) :=
      Tendsto.mono_left (Continuous.tendsto (by fun_prop) 0) nhdsWithin_le_nhds
    simp only [add_zero, mul_zero] at this
    apply le_of_tendsto_of_tendsto tendsto_const_nhds this
    filter_upwards [self_mem_nhdsWithin]
    exact H
  -- fix a positive `ε`.
  intro ε εpos
  -- for small enough `r`, the rescaled ball `r • closedBall z ε` intersects `s`, as `x` is a
  -- density point
  have B₁ : ∀ᶠ r in 𝓝[>] (0 : ℝ), (s ∩ ({x} + r • closedBall z ε)).Nonempty :=
    eventually_nonempty_inter_smul_of_density_one μ s x hx _ measurableSet_closedBall
      (measure_closedBall_pos μ z εpos).ne'
  obtain ⟨ρ, ρpos, hρ⟩ :
    ∃ ρ > 0, ball x ρ ∩ s ⊆ {y : E | ‖f y - f x - (f' x) (y - x)‖ ≤ ε * ‖y - x‖} :=
    mem_nhdsWithin_iff.1 ((hf' x xs).isLittleO.def εpos)
  -- for small enough `r`, the rescaled ball `r • closedBall z ε` is included in the set where
  -- `f y - f x` is well approximated by `f' x (y - x)`.
  have B₂ : ∀ᶠ r in 𝓝[>] (0 : ℝ), {x} + r • closedBall z ε ⊆ ball x ρ := by
    apply nhdsWithin_le_nhds
    exact eventually_singleton_add_smul_subset isBounded_closedBall (ball_mem_nhds x ρpos)
  -- fix a small positive `r` satisfying the above properties, as well as a corresponding `y`.
  obtain ⟨r, ⟨y, ⟨ys, hy⟩⟩, rρ, rpos⟩ :
    ∃ r : ℝ,
      (s ∩ ({x} + r • closedBall z ε)).Nonempty ∧ {x} + r • closedBall z ε ⊆ ball x ρ ∧ 0 < r :=
    (B₁.and (B₂.and self_mem_nhdsWithin)).exists
  -- write `y = x + r a` with `a ∈ closedBall z ε`.
  obtain ⟨a, az, ya⟩ : ∃ a, a ∈ closedBall z ε ∧ y = x + r • a := by
    simp only [mem_smul_set, image_add_left, mem_preimage, singleton_add] at hy
    rcases hy with ⟨a, az, ha⟩
    exact ⟨a, az, by simp only [ha, add_neg_cancel_left]⟩
  have norm_a : ‖a‖ ≤ ‖z‖ + ε :=
    calc
      ‖a‖ = ‖z + (a - z)‖ := by simp only [add_sub_cancel]
      _ ≤ ‖z‖ + ‖a - z‖ := norm_add_le _ _
      _ ≤ ‖z‖ + ε := by grw [mem_closedBall_iff_norm.1 az]
  -- use the approximation properties to control `(f' x - A) a`, and then `(f' x - A) z` as `z` is
  -- close to `a`.
  have I : r * ‖(f' x - A) a‖ ≤ r * (δ + ε) * (‖z‖ + ε) :=
    calc
      r * ‖(f' x - A) a‖ = ‖(f' x - A) (r • a)‖ := by
        simp only [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg rpos.le]
      _ = ‖f y - f x - A (y - x) - (f y - f x - (f' x) (y - x))‖ := by
        simp only [ya, add_sub_cancel_left, sub_sub_sub_cancel_left, FunLike.coe_sub,
          Pi.sub_apply, map_smul, smul_sub]
      _ ≤ ‖f y - f x - A (y - x)‖ + ‖f y - f x - (f' x) (y - x)‖ := norm_sub_le _ _
      _ ≤ δ * ‖y - x‖ + ε * ‖y - x‖ := (add_le_add (hf _ ys _ xs) (hρ ⟨rρ hy, ys⟩))
      _ = r * (δ + ε) * ‖a‖ := by
        simp only [ya, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg rpos.le]
        ring
      _ ≤ r * (δ + ε) * (‖z‖ + ε) := by gcongr
  calc
    ‖(f' x - A) z‖ = ‖(f' x - A) a + (f' x - A) (z - a)‖ := by
      congr 1
      simp only [FunLike.coe_sub, map_sub, Pi.sub_apply]
      abel
    _ ≤ ‖(f' x - A) a‖ + ‖(f' x - A) (z - a)‖ := norm_add_le _ _
    _ ≤ (δ + ε) * (‖z‖ + ε) + ‖f' x - A‖ * ‖z - a‖ := by
      apply add_le_add
      · rw [mul_assoc] at I; exact (mul_le_mul_iff_right₀ rpos).1 I
      · apply ContinuousLinearMap.le_opNorm
    _ ≤ (δ + ε) * (‖z‖ + ε) + ‖f' x - A‖ * ε := by
      rw [mem_closedBall_iff_norm'] at az
      gcongr

omit [MeasurableSpace E] [BorelSpace E] in
theorem piece_dist_comparison {A : E →L[ℝ] F} (hA : Function.Injective A)
    {c : ℝ} (hc : 1 < c) :
    ∃ δ : ℝ≥0, 0 < δ ∧ ∀ (f : E → F) (s : Set E), ApproximatesLinearOn f A s δ →
      ∀ y ∈ s, ∀ z ∈ s, dist (f y) (f z) ≤ c * dist (A y) (A z) ∧
        dist (A y) (A z) ≤ c * dist (f y) (f z) := by
  obtain ⟨K, hKpos, hK⟩ := A.toLinearMap.injective_iff_antilipschitz.mp hA
  have hKpos' : 0 < (K : ℝ) := hKpos
  have hcpos : 0 < c := lt_trans zero_lt_one hc
  let δ : ℝ≥0 := ⟨(c - 1) / (c * K), by positivity⟩
  have hδpos : 0 < δ := by
    change 0 < (c - 1) / (c * K)
    positivity
  refine ⟨δ, hδpos, fun f s happ y hy z hz ↦ ?_⟩
  have herr := happ y hy z hz
  have hanti := hK.le_mul_dist y z
  rw [dist_eq_norm, dist_eq_norm] at hanti
  have hδK : (δ : ℝ) * K = (c - 1) / c := by
    change (c - 1) / (c * (K : ℝ)) * K = (c - 1) / c
    field_simp
  have herr' : ‖f y - f z - A (y - z)‖ ≤ (c - 1) / c * ‖A y - A z‖ := by
    calc
      _ ≤ δ * ‖y - z‖ := herr
      _ ≤ δ * (K * ‖A y - A z‖) := mul_le_mul_of_nonneg_left hanti δ.coe_nonneg
      _ = (c - 1) / c * ‖A y - A z‖ := by rw [← mul_assoc, hδK]
  have hupper : ‖f y - f z‖ ≤ ‖f y - f z - (A y - A z)‖ + ‖A y - A z‖ :=
    norm_le_norm_sub_add _ _
  have hlower : ‖A y - A z‖ ≤ ‖f y - f z - (A y - A z)‖ + ‖f y - f z‖ := by
    simpa only [norm_sub_rev] using norm_le_norm_sub_add (A y - A z) (f y - f z)
  rw [map_sub] at herr'
  have hfrac : (c - 1) / c ≤ c - 1 := by
    apply (div_le_iff₀ hcpos).2
    nlinarith
  have hfracmul : ((c - 1) / c) * c = c - 1 := div_mul_cancel₀ _ hcpos.ne'
  constructor
  · simp only [dist_eq_norm]
    have := mul_le_mul_of_nonneg_right hfrac (norm_nonneg (A y - A z))
    nlinarith
  · simp only [dist_eq_norm]
    have herr'' := mul_le_mul_of_nonneg_left herr' hcpos.le
    rw [← mul_assoc, mul_comm c ((c - 1) / c), hfracmul] at herr''
    have := mul_le_mul_of_nonneg_left hlower hcpos.le
    nlinarith

omit [MeasurableSpace E] [BorelSpace E] in
theorem piece_jacobian_comparison {A : E →L[ℝ] F} (hA : Function.Injective A)
    {c : ℝ} (hc : 1 < c) :
    ∃ δ : ℝ≥0, 0 < δ ∧ ∀ B : E →L[ℝ] F, ‖B - A‖₊ ≤ δ →
      A.toLinearMap.normDet ≤ c * B.toLinearMap.normDet ∧
      B.toLinearMap.normDet ≤ c * A.toLinearMap.normDet := by
  have hp : 0 < A.toLinearMap.normDet :=
    (LinearMap.normDet_nonneg _).lt_of_ne fun h =>
      (LinearMap.normDet_eq_zero_iff_ker_ne_bot.mp h.symm) (LinearMap.ker_eq_bot.mpr hA)
  have hlt := lt_mul_of_one_lt_left hp hc
  have hJ : ContinuousAt (fun B : E →L[ℝ] F => B.toLinearMap.normDet) A :=
    ContinuousLinearMap.continuous_normDet.continuousAt
  have h : ∀ᶠ B in 𝓝 A, A.toLinearMap.normDet < c * B.toLinearMap.normDet ∧
      B.toLinearMap.normDet < c * A.toLinearMap.normDet :=
    (continuousAt_const.eventually_lt (continuousAt_const.mul hJ) hlt).and
      (hJ.eventually_lt continuousAt_const hlt)
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp h
  refine ⟨⟨r,hr.le⟩, hr, fun B hB => ?_⟩
  have h' := hs (show B ∈ closedBall A r from mem_closedBall_iff_norm.mpr hB)
  exact ⟨h'.1.le, h'.2.le⟩

variable [MeasurableSpace F] [BorelSpace F]

theorem piece_area_comparison {A : E →L[ℝ] F} (hA : Function.Injective A)
    {c : ℝ≥0} (hc : 1 < c) :
    ∃ δ : ℝ≥0, 0 < δ ∧ ∀ (f : E → F) (s : Set E), MeasurableSet s →
      InjOn f s → (∀ x ∈ s, DifferentiableAt ℝ f x) → ApproximatesLinearOn f A s δ →
      let J := ∫⁻ x in s, ENNReal.ofReal (fderiv ℝ f x).toLinearMap.normDet
      let H := Measure.euclideanHausdorffMeasure (finrank ℝ E) (f '' s)
      H ≤ (c : ℝ≥0∞) ^ (finrank ℝ E + 1) * J ∧
      J ≤ (c : ℝ≥0∞) ^ (finrank ℝ E + 1) * H := by
  obtain ⟨r,hr,hd⟩ := piece_dist_comparison hA (show 1 < (c : ℝ) from hc)
  obtain ⟨t,ht,hj⟩ := piece_jacobian_comparison hA (show 1 < (c : ℝ) from hc)
  refine ⟨min r t, lt_min hr ht, fun f s hs hi hf ha => ?_⟩
  have hd' := hd f s (ha.mono_num (min_le_left _ _))
  have he := norm_derivative_error volume (ha.mono_num (min_le_right _ _)) hs
    (fderiv ℝ f) (fun x hx => (hf x hx).hasFDerivAt.hasFDerivWithinAt)
  have hu := euclideanHausdorffMeasure_image_le_of_dist_le hA.injOn
    (fun x hx y hy => (hd' x hx y hy).1) (finrank ℝ E)
  have hl := euclideanHausdorffMeasure_image_le_of_dist_le hi
    (fun x hx y hy => (hd' x hx y hy).2) (finrank ℝ E)
  have hlin : Measure.euclideanHausdorffMeasure (finrank ℝ E) (A '' s) =
      ENNReal.ofReal A.toLinearMap.normDet * volume s := A.toLinearMap.euclideanHausdorffMeasure_image_eq_normDet_mul_volume s
  rw [hlin] at hu hl
  let J := ∫⁻ x in s, ENNReal.ofReal (fderiv ℝ f x).toLinearMap.normDet
  have h1 : ENNReal.ofReal A.toLinearMap.normDet * volume s ≤ c * J := by
    unfold J
    rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top, ← setLIntegral_const]
    apply lintegral_mono_ae
    filter_upwards [he] with x hx
    simpa only [ENNReal.ofReal_mul c.coe_nonneg, ENNReal.ofReal_coe_nnreal] using
      ENNReal.ofReal_le_ofReal (hj _ hx).1
  have h2 : J ≤ c * (ENNReal.ofReal A.toLinearMap.normDet * volume s) := by
    unfold J
    rw [← mul_assoc, ← setLIntegral_const]
    apply lintegral_mono_ae
    filter_upwards [he] with x hx
    simpa only [ENNReal.ofReal_mul c.coe_nonneg, ENNReal.ofReal_coe_nnreal] using
      ENNReal.ofReal_le_ofReal (hj _ hx).2
  dsimp only
  rw [pow_succ]
  constructor
  · rw [mul_assoc]
    exact hu.trans (by gcongr)
  · rw [mul_comm _ (c : ℝ≥0∞), mul_assoc]
    exact h2.trans (by gcongr)

open scoped Function

/-- The derivative is required only on the measured set, with no continuity
condition on the derivative and no openness condition on the set. -/
theorem area_on_differentiability_set [SecondCountableTopology F]
    (hs : MeasurableSet s) (hinj : InjOn f s)
    (hd : ∀ x ∈ s, DifferentiableAt ℝ f x)
    (hi : ∀ x ∈ s, Function.Injective (fderiv ℝ f x)) :
    Measure.euclideanHausdorffMeasure (finrank ℝ E) (f '' s) =
      ∫⁻ x in s, ENNReal.ofReal (fderiv ℝ f x).toLinearMap.normDet := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp
  let μ : Measure E := volume.withDensity
    (fun x => ENNReal.ofReal (fderiv ℝ f x).toLinearMap.normDet)
  let ν : Measure F := Measure.euclideanHausdorffMeasure (finrank ℝ E)
  have hf : ContinuousOn f s := fun x hx => (hd x hx).continuousAt.continuousWithinAt
  have hcomparison : ∀ c : ℝ≥0, 1 < c →
      ν (f '' s) ≤ (c : ℝ≥0∞) ^ (finrank ℝ E + 1) * μ s ∧
      μ s ≤ (c : ℝ≥0∞) ^ (finrank ℝ E + 1) * ν (f '' s) := by
    intro c hc
    let r (A : E →L[ℝ] F) := if h : Function.Injective A then
      (piece_area_comparison h hc).choose else 1
    have hr (A : E →L[ℝ] F) : r A ≠ 0 := by
      unfold r
      split
      · exact (Exists.choose_spec (piece_area_comparison ‹_› hc)).1.ne'
      · exact one_ne_zero
    obtain ⟨u,A,hu,hm,hcover,ha,hrep⟩ :=
      exists_partition_approximatesLinearOn_of_hasFDerivWithinAt f s (fderiv ℝ f)
        (fun x hx => (hd x hx).hasFDerivAt.hasFDerivWithinAt) r hr
    let t := fun n => s ∩ u n
    have hts : ∀ n, t n ⊆ s := fun _ => inter_subset_left
    have htmeas : ∀ n, MeasurableSet (t n) := fun n => hs.inter (hm n)
    have htdisj : Pairwise (Disjoint on t) :=
      pairwise_disjoint_mono hu fun _ => inter_subset_right
    have htcover : s = ⋃ n, t n := by
      simp only [t, ← inter_iUnion, inter_eq_left.mpr hcover]
    let C := (c : ℝ≥0∞) ^ (finrank ℝ E + 1)
    have htcomp (n : ℕ) : ν (f '' t n) ≤ C * μ (t n) ∧ μ (t n) ≤ C * ν (f '' t n) := by
      obtain ⟨y,hy,he⟩ := hrep hne n
      have hA : Function.Injective (A n) := he.symm ▸ hi y hy
      have h := ha n
      rw [show r (A n) = (piece_area_comparison hA hc).choose by simp [r, hA]] at h
      unfold μ
      rw [withDensity_apply _ (htmeas n)]
      exact (piece_area_comparison hA hc).choose_spec.2 f (t n) (htmeas n)
        (hinj.mono (hts n)) (fun x hx => hd x (hts n hx)) h
    have himage : ν (f '' s) = ∑' n, ν (f '' t n) := by
      rw [htcover, image_iUnion, measure_iUnion]
      · intro i j hij
        exact Disjoint.image (htdisj hij) hinj (hts i) (hts j)
      · exact fun n => (htmeas n).image_of_continuousOn_injOn
          (hf.mono (hts n)) (hinj.mono (hts n))
    have hmeasure : μ s = ∑' n, μ (t n) := by
      rw [htcover, measure_iUnion htdisj htmeas]
    rw [himage, hmeasure]
    constructor
    · rw [← ENNReal.tsum_mul_left]
      exact tsum_le_tsum fun n => (htcomp n).1
    · rw [← ENNReal.tsum_mul_left]
      exact tsum_le_tsum fun n => (htcomp n).2
  have hlimit (a : ℝ≥0∞) : Tendsto (fun c : ℝ≥0 ↦ (c : ℝ≥0∞) ^ (Module.finrank ℝ E + 1) * a)
      (𝓝[>] 1) (𝓝 a) := by
    have hp : Tendsto (fun c : ℝ≥0 ↦ (c : ℝ≥0∞) ^ (Module.finrank ℝ E + 1)) (𝓝[>] 1) (𝓝 1) := by
      have hcoe : Tendsto (fun c : ℝ≥0 ↦ (c : ℝ≥0∞)) (𝓝[>] 1) (𝓝 1) :=
        ENNReal.tendsto_coe.2 (tendsto_id.mono_left nhdsWithin_le_nhds)
      simpa only [one_pow] using ENNReal.Tendsto.pow hcoe (n := Module.finrank ℝ E + 1)
    simpa using ENNReal.Tendsto.mul_const hp (Or.inl one_ne_zero) (b := a)
  have heq : ν (f '' s) = μ s := le_antisymm
    (ge_of_tendsto (hlimit _) (eventually_mem_nhdsWithin.mono fun c hc ↦ (hcomparison c hc).1))
    (ge_of_tendsto (hlimit _) (eventually_mem_nhdsWithin.mono fun c hc ↦ (hcomparison c hc).2))
  exact heq.trans (withDensity_apply _ hs)

/-- Lipschitz immersion area formula. The derivative can be
undefined on a null set removed before applying the piecewise comparison. -/
theorem lipschitz_image_area [FiniteDimensional ℝ F] {K : ℝ≥0}
    (hf : LipschitzWith K f) (hs : MeasurableSet s) (hinj : InjOn f s)
    (hi : ∀ x ∈ s, DifferentiableAt ℝ f x → Function.Injective (fderiv ℝ f x)) :
    Measure.euclideanHausdorffMeasure (finrank ℝ E) (f '' s) =
      ∫⁻ x in s, ENNReal.ofReal (fderiv ℝ f x).toLinearMap.normDet := by
  let D := {x | DifferentiableAt ℝ f x}
  have hd : MeasurableSet D := measurableSet_of_differentiableAt ℝ f
  have hae : ∀ᵐ x ∂(volume : Measure E), x ∈ D := hf.ae_differentiableAt
  have hz : volume Dᶜ = 0 := hae
  have h0 : Measure.euclideanHausdorffMeasure (finrank ℝ E) Dᶜ = 0 := by
    have h := (LinearMap.id : E →ₗ[ℝ] E).euclideanHausdorffMeasure_image_eq_normDet_mul_volume Dᶜ
    simpa [hz] using h
  have h1 : Measure.euclideanHausdorffMeasure (finrank ℝ E) (f '' Dᶜ) = 0 := by
    exact nonpos_iff_eq_zero.mp ((hf.lipschitzOnWith.euclideanHausdorffMeasure_image_le
      (s := Dᶜ) (finrank ℝ E)).trans (by rw [h0, mul_zero]))
  have he : Measure.euclideanHausdorffMeasure (finrank ℝ E) (f '' s) =
      Measure.euclideanHausdorffMeasure (finrank ℝ E) (f '' (s ∩ D)) := by
    refine le_antisymm ?_ (measure_mono (image_mono inter_subset_left))
    have hsub : f '' s ⊆ f '' (s ∩ D) ∪ f '' Dᶜ := by
      rintro _ ⟨x,hx,rfl⟩
      by_cases h : x ∈ D
      · exact Or.inl ⟨x,⟨hx,h⟩,rfl⟩
      · exact Or.inr ⟨x,h,rfl⟩
    exact (measure_mono hsub).trans ((measure_union_le _ _).trans (by rw [h1, add_zero]))
  have heq : s ∩ D =ᵐ[volume] s := by
    filter_upwards [hae] with x hx
    exact and_iff_left hx
  rw [he, area_on_differentiability_set (hs.inter hd) (hinj.mono inter_subset_left)
    (fun _ hx => hx.2) (fun x hx => hi x hx.1 hx.2), Measure.restrict_congr_set heq]

end LeanSolid.PDEAtlas