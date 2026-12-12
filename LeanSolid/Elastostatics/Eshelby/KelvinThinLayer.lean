module

public import LeanSolid.Elastostatics.Eshelby.KelvinSmallSet
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Differentiating the Kelvin integral at a thin source layer -/

@[expose] public section
namespace LeanSolid.Elastostatics.Eshelby
open LeanSolid.Math MeasureTheory Filter Metric
open scoped Topology
local notation "E" => EuclideanSpace ℝ (Fin 3)

private theorem eventually_far {x y : E} (hy : x - y ≠ 0) :
    ∀ᶠ z in 𝓝 x, y ∉ ball x (2 * ‖z - x‖) := by
  have ht : Tendsto (fun z : E => 2 * ‖z - x‖) (𝓝 x) (𝓝 0) := by
    simpa [Pi.mul_def] using ((continuous_const (y := (2 : ℝ))).mul
      (continuous_id.sub (continuous_const (y := x))).norm).tendsto x
  filter_upwards [ht.eventually (gt_mem_nhds (norm_pos_iff.mpr hy))] with z hz
  rw [mem_ball, dist_eq_norm, norm_sub_rev]
  exact not_lt.mpr hz.le

/-- Integrability of the inverse cube implies zero volume density. -/
theorem tendsto_thin_volume {s : Set E} {x : E}
    (hi : IntegrableOn (fun y => 1 / ‖x - y‖ ^ 3) s) :
    Tendsto (fun z => volume.real (ball x (2 * ‖z - x‖) ∩ s) / ‖z - x‖ ^ 3)
      (𝓝 x) (𝓝 0) := by
  let F (z : E) := (ball x (2 * ‖z - x‖)).indicator (fun _ : E => 1 / ‖z - x‖ ^ 3)
  have h : Tendsto (fun z => ∫ y in s, F z y) (𝓝 x) (𝓝 (∫ _ in s, (0 : ℝ))) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun y => 8 * (1 / ‖x - y‖ ^ 3))
    · exact Eventually.of_forall fun z => (measurable_const.indicator measurableSet_ball).aestronglyMeasurable
    · filter_upwards with z
      filter_upwards [ae_restrict_of_ae ((volume : Measure E).ae_ne x)] with y hy
      unfold F
      by_cases h : y ∈ ball x (2 * ‖z - x‖)
      · rw [Set.indicator_of_mem h, Real.norm_of_nonneg (by positivity)]
        rw [mem_ball, dist_eq_norm, norm_sub_rev] at h
        have hp := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hy))
        have hz : 0 < ‖z - x‖ := by linarith
        rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by positivity)]
        linarith [pow_le_pow_left₀ hp.le h.le 3]
      rw [Set.indicator_of_notMem h, norm_zero]
      positivity
    · exact hi.const_mul 8
    · filter_upwards [ae_restrict_of_ae ((volume : Measure E).ae_ne x)] with y hy
      exact tendsto_const_nhds.congr' ((eventually_far (sub_ne_zero.mpr (Ne.symm hy))).mono
        fun _ hz => (Set.indicator_of_notMem hz _).symm)
  rw [integral_zero] at h
  apply h.congr'
  filter_upwards with z
  unfold F
  rw [integral_indicator measurableSet_ball, Measure.restrict_restrict measurableSet_ball,
    setIntegral_const, smul_eq_mul, ← mul_div_assoc, mul_one]

private noncomputable def farDiff (f : E → ℝ) (x z : E) : E → ℝ :=
  (ball x (2 * ‖z - x‖))ᶜ.indicator (fun y => f (z - y) - f (x - y))

private theorem farDiff_limit {f : E → ℝ} {x y : E} (hy : x - y ≠ 0)
    (hd : DifferentiableAt ℝ f (x - y)) :
    Tendsto (fun z => (farDiff f x z y - fderiv ℝ f (x - y) (z - x)) / ‖z - x‖)
      (𝓝 x) (𝓝 0) := by
  have ht := (hasFDerivAt_iff_tendsto.mp hd.hasFDerivAt).comp
    ((continuous_id.sub (continuous_const (y := y))).tendsto x)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply ht.congr'
  filter_upwards [eventually_far hy] with z hz
  simp only [Function.comp_apply, Pi.sub_apply, id_eq, farDiff,
    Set.indicator_of_mem (Set.mem_compl hz), sub_sub_sub_cancel_right,
    norm_div, norm_norm]
  rw [div_eq_inv_mul]

private theorem farDiff_bound {f : E → ℝ} {C D : ℝ} (hc : 0 < C)
    (hb : ∀ x h : E, x ≠ 0 → 2 * ‖h‖ ≤ ‖x‖ → ‖f (x + h) - f x‖ ≤ C / ‖x‖ ^ 3 * ‖h‖)
    {x y z : E} (hy : x - y ≠ 0) (hz : z ≠ x)
    (hD : ‖fderiv ℝ f (x - y)‖ ≤ D / ‖x - y‖ ^ 3) :
    ‖(farDiff f x z y - fderiv ℝ f (x - y) (z - x)) / ‖z - x‖‖ ≤
      (C + D) * (1 / ‖x - y‖ ^ 3) := by
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
  have h₁ : ‖farDiff f x z y‖ ≤ C / ‖x - y‖ ^ 3 * ‖z - x‖ := by
    unfold farDiff
    by_cases hm : y ∈ (ball x (2 * ‖z - x‖))ᶜ
    · rw [Set.indicator_of_mem hm]
      rw [Set.mem_compl_iff, mem_ball, dist_eq_norm, norm_sub_rev, not_lt] at hm
      simpa only [show x - y + (z - x) = z - y by abel] using hb _ _ hy hm
    rw [Set.indicator_of_notMem hm, norm_zero]
    positivity
  have h₂ := (fderiv ℝ f (x - y)).le_of_opNorm_le hD (z - x)
  rw [norm_div, norm_norm, div_le_iff₀ hp]
  exact (norm_sub_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

private theorem deriv_integrable {s : Set E} {x : E}
    (hi : IntegrableOn (fun y => 1 / ‖x - y‖ ^ 3) s)
    (lam mu : ℝ) (τ : Tensor 3) (j : Fin 3) :
    IntegrableOn (fun y => fderiv ℝ (polarizedDipole lam mu τ j) (x - y)) s := by
  obtain ⟨C, _, hb⟩ := polarizedDipole_bounds lam mu τ j
  refine (hi.const_mul C).mono' ?_ ?_
  · exact ((measurable_fderiv ℝ _).comp (measurable_const.sub measurable_id)).aestronglyMeasurable
  filter_upwards [ae_restrict_of_ae ((volume : Measure E).ae_ne x)] with y hy
  rw [← mul_div_assoc, mul_one]
  exact (hb _ (sub_ne_zero.mpr hy.symm)).2

private theorem tendsto_farDiff {s : Set E} {x : E} (hs : Bornology.IsBounded s)
    (hi : IntegrableOn (fun y => 1 / ‖x - y‖ ^ 3) s)
    (lam mu : ℝ) (τ : Tensor 3) (j : Fin 3) :
    let f := polarizedDipole lam mu τ j
    Tendsto (fun z => ((∫ y in s, farDiff f x z y) -
      (∫ y in s, fderiv ℝ f (x - y)) (z - x)) / ‖z - x‖) (𝓝[≠] x) (𝓝 0) := by
  intro f
  have hd := deriv_integrable hi lam mu τ j
  have ha (z : E) : IntegrableOn (farDiff f x z) s :=
    ((integrableOn_kelvinVolume_all _ hs lam mu τ z j).sub
      (integrableOn_kelvinVolume_all _ hs lam mu τ x j)).indicator measurableSet_ball.compl
  have he (z : E) : IntegrableOn (fun y => fderiv ℝ f (x - y) (z - x)) s :=
    (ContinuousLinearMap.apply ℝ ℝ (z - x)).integrable_comp hd
  obtain ⟨C, hc, hb⟩ := polarizedDipole_increment lam mu τ j
  obtain ⟨D, _, hD⟩ := polarizedDipole_bounds lam mu τ j
  let F (z y : E) := (farDiff f x z y - fderiv ℝ f (x - y) (z - x)) / ‖z - x‖
  have ht : Tendsto (fun z => ∫ y in s, F z y) (𝓝[≠] x) (𝓝 (∫ _ in s, (0 : ℝ))) := by
    apply tendsto_integral_filter_of_dominated_convergence
      (fun y => (C + D) * (1 / ‖x - y‖ ^ 3))
    · exact Eventually.of_forall fun z => (((ha z).sub (he z)).div_const _).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with z hz
      filter_upwards [ae_restrict_of_ae ((volume : Measure E).ae_ne x)] with y hy
      have h := sub_ne_zero.mpr hy.symm
      exact farDiff_bound hc hb h hz (hD _ h).2
    · exact hi.const_mul _
    · filter_upwards [ae_restrict_of_ae ((volume : Measure E).ae_ne x)] with y hy
      have h := sub_ne_zero.mpr hy.symm
      apply Tendsto.mono_left _ nhdsWithin_le_nhds
      exact farDiff_limit h (((contDiffOn_polarizedDipole lam mu τ j).contDiffAt
        (isOpen_ne.mem_nhds h)).differentiableAt (by simp))
  rw [integral_zero] at ht
  apply ht.congr'
  filter_upwards with z
  unfold F
  rw [integral_div, integral_sub (ha z) (he z), ContinuousLinearMap.integral_apply hd]

private theorem split_increment {s : Set E} (hs : Bornology.IsBounded s) (x z : E)
    (lam mu : ℝ) (τ : Tensor 3) (j : Fin 3) :
    let u := fun t w => kelvinVolumeDisplacement t lam mu τ w j
    let t := ball x (2 * ‖z - x‖) ∩ s
    u s z - u s x = u t z - u t x - ∫ y in s, farDiff (polarizedDipole lam mu τ j) x z y := by
  intro u t
  have hi (w : E) := integrableOn_kelvinVolume_all s hs lam mu τ w j
  have ht (w : E) := integrableOn_kelvinVolume_all t (hs.subset Set.inter_subset_right)
    lam mu τ w j
  unfold farDiff
  rw [integral_indicator measurableSet_ball.compl,
    setIntegral_compl (f := fun y => polarizedDipole lam mu τ j (z - y) - polarizedDipole lam mu τ j (x - y)) measurableSet_ball ((hi z).sub (hi x))]
  unfold polarizedDipole
  rw [Measure.restrict_restrict measurableSet_ball, integral_sub (hi z) (hi x),
    integral_sub (ht z) (ht x)]
  unfold u kelvinVolumeDisplacement t
  ring

/-- A layer with integrable inverse-cube weight contributes the same
ordinary derivative from all directions, even at a point of its closure. -/
theorem hasFDerivAt_kelvinVolume_thin {s : Set E} {x : E} (hs : Bornology.IsBounded s)
    (hi : IntegrableOn (fun y => 1 / ‖x - y‖ ^ 3) s)
    (lam mu : ℝ) (τ : Tensor 3) (j : Fin 3) :
    HasFDerivAt (fun z => kelvinVolumeDisplacement s lam mu τ z j)
      (-(∫ y in s, fderiv ℝ (polarizedDipole lam mu τ j) (x - y))) x := by
  let t := fun z => ball x (2 * ‖z - x‖) ∩ s
  have hf : ∀ᶠ z in 𝓝[≠] x, volume (t z) ≠ ⊤ :=
    Eventually.of_forall fun _ => ((measure_mono Set.inter_subset_left).trans_lt
      measure_ball_lt_top).ne
  have hr : ∀ᶠ z in 𝓝[≠] x, 0 < ‖z - x‖ := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact norm_pos_iff.mpr (sub_ne_zero.mpr hz)
  have hn (p : E → E) := tendsto_kelvinVolume_thin t p _ hf hr
    ((tendsto_thin_volume hi).mono_left nhdsWithin_le_nhds) lam mu τ j
  have h := ((hn id).sub (hn (fun _ => x))).sub (tendsto_farDiff hs hi lam mu τ j)
  rw [sub_zero, sub_zero] at h
  rw [hasFDerivAt_iff_tendsto, ← nhdsNE_sup_pure x, tendsto_sup]
  constructor
  · have ha := h.norm
    rw [norm_zero] at ha
    apply ha.congr'
    filter_upwards with z
    simp only [id_eq, ← sub_div, norm_div, norm_norm, neg_apply, sub_neg_eq_add,
      split_increment hs x z lam mu τ j]
    rw [div_eq_inv_mul]
    congr 2
    abel
  · rw [Tendsto, map_pure]
    simp

/-- The singular parts cancel when the symmetric difference has finite
inverse-cube integral at the observation point. -/
theorem differentiableAt_kelvinVolume_sub_thin {s t : Set E}
    (hs : Bornology.IsBounded s) (ht : Bornology.IsBounded t)
    (ms : MeasurableSet s) (mt : MeasurableSet t)
    {x : E} (he : IntegrableOn (fun y => 1 / ‖x - y‖ ^ 3) ((s \ t) ∪ (t \ s)))
    (lam mu : ℝ) (τ : Tensor 3) (j : Fin 3) :
    DifferentiableAt ℝ (fun z => kelvinVolumeDisplacement s lam mu τ z j -
      kelvinVolumeDisplacement t lam mu τ z j) x := by
  have h₁ : s \ (s ∩ t) ⊆ (s \ t) ∪ (t \ s) :=
    fun _ h => Or.inl ⟨h.1, fun a => h.2 ⟨h.1, a⟩⟩
  have h₂ : t \ (s ∩ t) ⊆ (s \ t) ∪ (t \ s) :=
    fun _ h => Or.inr ⟨h.1, fun a => h.2 ⟨a, h.1⟩⟩
  have ha := hasFDerivAt_kelvinVolume_thin (hs.subset Set.sdiff_subset)
    (he.mono_set h₁) lam mu τ j
  have hb := hasFDerivAt_kelvinVolume_thin (ht.subset Set.sdiff_subset)
    (he.mono_set h₂) lam mu τ j
  apply (ha.sub hb).differentiableAt.congr_of_eventuallyEq
  filter_upwards with z
  simp only [Pi.sub_apply, kelvinVolumeDisplacement]
  rw [setIntegral_sdiff (ms.inter mt) (integrableOn_kelvinVolume_all _ hs lam mu τ z j)
      Set.inter_subset_left,
    setIntegral_sdiff (ms.inter mt) (integrableOn_kelvinVolume_all _ ht lam mu τ z j)
      Set.inter_subset_right]
  ring

/-- A thin change in the source preserves the jump along any fixed pair
of approach sets on which the reference field has derivatives. -/
theorem kelvinVolume_jump_thin {s t : Set E}
    (hs : Bornology.IsBounded s) (ht : Bornology.IsBounded t)
    (ms : MeasurableSet s) (mt : MeasurableSet t)
    {x : E} (he : IntegrableOn (fun y => 1 / ‖x - y‖ ^ 3) ((s \ t) ∪ (t \ s)))
    (lam mu : ℝ) (τ : Tensor 3) (j : Fin 3)
    {I O : Set E} {A B : E →L[ℝ] ℝ}
    (hi : HasFDerivWithinAt (fun z => kelvinVolumeDisplacement t lam mu τ z j) A I x)
    (ho : HasFDerivWithinAt (fun z => kelvinVolumeDisplacement t lam mu τ z j) B O x) :
    ∃ A' B' : E →L[ℝ] ℝ,
      HasFDerivWithinAt (fun z => kelvinVolumeDisplacement s lam mu τ z j) A' I x ∧
      HasFDerivWithinAt (fun z => kelvinVolumeDisplacement s lam mu τ z j) B' O x ∧
      B' - A' = B - A := by
  have hd := (differentiableAt_kelvinVolume_sub_thin hs ht ms mt he lam mu τ j).hasFDerivAt
  have hI := (hd.hasFDerivWithinAt (s := I)).add hi
  have hO := (hd.hasFDerivWithinAt (s := O)).add ho
  simp only [Pi.add_def, sub_add_cancel] at hI hO
  exact ⟨_, _, hI, hO, add_sub_add_left_eq_sub _ _ _⟩

end LeanSolid.Elastostatics.Eshelby
