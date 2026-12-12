module

public import LeanSolid.Elastostatics.Eshelby.KelvinEstimates
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Uniform control of the moving Kelvin singularity on small sets -/

@[expose] public section
namespace LeanSolid.Elastostatics.Eshelby
open LeanSolid.Math MeasureTheory Filter Metric
open scoped Topology
local notation "E" => EuclideanSpace ℝ (Fin 3)

private noncomputable def nearPole (r : ℝ) : E → ℝ :=
  (ball (0 : E) r).indicator (fun z => 1 / ‖z‖ ^ 2)

private theorem integrable_nearPole (r : ℝ) : Integrable (nearPole r) := by
  apply (integrable_indicator_iff measurableSet_ball).mpr
  simpa only [zero_sub, norm_neg] using
    integrableOn_inverseSquare (ball (0 : E) r) measure_ball_lt_top.ne 0

private theorem nearPole_scale {r : ℝ} (hr : 0 < r) (z : E) :
    nearPole r (r • z) = (r ^ 2)⁻¹ * nearPole 1 z := by
  have he : r • z ∈ ball (0 : E) r ↔ z ∈ ball (0 : E) 1 := by
    rw [mem_ball_zero_iff, mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hr.le]
    have h : r * ‖z‖ < r * 1 ↔ ‖z‖ < 1 := mul_lt_mul_iff_right₀ hr
    simpa only [mul_one] using h
  unfold nearPole
  by_cases hz : z ∈ ball (0 : E) 1
  · rw [Set.indicator_of_mem (he.mpr hz), Set.indicator_of_mem hz, norm_smul,
      Real.norm_of_nonneg hr.le, mul_pow, one_div, one_div, mul_inv]
  rw [Set.indicator_of_notMem (mt he.mp hz), Set.indicator_of_notMem hz, mul_zero]

private theorem integral_nearPole {r : ℝ} (hr : 0 < r) :
    (∫ z, nearPole r z) = r * ∫ z, nearPole 1 z := by
  have h := Measure.integral_comp_smul_of_nonneg (volume : Measure E)
    (nearPole r) r (hR := hr.le)
  simp_rw [nearPole_scale hr] at h
  rw [integral_const_mul, smul_eq_mul] at h
  simp only [finrank_euclideanSpace_fin] at h
  field_simp at h
  exact h.symm

/-- Split the inverse-square integral at an arbitrary radius around the
moving pole. The coefficient of the linear term is independent of the set
and of the location of the pole. -/
theorem inverseSquare_small_set :
    ∃ A : ℝ, 0 < A ∧ ∀ (s : Set E), volume s ≠ ⊤ → ∀ (x : E) (r : ℝ), 0 < r →
      (∫ y in s, 1 / ‖x - y‖ ^ 2) ≤ A * r + volume.real s / r ^ 2 := by
  refine ⟨max 1 (∫ z, nearPole 1 z), lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro s hf x r hr
  let g := fun y => nearPole r (x - y)
  have hg : Integrable g := (integrable_nearPole r).comp_sub_left x
  have hp (y : E) : 0 ≤ g y := by
    unfold g nearPole
    exact Set.indicator_nonneg (fun _ _ => by positivity) _
  have hle : (∫ y in s, g y) ≤ r * (∫ z, nearPole 1 z) := by
    calc
      _ ≤ ∫ y, g y := integral_mono_measure Measure.restrict_le_self
        (ae_of_all _ hp) hg
      _ = _ := by unfold g; rw [integral_sub_left_eq_self, integral_nearPole hr]
  calc
    _ ≤ ∫ y in s, g y + 1 / r ^ 2 := by
      apply integral_mono (integrableOn_inverseSquare s hf x)
        (hg.integrableOn.add (integrableOn_const hf))
      intro y
      change 1 / ‖x - y‖ ^ 2 ≤ g y + 1 / r ^ 2
      by_cases h : x - y ∈ ball (0 : E) r
      · unfold g nearPole
        rw [Set.indicator_of_mem h]
        exact le_add_of_nonneg_right (by positivity)
      exact le_add_of_nonneg_of_le (hp y) (one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_left₀ hr.le (not_lt.mp (mt mem_ball_zero_iff.mpr h)) 2))
    _ ≤ _ := by
      rw [integral_add hg.integrableOn (integrableOn_const hf), setIntegral_const,
        smul_eq_mul, ← mul_div_assoc, mul_one]
      apply add_le_add_left
      rw [mul_comm _ r]
      exact hle.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hr.le)

/-- Vanishing relative volume gives a negligible near-field contribution
even when the observation point moves through the thin source layer. -/
theorem tendsto_inverseSquare_thin {ι : Type*} {L : Filter ι}
    (s : ι → Set E) (x : ι → E) (r : ι → ℝ)
    (hf : ∀ᶠ i in L, volume (s i) ≠ ⊤) (hr : ∀ᶠ i in L, 0 < r i)
    (hv : Tendsto (fun i => volume.real (s i) / r i ^ 3) L (𝓝 0)) :
    Tendsto (fun i => (∫ y in s i, 1 / ‖x i - y‖ ^ 2) / r i) L (𝓝 0) := by
  obtain ⟨A, hA, h⟩ := inverseSquare_small_set
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := ε / (2 * A)
  have hd : 0 < δ := by unfold δ; positivity
  have he : A * δ = ε / 2 := by unfold δ; field_simp
  filter_upwards [hf, hr, hv.eventually (gt_mem_nhds
    (show 0 < ε / 2 * δ ^ 2 by positivity))] with i hi hp hv'
  have hu : volume.real (s i) / r i ^ 3 / δ ^ 2 < ε / 2 :=
    (div_lt_iff₀ (by positivity : 0 < δ ^ 2)).mpr hv'
  rw [Real.dist_eq, sub_zero, abs_of_nonneg
    (div_nonneg (integral_nonneg fun _ => by positivity) hp.le)]
  calc
    _ ≤ (A * (δ * r i) + volume.real (s i) / (δ * r i) ^ 2) / r i :=
      div_le_div_of_nonneg_right (h _ hi _ _ (mul_pos hd hp)) hp.le
    _ = A * δ + volume.real (s i) / r i ^ 3 / δ ^ 2 := by field_simp
    _ < ε := by linarith

/-- The Kelvin displacement of a layer of volume o(r³) is o(r), uniformly
in the observation point. -/
theorem tendsto_kelvinVolume_thin {ι : Type*} {L : Filter ι}
    (s : ι → Set E) (x : ι → E) (r : ι → ℝ)
    (hf : ∀ᶠ i in L, volume (s i) ≠ ⊤) (hr : ∀ᶠ i in L, 0 < r i)
    (hv : Tendsto (fun i => volume.real (s i) / r i ^ 3) L (𝓝 0))
    (lam mu : ℝ) (τ : Tensor 3) (j : Fin 3) :
    Tendsto (fun i => kelvinVolumeDisplacement (s i) lam mu τ (x i) j / r i) L (𝓝 0) := by
  obtain ⟨C, _, hb⟩ := polarizedDipole_bounds lam mu τ j
  have ht := (tendsto_inverseSquare_thin s x r hf hr hv).const_mul C
  rw [mul_zero] at ht
  apply squeeze_zero_norm' _ ht
  filter_upwards [hf, hr] with i hi hp
  rw [norm_div, Real.norm_of_nonneg hp.le, ← mul_div_assoc, kelvinVolumeDisplacement,
    norm_neg, ← integral_const_mul]
  apply div_le_div_of_nonneg_right _ hp.le
  apply norm_integral_le_of_norm_le ((integrableOn_inverseSquare _ hi _).const_mul C)
  filter_upwards [ae_restrict_of_ae ((volume : Measure E).ae_ne (x i))] with y hy
  rw [← mul_div_assoc, mul_one]
  exact (hb _ (sub_ne_zero.mpr (Ne.symm hy))).1

end LeanSolid.Elastostatics.Eshelby
