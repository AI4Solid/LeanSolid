module

public import LeanSolid.Elastostatics.Eshelby.FourierWeakDerivative
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # The weighted square norm controlling displacement and gradient -/

@[expose] public section

namespace LeanSolid.Elastostatics.Eshelby

open MeasureTheory
open scoped ENNReal ContDiff SchwartzMap FourierTransform LineDeriv

/-- Fourier-space volume with the weight of the first-order Sobolev norm. -/
noncomputable def fourierGraphMeasure : Measure (EuclideanSpace ℝ (Fin 3)) :=
  volume.withDensity (fun x => ENNReal.ofReal (1 + ‖x‖ ^ 2))

instance : IsFiniteMeasureOnCompacts fourierGraphMeasure where
  lt_top_of_isCompact s hs := by
    obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hs.isBounded
    let C := max R 0
    rw [fourierGraphMeasure, withDensity_apply _ hs.measurableSet]
    calc
      _ ≤ ∫⁻ _ in s, ENNReal.ofReal (1 + C ^ 2) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem hs.measurableSet] with x hx
        apply ENNReal.ofReal_le_ofReal
        have hh : ‖x‖ ≤ C := (hR x hx).trans (le_max_left _ _)
        nlinarith only [sq_le_sq₀ (norm_nonneg x) (le_max_right R 0) |>.mpr hh]
      _ < ⊤ := by
        rw [lintegral_const, Measure.restrict_apply_univ]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hs.measure_lt_top

theorem volume_le_fourierGraphMeasure :
    (volume : Measure (EuclideanSpace ℝ (Fin 3))) ≤ fourierGraphMeasure := by
  let μ : Measure (EuclideanSpace ℝ (Fin 3)) := volume
  calc
    μ = μ.withDensity 1 := withDensity_one.symm
    _ ≤ fourierGraphMeasure := by
      apply withDensity_mono
      refine Filter.Eventually.of_forall fun x => ?_
      change 1 ≤ ENNReal.ofReal (1 + ‖x‖ ^ 2)
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (sq_nonneg _))

/-- The weighted norm bounds the square norm of each coordinate multiplier. -/
theorem eLpNorm_coordinate_mul_le_fourierGraphMeasure {g : EuclideanSpace ℝ (Fin 3) → ℂ}
    (hg : Measurable g) (k : Fin 3) :
    eLpNorm (fun x => x k • g x) 2 volume ≤ eLpNorm g 2 fourierGraphMeasure := by
  let E := EuclideanSpace ℝ (Fin 3)
  have hc : Measurable (fun x : E => x k) :=
    ((continuous_apply k).comp (PiLp.continuous_ofLp 2 _)).measurable
  have hgk : Measurable (fun x : E => x k • g x) := hc.smul hg
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
    hgk.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hg.aestronglyMeasurable]
  have htwo : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  simp only [htwo, ENNReal.rpow_two]
  apply ENNReal.rpow_le_rpow _ (by norm_num)
  rw [fourierGraphMeasure, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop)
    ((hg.eNorm).pow_const 2)]
  apply lintegral_mono
  intro x
  change ‖x k • g x‖ₑ ^ (2 : ℕ) ≤ ENNReal.ofReal (1 + ‖x‖ ^ 2) * ‖g x‖ₑ ^ (2 : ℕ)
  rw [eNorm_smul, mul_pow]
  gcongr
  rw [← ofReal_norm (x k), ← ENNReal.ofReal_pow (norm_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  have h := (sq_le_sq₀ (norm_nonneg (x k)) (norm_nonneg x)).mpr (PiLp.norm_apply_le x k)
  linarith

/-- Square integrability with the first-order Fourier weight is equivalent
to square integrability of the field and all its coordinate multiples. -/
theorem memLp_fourierGraphMeasure_iff {g : EuclideanSpace ℝ (Fin 3) → ℂ} (hg : Measurable g) :
    MemLp g 2 fourierGraphMeasure ↔
      MemLp g 2 volume ∧ ∀ k : Fin 3, MemLp (fun x => x k • g x) 2 volume := by
  let E := EuclideanSpace ℝ (Fin 3)
  let a (x : E) := ‖g x‖ ^ 2
  let b (k : Fin 3) (x : E) := (x k) ^ 2 * a x
  have ha : Measurable a := hg.norm.pow_const 2
  have hc (k : Fin 3) : Measurable (fun x : E => x k) :=
    ((continuous_apply k).comp (PiLp.continuous_ofLp 2 _)).measurable
  have hb (k : Fin 3) : Measurable (b k) := ((hc k).pow_const 2).mul ha
  have hgk (k : Fin 3) : Measurable (fun x : E => x k • g x) := (hc k).smul hg
  have hsq (k : Fin 3) : (fun x : E => ‖x k • g x‖ ^ 2) = b k := by
    funext x
    dsimp [a, b]
    rw [norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs]
  have hweighted : MemLp g 2 fourierGraphMeasure ↔ Integrable (fun x => a x + ∑ k, b k x) := by
    rw [memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable, fourierGraphMeasure,
      integrable_withDensity_iff_integrable_smul' (by fun_prop)
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    have heq : (fun x : E => (ENNReal.ofReal (1 + ‖x‖ ^ 2)).toReal • ‖g x‖ ^ 2) =
        (fun x => a x + ∑ k, b k x) := by
      funext x
      rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul, EuclideanSpace.real_norm_sq_eq]
      simp [a, b, add_mul, Finset.sum_mul]
    rw [heq]
  have he (k : Fin 3) : MemLp (fun x : E => x k • g x) 2 volume ↔ Integrable (b k) := by
    rw [memLp_two_iff_integrable_sq_norm (hgk k).aestronglyMeasurable, hsq k]
  rw [hweighted, memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable]
  constructor
  · intro h
    have hb₀ (k : Fin 3) (x : E) : 0 ≤ b k x := mul_nonneg (sq_nonneg _) (sq_nonneg _)
    refine ⟨h.mono' ha.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_), fun k =>
      (he k).mpr (h.mono' (hb k).aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_))⟩
    · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun k _ => hb₀ k x)
    · rw [Real.norm_eq_abs, abs_of_nonneg (hb₀ k x)]
      exact (Finset.single_le_sum (fun l _ => hb₀ l x) (Finset.mem_univ k)).trans
        (le_add_of_nonneg_left (sq_nonneg _))
  · rintro ⟨ha', hb'⟩
    exact ha'.add (integrable_finsetSum _ fun k _ => (he k).mp (hb' k))

/-- The displacement spectrum has the full first-order Fourier weight. -/
theorem memLp_displacementSpectrum_fourierGraphMeasure (lam mu : ℝ) (τ : LeanSolid.Math.Tensor 3)
    (hμ : mu ≠ 0) (hLong : lam + 2 * mu ≠ 0) (j : Fin 3)
    {f : EuclideanSpace ℝ (Fin 3) → ℂ} (h₁ : Integrable f) (h₂ : MemLp f 2 volume) :
    MemLp (displacementSpectrum lam mu τ f j) 2 fourierGraphMeasure := by
  let E := EuclideanSpace ℝ (Fin 3)
  have hm : Measurable (fun x : E => displacementPolarization lam mu τ x.ofLp j) :=
    (measurable_displacementPolarization lam mu τ j hμ hLong).comp (PiLp.continuous_ofLp 2 _).measurable
  have hf : Continuous (FourierTransform.fourier f) := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (innerSL ℝ (E := E)).continuous₂ h₁
  have hg : Measurable (displacementSpectrum lam mu τ f j) :=
    measurable_const.mul ((Complex.continuous_ofReal.measurable.comp hm).mul hf.measurable)
  refine (memLp_fourierGraphMeasure_iff hg).mpr
    ⟨memLp_displacementSpectrum lam mu τ hμ hLong j h₁ h₂, fun k => ?_⟩
  let c : ℂ := 2 * Real.pi * Complex.I
  have hc : c ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero))
    Complex.I_ne_zero
  have he : (fun x : E => x k • displacementSpectrum lam mu τ f j x) =
      c⁻¹ • gradientSpectrum lam mu τ f j k := by
    funext x
    change (x k : ℂ) * displacementSpectrum lam mu τ f j x =
      c⁻¹ * gradientSpectrum lam mu τ f j k x
    rw [gradientSpectrum_eq_fourierDerivative]
    change (x k : ℂ) * displacementSpectrum lam mu τ f j x =
      c⁻¹ * ((c * (x k : ℂ)) * displacementSpectrum lam mu τ f j x)
    rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
  rw [he]
  exact (memLp_gradientSpectrum lam mu τ hμ hLong j k h₁ h₂).const_smul c⁻¹

/-- Approximation by smooth compactly supported spectra with a simultaneous
error bound for the displacement and all its coordinate multipliers. -/
theorem exists_smooth_approx_fourierGraph {g : EuclideanSpace ℝ (Fin 3) → ℂ}
    (hg : Measurable g) (hg₂ : MemLp g 2 fourierGraphMeasure) {ε : ℝ} (hε : 0 < ε) :
    ∃ a : EuclideanSpace ℝ (Fin 3) → ℂ,
      HasCompactSupport a ∧ ContDiff ℝ ∞ a ∧
      eLpNorm (g - a) 2 volume ≤ ENNReal.ofReal ε ∧
      ∀ k : Fin 3, eLpNorm (fun x => x k • (g x - a x)) 2 volume ≤ ENNReal.ofReal ε := by
  obtain ⟨a, hac, had, ha⟩ := hg₂.exist_eLpNorm_sub_le (by norm_num) (by norm_num) hε
  refine ⟨a, hac, had, (eLpNorm_mono_measure _ volume_le_fourierGraphMeasure).trans ha, fun k => ?_⟩
  exact (eLpNorm_coordinate_mul_le_fourierGraphMeasure (hg.sub had.continuous.measurable) k).trans ha

/-- Plancherel transfers a spectral approximation to the inverse transforms
without increasing its square-norm error. -/
theorem norm_inverseFourier_sub_le {g a : EuclideanSpace ℝ (Fin 3) → ℂ}
    (hg : MemLp g 2 volume) (ha : MemLp a 2 volume) {ε : ℝ} (hε : 0 ≤ ε)
    (h : eLpNorm (g - a) 2 volume ≤ ENNReal.ofReal ε) :
    ‖(𝓕⁻ (hg.toLp g) : Lp ℂ 2 volume) - 𝓕⁻ (ha.toLp a)‖ ≤ ε := by
  rw [← FourierTransform.fourierInv_sub]
  change ‖(Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin 3)) ℂ).symm
    (hg.toLp g - ha.toLp a)‖ ≤ ε
  rw [LinearIsometryEquiv.norm_map, ← MemLp.toLp_sub, Lp.norm_toLp]
  simpa only [ENNReal.toReal_ofReal hε] using ENNReal.toReal_mono ENNReal.ofReal_ne_top h

/-- Inverse Fourier transformation of weighted spectral approximations
gives Schwartz approximations to both the displacement and its derivatives. -/
theorem exists_schwartz_approx_inverseGraph
    {g : EuclideanSpace ℝ (Fin 3) → ℂ} (hg : Measurable g) (hw : MemLp g 2 fourierGraphMeasure)
    (h₂ : MemLp g 2 volume) {v : Fin 3 → EuclideanSpace ℝ (Fin 3) → ℂ}
    (hv : ∀ k, MemLp (v k) 2 volume)
    (hrel : ∀ k x, v k x = (2 * Real.pi * Complex.I : ℂ) * (x k • g x))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ a : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ),
      ‖(𝓕⁻ (h₂.toLp g) : Lp ℂ 2 volume) - a.toLp 2 volume‖ ≤ ε ∧
      ∀ k, ‖(𝓕⁻ ((hv k).toLp (v k)) : Lp ℂ 2 volume) -
        (∂_{EuclideanSpace.single k (1 : ℝ)} a).toLp 2 volume‖ ≤
          ‖(2 * Real.pi * Complex.I : ℂ)‖ * ε := by
  let E := EuclideanSpace ℝ (Fin 3)
  let c : ℂ := 2 * Real.pi * Complex.I
  obtain ⟨a, hac, had, ha, hag⟩ := exists_smooth_approx_fourierGraph hg hw hε
  let A : 𝓢(E, ℂ) := hac.toSchwartzMap had
  refine ⟨𝓕⁻ A, ?_, fun k => ?_⟩
  · rw [← SchwartzMap.toLp_fourierInv_eq]
    exact norm_inverseFourier_sub_le h₂ (A.memLp 2 volume) hε.le ha
  · let m : E := EuclideanSpace.single k 1
    let b : 𝓢(E, ℂ) := c • SchwartzMap.smulLeftCLM ℂ (inner ℝ · m) A
    have hb : ∂_{EuclideanSpace.single k (1 : ℝ)} (𝓕⁻ A) = 𝓕⁻ b :=
      SchwartzMap.lineDerivOp_fourierInv_eq A m
    rw [hb, ← SchwartzMap.toLp_fourierInv_eq]
    apply norm_inverseFourier_sub_le (hv k) (b.memLp 2 volume) (mul_nonneg (norm_nonneg _) hε.le)
    have ht : (fun x : E => inner ℝ x m).HasTemperateGrowth := by fun_prop
    have hdiff : v k - (b : E → ℂ) = c • (fun x : E => x k • (g x - a x)) := by
      funext x
      change v k x - b x = c * (x k • (g x - a x))
      rw [hrel]
      have hbx : b x = c * (x k • a x) := by
        simp only [b, smul_apply, SchwartzMap.smulLeftCLM_apply_apply ht]
        have hinner : inner ℝ x m = x k := by
          change inner ℝ x (EuclideanSpace.single k (1 : ℝ)) = x k
          rw [EuclideanSpace.inner_single_right]
          simp
        rw [hinner]
        rfl
      rw [hbx]
      simp [c, Complex.real_smul, mul_sub]
    rw [hdiff, eLpNorm_const_smul, ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm]
    gcongr
    exact hag k

end LeanSolid.Elastostatics.Eshelby
