module

public import LeanSolid.Elastostatics.Eshelby.FourierSpectrum
import Mathlib.Tactic.Ring

/-! # Distributional derivatives of the inverse Fourier displacement -/

@[expose] public section

namespace LeanSolid.Elastostatics.Eshelby

open MeasureTheory
open scoped FourierTransform SchwartzMap LineDeriv

/-- A square-integrable Fourier multiplier pair gives a distributional
derivative pair after inverse Fourier transformation. -/
theorem lineDeriv_fourierInv_of_multiplier
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (m : E) (u v : Lp ℂ 2 (volume : Measure E))
    (h : ∀ᵐ x ∂(volume : Measure E), v x = (2 * Real.pi * Complex.I * (inner ℝ x m : ℂ)) * u x) :
    ∂_{m} (𝓕⁻ (u : 𝓢'(E, ℂ))) = 𝓕⁻ (v : 𝓢'(E, ℂ)) := by
  rw [TemperedDistribution.lineDerivOp_fourierInv_eq]
  apply congrArg (fun d : 𝓢'(E, ℂ) => 𝓕⁻ d)
  have hg : (fun x : E => (inner ℝ x m : ℂ)).HasTemperateGrowth := by fun_prop
  ext φ
  simp [TemperedDistribution.smulLeftCLM_apply_apply, Lp.toTemperedDistribution_apply,
    SchwartzMap.smulLeftCLM_apply hg, smul_eq_mul, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [h] with x hx
  rw [hx]
  ring

/-- Inverting the displacement and gradient spectra produces the
corresponding distributional Cartesian derivative. -/
theorem lineDeriv_inverseDisplacementSpectrum (lam mu : ℝ) (τ : LeanSolid.Math.Tensor 3)
    (f : EuclideanSpace ℝ (Fin 3) → ℂ) (j k : Fin 3)
    (u v : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))))
    (hu : (u : EuclideanSpace ℝ (Fin 3) → ℂ) =ᵐ[volume] displacementSpectrum lam mu τ f j)
    (hv : (v : EuclideanSpace ℝ (Fin 3) → ℂ) =ᵐ[volume] gradientSpectrum lam mu τ f j k) :
    ∂_{EuclideanSpace.single k (1 : ℝ)} (𝓕⁻ (u : 𝓢'(EuclideanSpace ℝ (Fin 3), ℂ))) =
      𝓕⁻ (v : 𝓢'(EuclideanSpace ℝ (Fin 3), ℂ)) := by
  apply lineDeriv_fourierInv_of_multiplier
  filter_upwards [hu, hv] with x hux hvx
  rw [hux, hvx, gradientSpectrum_eq_fourierDerivative]
  simp [EuclideanSpace.inner_single_right]

/-- Square-integrable displacement and derivative fields with the prescribed
spectra, before passing from complex Fourier variables to real displacement. -/
theorem exists_inverseDisplacementSpectrum (lam mu : ℝ) (τ : LeanSolid.Math.Tensor 3)
    (hμ : mu ≠ 0) (hLong : lam + 2 * mu ≠ 0)
    {f : EuclideanSpace ℝ (Fin 3) → ℂ} (h₁ : Integrable f) (h₂ : MemLp f 2 volume) :
    ∃ u : Fin 3 → Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))),
    ∃ v : Fin 3 → Fin 3 → Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))),
      (∀ j, ((𝓕 (u j) : Lp ℂ 2 volume) : EuclideanSpace ℝ (Fin 3) → ℂ) =ᵐ[volume]
        displacementSpectrum lam mu τ f j) ∧
      (∀ j k, ((𝓕 (v j k) : Lp ℂ 2 volume) : EuclideanSpace ℝ (Fin 3) → ℂ) =ᵐ[volume]
        gradientSpectrum lam mu τ f j k) ∧
      ∀ j k, ∂_{EuclideanSpace.single k (1 : ℝ)} (u j : 𝓢'(EuclideanSpace ℝ (Fin 3), ℂ)) =
        (v j k : 𝓢'(EuclideanSpace ℝ (Fin 3), ℂ)) := by
  let U j := (memLp_displacementSpectrum lam mu τ hμ hLong j h₁ h₂).toLp
    (displacementSpectrum lam mu τ f j)
  let V j k := (memLp_gradientSpectrum lam mu τ hμ hLong j k h₁ h₂).toLp
    (gradientSpectrum lam mu τ f j k)
  have hu j : (U j : EuclideanSpace ℝ (Fin 3) → ℂ) =ᵐ[volume]
      displacementSpectrum lam mu τ f j := MemLp.coeFn_toLp _
  have hv j k : (V j k : EuclideanSpace ℝ (Fin 3) → ℂ) =ᵐ[volume]
      gradientSpectrum lam mu τ f j k := MemLp.coeFn_toLp _
  refine ⟨fun j => 𝓕⁻ (U j), fun j k => 𝓕⁻ (V j k), ?_, ?_, ?_⟩
  · intro j
    rw [FourierTransform.fourier_fourierInv_eq]
    exact hu j
  · intro j k
    rw [FourierTransform.fourier_fourierInv_eq]
    exact hv j k
  · intro j k
    rw [← Lp.fourierInv_toTemperedDistribution_eq, ← Lp.fourierInv_toTemperedDistribution_eq]
    exact lineDeriv_inverseDisplacementSpectrum lam mu τ f j k (U j) (V j k) (hu j) (hv j k)

end LeanSolid.Elastostatics.Eshelby
