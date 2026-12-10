module

public import LeanSolid.Elastostatics.Eshelby.FourierEstimates
public import LeanSolid.Elastostatics.Eshelby.FourierResponse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # The square-integrable displacement spectrum -/

@[expose] public section

namespace LeanSolid.Elastostatics.Eshelby

open LeanSolid.Math MeasureTheory
open scoped FourierTransform

/-- Fourier displacement component for a scalar polarization support `f`,
using the convention `exp(-2π i ξ·x)`. The physical ellipsoid uses its
indicator as `f`. -/
noncomputable def displacementSpectrum (lam mu : ℝ) (τ : Tensor 3)
    (f : EuclideanSpace ℝ (Fin 3) → ℂ) (j : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  (-Complex.I / (2 * Real.pi)) *
    ((displacementPolarization lam mu τ x.ofLp j : ℂ) * 𝓕 f x)

theorem measurable_displacementSpectrum (lam mu : ℝ) (τ : Tensor 3)
    (hμ : mu ≠ 0) (hLong : lam + 2 * mu ≠ 0) (j : Fin 3)
    {f : EuclideanSpace ℝ (Fin 3) → ℂ} (hf : Integrable f) :
    Measurable (displacementSpectrum lam mu τ f j) := by
  let E := EuclideanSpace ℝ (Fin 3)
  have hm : Measurable (fun x : E => displacementPolarization lam mu τ x.ofLp j) :=
    (measurable_displacementPolarization lam mu τ j hμ hLong).comp (PiLp.continuous_ofLp 2 _).measurable
  have hcont : Continuous (𝓕 f) := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (innerSL ℝ (E := E)).continuous₂ hf
  exact measurable_const.mul ((Complex.continuous_ofReal.measurable.comp hm).mul hcont.measurable)

/-- The displacement obtained from the inverse acoustic symbol has a
square-integrable frequency spectrum for bounded-domain indicator data,
and more generally for any `L¹ ∩ L²` scalar support. -/
theorem memLp_displacementSpectrum (lam mu : ℝ) (τ : Tensor 3)
    (hμ : mu ≠ 0) (hLong : lam + 2 * mu ≠ 0) (j : Fin 3)
    {f : EuclideanSpace ℝ (Fin 3) → ℂ} (h₁ : Integrable f) (h₂ : MemLp f 2 volume) :
    MemLp (displacementSpectrum lam mu τ f j) 2 volume := by
  let E := EuclideanSpace ℝ (Fin 3)
  let g (x : E) := (displacementPolarization lam mu τ x.ofLp j : ℂ) * 𝓕 f x
  have hm : Measurable (fun x : E => displacementPolarization lam mu τ x.ofLp j) :=
    (measurable_displacementPolarization lam mu τ j hμ hLong).comp (PiLp.continuous_ofLp 2 _).measurable
  have hfcont : Continuous (𝓕 f) := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (innerSL ℝ (E := E)).continuous₂ h₁
  have hg : Measurable g := (Complex.continuous_ofReal.measurable.comp hm).mul hfcont.measurable
  obtain ⟨K, hK, hbound⟩ := norm_displacementPolarization_le_inv_norm lam mu τ j hμ hLong
  have hG : MemLp g 2 volume := memLp_of_norm_le_inv_norm_mul (memLp_fourier_of_integrable h₁ h₂)
    hg.aestronglyMeasurable hK (Real.norm_fourier_le_integral_norm f) (by
      intro x
      change ‖(displacementPolarization lam mu τ x.ofLp j : ℂ) * 𝓕 f x‖ ≤ _
      rw [norm_mul, Complex.norm_real, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hbound x) (norm_nonneg _))
  exact hG.const_smul (-Complex.I / (2 * Real.pi))

/-- Spectrum of the Cartesian derivative `∂ₖ uⱼ`, after cancellation of the
Fourier differentiation factor with the displacement prefactor. -/
noncomputable def gradientSpectrum (lam mu : ℝ) (τ : Tensor 3)
    (f : EuclideanSpace ℝ (Fin 3) → ℂ) (j k : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  (x k : ℂ) * ((displacementPolarization lam mu τ x.ofLp j : ℂ) * 𝓕 f x)

theorem gradientSpectrum_eq_fourierDerivative (lam mu : ℝ) (τ : Tensor 3)
    (f : EuclideanSpace ℝ (Fin 3) → ℂ) (j k : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
    gradientSpectrum lam mu τ f j k x =
      (2 * Real.pi * Complex.I * (x k : ℂ)) * displacementSpectrum lam mu τ f j x := by
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h : (2 * Real.pi * Complex.I : ℂ) * (-Complex.I / (2 * Real.pi)) = 1 := by
    rw [← mul_div_assoc, mul_neg, mul_assoc, Complex.I_mul_I, mul_neg_one, neg_neg,
      div_self (mul_ne_zero (by norm_num) hπ)]
  unfold gradientSpectrum displacementSpectrum
  calc
    _ = ((2 * Real.pi * Complex.I) * (-Complex.I / (2 * Real.pi))) *
         ((x k : ℂ) * ((displacementPolarization lam mu τ x.ofLp j : ℂ) * 𝓕 f x)) := by rw [h, one_mul]
    _ = _ := by ring

theorem memLp_gradientSpectrum (lam mu : ℝ) (τ : Tensor 3)
    (hμ : mu ≠ 0) (hLong : lam + 2 * mu ≠ 0) (j k : Fin 3)
    {f : EuclideanSpace ℝ (Fin 3) → ℂ} (h₁ : Integrable f) (h₂ : MemLp f 2 volume) :
    MemLp (gradientSpectrum lam mu τ f j k) 2 volume := by
  let E := EuclideanSpace ℝ (Fin 3)
  have hm : Measurable (fun x : E => displacementPolarization lam mu τ x.ofLp j) :=
    (measurable_displacementPolarization lam mu τ j hμ hLong).comp (PiLp.continuous_ofLp 2 _).measurable
  have hcoord : Measurable (fun x : E => (x k : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp ((continuous_apply k).comp
      (PiLp.continuous_ofLp 2 _)).measurable
  have hfcont : Continuous (𝓕 f) := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (innerSL ℝ (E := E)).continuous₂ h₁
  have hg : Measurable (gradientSpectrum lam mu τ f j k) :=
    hcoord.mul ((Complex.continuous_ofReal.measurable.comp hm).mul hfcont.measurable)
  obtain ⟨K, hK, hbound⟩ := norm_displacementPolarization_le_inv_norm lam mu τ j hμ hLong
  refine ((memLp_fourier_of_integrable h₁ h₂).const_smul K).mono hg.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  change ‖gradientSpectrum lam mu τ f j k x‖ ≤ ‖K • 𝓕 f x‖
  rw [gradientSpectrum, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    norm_smul, Real.norm_of_nonneg hK, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  calc
    _ ≤ ‖x‖ * (K * ‖x‖⁻¹) := mul_le_mul (PiLp.norm_apply_le x k) (hbound x)
      (norm_nonneg _) (norm_nonneg _)
    _ = K * (‖x‖ * ‖x‖⁻¹) := by ring
    _ ≤ K := by
      conv_rhs => rw [← mul_one K]
      apply mul_le_mul_of_nonneg_left _ hK
      by_cases hx : ‖x‖ = 0
      · simp [hx]
      · rw [mul_inv_cancel₀ hx]

end LeanSolid.Elastostatics.Eshelby
