module

public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Tactic.Ring

/-! # Low-frequency estimates in three dimensions -/

@[expose] public section

namespace LeanSolid.Elastostatics.Eshelby

open MeasureTheory
open scoped FourierTransform SchwartzMap

/-- The inverse of the frequency norm is locally square integrable in three
dimensions. The value at the origin uses Lean's total inverse. -/
theorem memLp_inv_norm_ball (r : ℝ) :
    MemLp (fun x : EuclideanSpace ℝ (Fin 3) => ‖x‖⁻¹) 2
      (volume.restrict (Metric.ball 0 r)) := by
  have hmeas : Measurable (fun x : EuclideanSpace ℝ (Fin 3) => ‖x‖⁻¹) := measurable_norm.inv
  apply (memLp_two_iff_integrable_sq hmeas.aestronglyMeasurable).mpr
  apply integrableOn_ball_of_norm_le_rpow (C := 1) (α := 2) (by simp) (by norm_num)
  · refine Filter.Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (‖x‖⁻¹)),
      Real.rpow_neg (norm_nonneg x), Real.rpow_two, one_mul, inv_pow]
  · exact (hmeas.pow_const 2).aestronglyMeasurable

/-- A multiplier of order minus one sends a bounded square-integrable
spectrum to a square-integrable displacement spectrum. Boundedness of the
input controls the low-frequency part and square integrability controls
the complement of the unit ball. -/
theorem memLp_of_norm_le_inv_norm_mul {F G : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedAddCommGroup G]
    {f : EuclideanSpace ℝ (Fin 3) → F} {g : EuclideanSpace ℝ (Fin 3) → G}
    (hf : MemLp f 2 volume) (hg : AEStronglyMeasurable g volume)
    {K C : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ x, ‖f x‖ ≤ C) (hdecay : ∀ x, ‖g x‖ ≤ K * (‖x‖⁻¹ * ‖f x‖)) :
    MemLp g 2 volume := by
  let B : Set (EuclideanSpace ℝ (Fin 3)) := Metric.ball 0 1
  have hB : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hnear : MemLp g 2 (volume.restrict B) := by
    refine ((memLp_inv_norm_ball 1).const_smul (K * C)).mono'
      (hg.mono_measure Measure.restrict_le_self) (Filter.Eventually.of_forall fun x => ?_)
    change ‖g x‖ ≤ (K * C) * ‖x‖⁻¹
    calc
      _ ≤ K * (‖x‖⁻¹ * ‖f x‖) := hdecay x
      _ ≤ K * (‖x‖⁻¹ * C) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hbound x) (inv_nonneg.mpr (norm_nonneg x))) hK
      _ = _ := by ring
  have hfar : MemLp g 2 (volume.restrict Bᶜ) := by
    refine ((hf.const_smul K).mono_measure Measure.restrict_le_self).mono
      (hg.mono_measure Measure.restrict_le_self) ?_
    filter_upwards [ae_restrict_mem hB.compl] with x hx
    have hx' : 1 ≤ ‖x‖ := by simpa [B, Metric.mem_ball, dist_zero_right] using hx
    change ‖g x‖ ≤ ‖K • f x‖
    rw [norm_smul, Real.norm_of_nonneg hK]
    refine (hdecay x).trans (mul_le_mul_of_nonneg_left ?_ hK)
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (inv_le_one_of_one_le₀ hx') (norm_nonneg (f x))
  rw [← Measure.restrict_add_restrict_compl (μ := volume) hB]
  exact hnear.add_measure hfar

/-- For an integrable square-integrable spectrum input, the classical
Fourier integral represents its Plancherel transform almost everywhere.
The proof tests the two transforms against smooth compactly supported
functions and uses Fubini on the classical transform. -/
theorem fourierIntegral_ae_eq_plancherel
    {f : EuclideanSpace ℝ (Fin 3) → ℂ} (h₁ : Integrable f) (h₂ : MemLp f 2 volume) :
    𝓕 f =ᵐ[volume]
      ((𝓕 (h₂.toLp f) : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) :
        EuclideanSpace ℝ (Fin 3) → ℂ) := by
  let E := EuclideanSpace ℝ (Fin 3)
  let u := h₂.toLp f
  have hu : (u : E → ℂ) =ᵐ[volume] f := h₂.coeFn_toLp
  have hcont : Continuous (𝓕 f) := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (innerSL ℝ (E := E)).continuous₂ h₁
  apply ae_eq_of_integral_contDiff_smul_eq hcont.locallyIntegrable
    ((Lp.memLp (𝓕 u)).locallyIntegrable (by norm_num))
  intro g hg hgc
  let φ : 𝓢(E, ℂ) := (hgc.comp_left rfl : HasCompactSupport (Complex.ofRealCLM ∘ g)).toSchwartzMap
    (by fun_prop)
  have hflip : ((innerSL ℝ (E := E)).toLinearMap₁₂).flip =
      (innerSL ℝ (E := E)).toLinearMap₁₂ := by
    ext x y
    change inner ℝ y x = inner ℝ x y
    exact real_inner_comm x y
  have hswap := VectorFourier.integral_fourierIntegral_smul_eq_flip
    (μ := (volume : Measure E)) (ν := (volume : Measure E)) (g := (φ : E → ℂ))
    (L := (innerSL ℝ (E := E)).toLinearMap₁₂) Real.continuous_fourierChar
    (innerSL ℝ (E := E)).continuous₂ h₁ φ.integrable
  rw [hflip] at hswap
  change (∫ x, 𝓕 f x • φ x) = ∫ x, f x • (𝓕 φ) x at hswap
  have hφ (x : E) : φ x = (g x : ℂ) := rfl
  calc
    (∫ x, g x • 𝓕 f x) = ∫ x, 𝓕 f x • φ x := by
      simp only [hφ, Complex.real_smul, smul_eq_mul, mul_comm]
    _ = ∫ x, f x • (𝓕 φ) x := hswap
    _ = ∫ x, (𝓕 φ) x • u x := by
      apply integral_congr_ae
      filter_upwards [hu] with x hx
      rw [hx, smul_eq_mul, smul_eq_mul, mul_comm]
    _ = (𝓕 (u : 𝓢'(E, ℂ))) φ := by
      rw [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply]
    _ = ∫ x, g x • ((𝓕 u : Lp ℂ 2 volume) : E → ℂ) x := by
      rw [Lp.fourier_toTemperedDistribution_eq, Lp.toTemperedDistribution_apply]
      simp only [hφ, Complex.real_smul, smul_eq_mul]

/-- The classical Fourier integral of an `L¹ ∩ L²` function is square
integrable, by its agreement with the Plancherel transform. -/
theorem memLp_fourier_of_integrable {f : EuclideanSpace ℝ (Fin 3) → ℂ}
    (h₁ : Integrable f) (h₂ : MemLp f 2 volume) : MemLp (𝓕 f) 2 volume := by
  exact (memLp_congr_ae (fourierIntegral_ae_eq_plancherel h₁ h₂)).mpr (Lp.memLp _)

/-- The inverse Fourier integral agrees almost everywhere with the inverse
Plancherel transform for integrable, square-integrable spectra. -/
theorem fourierInvIntegral_ae_eq_plancherel
    {f : EuclideanSpace ℝ (Fin 3) → ℂ} (h₁ : Integrable f) (h₂ : MemLp f 2 volume) :
    𝓕⁻ f =ᵐ[volume]
      ((𝓕⁻ (h₂.toLp f) : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) :
        EuclideanSpace ℝ (Fin 3) → ℂ) := by
  let E := EuclideanSpace ℝ (Fin 3)
  let u := h₂.toLp f
  have hu : (u : E → ℂ) =ᵐ[volume] f := h₂.coeFn_toLp
  have hcont : Continuous (𝓕⁻ f) := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (L := - (innerSL ℝ (E := E)).toLinearMap₁₂)
    (continuous_inner.neg) h₁
  apply ae_eq_of_integral_contDiff_smul_eq hcont.locallyIntegrable
    ((Lp.memLp (𝓕⁻ u)).locallyIntegrable (by norm_num))
  intro g hg hgc
  let φ : 𝓢(E, ℂ) := (hgc.comp_left rfl : HasCompactSupport (Complex.ofRealCLM ∘ g)).toSchwartzMap
    (by fun_prop)
  have hflip : (-(innerSL ℝ (E := E)).toLinearMap₁₂).flip =
      -(innerSL ℝ (E := E)).toLinearMap₁₂ := by
    ext x y
    change -inner ℝ y x = -inner ℝ x y
    rw [real_inner_comm x y]
  have hswap := VectorFourier.integral_fourierIntegral_smul_eq_flip
    (μ := (volume : Measure E)) (ν := (volume : Measure E)) (g := (φ : E → ℂ))
    (L := -(innerSL ℝ (E := E)).toLinearMap₁₂) Real.continuous_fourierChar
    continuous_inner.neg h₁ φ.integrable
  rw [hflip] at hswap
  have hs : (∫ x, 𝓕⁻ f x • φ x) = ∫ x, f x • (𝓕⁻ φ) x := by
    rw [SchwartzMap.fourierInv_coe]
    exact hswap
  have hφ (x : E) : φ x = (g x : ℂ) := rfl
  calc
    (∫ x, g x • 𝓕⁻ f x) = ∫ x, 𝓕⁻ f x • φ x := by
      simp only [hφ, Complex.real_smul, smul_eq_mul, mul_comm]
    _ = ∫ x, f x • (𝓕⁻ φ) x := hs
    _ = ∫ x, (𝓕⁻ φ) x • u x := by
      apply integral_congr_ae
      filter_upwards [hu] with x hx
      rw [hx, smul_eq_mul, smul_eq_mul, mul_comm]
    _ = (𝓕⁻ (u : 𝓢'(E, ℂ))) φ := by
      rw [TemperedDistribution.fourierInv_apply, Lp.toTemperedDistribution_apply]
    _ = ∫ x, g x • ((𝓕⁻ u : Lp ℂ 2 volume) : E → ℂ) x := by
      rw [Lp.fourierInv_toTemperedDistribution_eq, Lp.toTemperedDistribution_apply]
      simp only [hφ, Complex.real_smul, smul_eq_mul]

end LeanSolid.Elastostatics.Eshelby
