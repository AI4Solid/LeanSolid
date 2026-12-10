module

public import LeanSolid.Elastostatics.Eshelby.FourierSpectrum
import Mathlib.Tactic.Ring

/-! # Equilibrium of the elastic stress spectrum -/

@[expose] public section

namespace LeanSolid.Elastostatics.Eshelby

open LeanSolid.Math MeasureTheory
open scoped FourierTransform SchwartzMap LineDeriv

/-- The stress spectrum subtracts the prescribed polarization stress from
the isotropic response to the symmetric displacement-gradient spectrum. -/
noncomputable def stressSpectrum (lam mu : ℝ) (τ : Tensor 3)
    (f : EuclideanSpace ℝ (Fin 3) → ℂ) (j k : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  ((LinearElasticity.stress lam mu
    (symPart (Matrix.vecMulVec (displacementPolarization lam mu τ x.ofLp) x.ofLp)) j k - τ j k : ℝ) : ℂ) *
    𝓕 f x

/-- Component expression of the Fourier stress in terms of the previously
constructed gradient spectra. -/
theorem stressSpectrum_eq_gradientSpectrum (lam mu : ℝ) (τ : Tensor 3)
    (f : EuclideanSpace ℝ (Fin 3) → ℂ) (j k : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
    stressSpectrum lam mu τ f j k x =
      (lam : ℂ) * ((1 : Tensor 3) j k : ℂ) * (∑ l, gradientSpectrum lam mu τ f l l x) +
        (mu : ℂ) * (gradientSpectrum lam mu τ f j k x + gradientSpectrum lam mu τ f k j x) -
          (τ j k : ℂ) * 𝓕 f x := by
  unfold stressSpectrum gradientSpectrum LinearElasticity.stress symPart
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.transpose_apply,
    Matrix.trace_smul, Matrix.trace_add, Matrix.trace_transpose, Matrix.trace_vecMulVec,
    Matrix.vecMulVec_apply, smul_eq_mul]
  simp only [dotProduct]
  push_cast
  have hsum : (∑ l, (x.ofLp l : ℂ) * ((displacementPolarization lam mu τ x.ofLp l : ℂ) * 𝓕 f x)) =
      (∑ l, (displacementPolarization lam mu τ x.ofLp l : ℂ) * (x.ofLp l : ℂ)) * 𝓕 f x := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [hsum]
  ring

/-- The Fourier contraction of the stress with its frequency vanishes. This
is the algebraic equilibrium identity for the weak equation. -/
theorem sum_mul_stressSpectrum_eq_zero (lam mu : ℝ) (τ : Tensor 3)
    (hμ : mu ≠ 0) (hLong : lam + 2 * mu ≠ 0)
    (f : EuclideanSpace ℝ (Fin 3) → ℂ) (j : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
    (∑ k, (x k : ℂ) * stressSpectrum lam mu τ f j k x) = 0 := by
  by_cases hx : x = 0
  · subst x
    simp
  have hx' : x.ofLp ⬝ᵥ x.ofLp ≠ 0 := by
    intro hz
    have hzero := dotProduct_self_eq_zero.mp hz
    apply hx
    simpa only [WithLp.toLp_ofLp, WithLp.toLp_zero] using congrArg (WithLp.toLp 2) hzero
  let S := LinearElasticity.stress lam mu
    (symPart (Matrix.vecMulVec (displacementPolarization lam mu τ x.ofLp) x.ofLp))
  have hS : S.mulVec x.ofLp = τ.mulVec x.ofLp :=
    stress_displacementPolarization_mulVec lam mu τ x.ofLp hμ hLong hx'
  have hr : ∑ k, (S j k - τ j k) * x k = 0 := by
    have h := congrFun hS j
    change (∑ k, S j k * x k) = ∑ k, τ j k * x k at h
    simp_rw [sub_mul, Finset.sum_sub_distrib, h, sub_self]
  calc
    _ = ((∑ k, (S j k - τ j k) * x k : ℝ) : ℂ) * 𝓕 f x := by
      push_cast
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      change (x k : ℂ) * (((S j k - τ j k : ℝ) : ℂ) * 𝓕 f x) = _
      push_cast
      ring
    _ = 0 := by rw [hr, Complex.ofReal_zero, zero_mul]

/-- For integrable, square-integrable inclusion data, each component of the
stress spectrum admits a Plancherel inverse. -/
theorem memLp_stressSpectrum (lam mu : ℝ) (τ : Tensor 3)
    (hμ : mu ≠ 0) (hLong : lam + 2 * mu ≠ 0)
    {f : EuclideanSpace ℝ (Fin 3) → ℂ} (j k : Fin 3)
    (h₁ : Integrable f) (h₂ : MemLp f 2 volume) :
    MemLp (stressSpectrum lam mu τ f j k) 2 volume := by
  have heq := funext (stressSpectrum_eq_gradientSpectrum lam mu τ f j k)
  rw [heq]
  have hv l m := memLp_gradientSpectrum lam mu τ hμ hLong l m h₁ h₂
  have htrace : MemLp (fun x => ∑ l, gradientSpectrum lam mu τ f l l x) 2 volume :=
    memLp_finsetSum Finset.univ fun l _ => hv l l
  have hFourier := memLp_fourier_of_integrable h₁ h₂
  exact (((htrace.const_smul ((lam : ℂ) * ((1 : Tensor 3) j k : ℂ))).add
    (((hv j k).add (hv k j)).const_smul (mu : ℂ))).sub (hFourier.const_smul (τ j k : ℂ)))

/-- A square-integrable vector spectrum orthogonal to the frequency has a
distributionally divergence-free inverse transform. -/
theorem sum_lineDeriv_fourierInv_eq_zero
    (s : Fin 3 → Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))))
    (hs : ∀ᵐ x : EuclideanSpace ℝ (Fin 3) ∂volume, ∑ k, (x k : ℂ) * s k x = 0) :
    (∑ k, ∂_{EuclideanSpace.single k (1 : ℝ)}
      (𝓕⁻ (s k : 𝓢'(EuclideanSpace ℝ (Fin 3), ℂ)))) = 0 := by
  simp_rw [TemperedDistribution.lineDerivOp_fourierInv_eq]
  rw [← FourierTransform.fourierInv_sum]
  have hzero : (∑ k : Fin 3, (2 * Real.pi * Complex.I) •
      TemperedDistribution.smulLeftCLM ℂ
        (fun x => inner ℝ x (EuclideanSpace.single k (1 : ℝ)))
        (s k : 𝓢'(EuclideanSpace ℝ (Fin 3), ℂ))) = 0 := by
    ext φ
    have hg (k : Fin 3) :
        (fun x : EuclideanSpace ℝ (Fin 3) =>
          (inner ℝ x (EuclideanSpace.single k (1 : ℝ)) : ℂ)).HasTemperateGrowth := by fun_prop
    let ψ (k : Fin 3) := SchwartzMap.smulLeftCLM ℂ
      (fun x => (inner ℝ x (EuclideanSpace.single k (1 : ℝ)) : ℂ)) φ
    have hψ (k : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
        ψ k x = (x k : ℂ) * φ x := by
      dsimp only [ψ]
      rw [SchwartzMap.smulLeftCLM_apply (hg k)]
      simp [EuclideanSpace.inner_single_right]
    have hi (k : Fin 3) : Integrable (fun x => ψ k x * s k x) :=
      (SchwartzMap.memLp (ψ k) 2 volume).integrable_mul (Lp.memLp (s k))
    simp only [sum_apply, smul_apply, smul_eq_mul,
      TemperedDistribution.smulLeftCLM_apply_apply, Lp.toTemperedDistribution_apply,
      zero_apply]
    change (∑ k, (2 * Real.pi * Complex.I) * ∫ x, ψ k x * s k x) = 0
    rw [← Finset.mul_sum, ← integral_finsetSum _ (fun k _ => hi k)]
    have hInt : (∫ x, ∑ k, ψ k x * s k x) = 0 := by
      rw [← integral_zero]
      apply integral_congr_ae
      filter_upwards [hs] with x hx
      simp_rw [hψ, mul_right_comm _ (φ x), ← Finset.sum_mul, hx, zero_mul]
    rw [hInt, mul_zero]
  rw [hzero, FourierTransform.fourierInv_zero]

/-- The physical-space inverse stress has zero divergence in each row. -/
theorem sum_lineDeriv_inverseStressSpectrum_eq_zero
    (lam mu : ℝ) (τ : Tensor 3) (hμ : mu ≠ 0) (hLong : lam + 2 * mu ≠ 0)
    {f : EuclideanSpace ℝ (Fin 3) → ℂ} (j : Fin 3)
    (h₁ : Integrable f) (h₂ : MemLp f 2 volume) :
    (∑ k, ∂_{EuclideanSpace.single k (1 : ℝ)} (𝓕⁻
      ((memLp_stressSpectrum lam mu τ hμ hLong j k h₁ h₂).toLp
        (stressSpectrum lam mu τ f j k) : 𝓢'(EuclideanSpace ℝ (Fin 3), ℂ)))) = 0 := by
  apply sum_lineDeriv_fourierInv_eq_zero
  have h k := (memLp_stressSpectrum lam mu τ hμ hLong j k h₁ h₂).coeFn_toLp
  filter_upwards [ae_all_iff.mpr h] with x hx
  simpa only [hx] using sum_mul_stressSpectrum_eq_zero lam mu τ hμ hLong f j x

/-- Integral form of the row-wise divergence identity on a scalar Schwartz test. -/
theorem sum_integral_lineDeriv_mul_fourierInv_eq_zero
    (s : Fin 3 → Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))))
    (hs : ∀ᵐ x : EuclideanSpace ℝ (Fin 3) ∂volume, ∑ k, (x k : ℂ) * s k x = 0)
    (φ : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ)) :
    (∑ k, ∫ x, (∂_{EuclideanSpace.single k (1 : ℝ)} φ) x * (𝓕⁻ (s k)) x) = 0 := by
  have h := congrArg (fun T : 𝓢'(EuclideanSpace ℝ (Fin 3), ℂ) => T φ)
    (sum_lineDeriv_fourierInv_eq_zero s hs)
  simp only [sum_apply, zero_apply, Lp.fourierInv_toTemperedDistribution_eq,
    TemperedDistribution.lineDerivOp_apply_apply, Lp.toTemperedDistribution_apply,
    neg_apply, smul_eq_mul, neg_mul, integral_neg, Finset.sum_neg_distrib, neg_eq_zero] at h
  exact h

/-- The real inverse stress pairs to zero against the gradient of a real
Schwartz test. -/
theorem sum_integral_lineDeriv_mul_re_fourierInv_eq_zero
    (s : Fin 3 → Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))))
    (hs : ∀ᵐ x : EuclideanSpace ℝ (Fin 3) ∂volume, ∑ k, (x k : ℂ) * s k x = 0)
    (φ : 𝓢(EuclideanSpace ℝ (Fin 3), ℝ)) :
    (∑ k, ∫ x, (∂_{EuclideanSpace.single k (1 : ℝ)} φ) x *
      ((𝓕⁻ (s k)) x).re) = 0 := by
  let ψ := φ.postcompCLM Complex.ofRealCLM
  have h := congrArg Complex.re (sum_integral_lineDeriv_mul_fourierInv_eq_zero s hs ψ)
  change Complex.reCLM (∑ k, ∫ x,
    (∂_{EuclideanSpace.single k (1 : ℝ)} ψ) x * (𝓕⁻ (s k)) x) = 0 at h
  rw [map_sum Complex.reCLM] at h
  convert h using 1
  apply Finset.sum_congr rfl
  intro k _
  let d := ∂_{EuclideanSpace.single k (1 : ℝ)} ψ
  have hi : Integrable (fun x => d x * (𝓕⁻ (s k)) x) :=
    (d.memLp 2 volume).integrable_mul (Lp.memLp (𝓕⁻ (s k)))
  change _ = (∫ x, d x * (𝓕⁻ (s k)) x).re
  rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hi]
  apply integral_congr_ae
  filter_upwards [] with x
  have hd : d x = ((∂_{EuclideanSpace.single k (1 : ℝ)} φ) x : ℂ) := by
    simp only [d, ψ, SchwartzMap.lineDerivOp_apply_eq_fderiv]
    have hφ := ((φ.smooth 1).differentiable one_ne_zero x).hasFDerivAt
    exact congrArg (fun D => D (EuclideanSpace.single k 1))
      ((Complex.ofRealCLM.hasFDerivAt.comp x hφ).fderiv)
  rw [Complex.reCLM_apply, hd, Complex.re_ofReal_mul]

local notation "E" => EuclideanSpace ℝ (Fin 3)

/-- In physical space the inverse stress is the Lamé combination of
the inverse gradient components minus the prescribed polarization. -/
theorem inverseStressSpectrum_eq (lam mu : ℝ) (τ : Tensor 3)
    (hμ : mu ≠ 0) (hLong : lam + 2 * mu ≠ 0)
    {f : E → ℂ} (h₁ : Integrable f) (h₂ : MemLp f 2 volume) (j k : Fin 3) :
    let v l m := (memLp_gradientSpectrum lam mu τ hμ hLong l m h₁ h₂).toLp
      (gradientSpectrum lam mu τ f l m)
    𝓕⁻ ((memLp_stressSpectrum lam mu τ hμ hLong j k h₁ h₂).toLp
      (stressSpectrum lam mu τ f j k)) =
      ((lam * (1 : Tensor 3) j k : ℝ) : ℂ) • (∑ l, 𝓕⁻ (v l l)) +
        (mu : ℂ) • (𝓕⁻ (v j k) + 𝓕⁻ (v k j)) - (τ j k : ℂ) • h₂.toLp f := by
  intro v
  let a : ℂ := ((lam * (1 : Tensor 3) j k : ℝ) : ℂ)
  let b : ℂ := mu
  let c : ℂ := τ j k
  let F : Lp ℂ 2 (volume : Measure E) := 𝓕 (h₂.toLp f)
  let tr := ∑ l, v l l
  let w := v j k + v k j
  have hsum : (fun x => tr x) =ᵐ[volume] fun x => ∑ l, gradientSpectrum lam mu τ f l l x := by
    have hdiag (l : Fin 3) : (fun x => v l l x) =ᵐ[volume] gradientSpectrum lam mu τ f l l :=
      MemLp.coeFn_toLp _
    filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun l => v l l), ae_all_iff.mpr hdiag]
      with x hx hd
    rw [hx, Finset.sum_apply]
    exact Finset.sum_congr rfl fun l _ => hd l
  have hw : (fun x => w x) =ᵐ[volume]
      fun x => gradientSpectrum lam mu τ f j k x + gradientSpectrum lam mu τ f k j x := by
    filter_upwards [Lp.coeFn_add (v j k) (v k j), MemLp.coeFn_toLp
      (memLp_gradientSpectrum lam mu τ hμ hLong j k h₁ h₂), MemLp.coeFn_toLp
      (memLp_gradientSpectrum lam mu τ hμ hLong k j h₁ h₂)] with x hx hxy hyx
    exact hx.trans (congrArg₂ (· + ·) hxy hyx)
  have hS : (memLp_stressSpectrum lam mu τ hμ hLong j k h₁ h₂).toLp
      (stressSpectrum lam mu τ f j k) = a • tr + b • w - c • F := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (memLp_stressSpectrum lam mu τ hμ hLong j k h₁ h₂),
      Lp.coeFn_sub (a • tr + b • w) (c • F), Lp.coeFn_add (a • tr) (b • w),
      Lp.coeFn_smul a tr, Lp.coeFn_smul b w, Lp.coeFn_smul c F, hsum, hw,
      (fourierIntegral_ae_eq_plancherel h₁ h₂).symm] with x hs hd ha ht hv hf hs' hw' hf'
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply] at hd ha ht hv hf
    rw [hs, hd, ha, ht, hv, hf, hs', hw']
    change _ = a • _ + b • _ - c • (𝓕 (h₂.toLp f) : Lp ℂ 2 volume) x
    rw [hf']
    simpa [a, b, c, smul_eq_mul] using stressSpectrum_eq_gradientSpectrum lam mu τ f j k x
  rw [hS]
  simp only [tr, w, F, FourierTransform.fourierInv_sub, FourierTransform.fourierInv_add,
    FourierTransform.fourierInv_sum, FourierTransform.fourierInv_smul,
    FourierTransform.fourierInv_fourier_eq, a, b, c]

end LeanSolid.Elastostatics.Eshelby
