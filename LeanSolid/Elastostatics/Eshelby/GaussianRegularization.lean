module

public import LeanSolid.Elastostatics.Eshelby.FourierEstimates
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! # Gaussian regularization of square-integrable spectra -/

@[expose] public section

namespace LeanSolid.Elastostatics.Eshelby

open MeasureTheory Filter
open scoped FourierTransform Topology

variable {E : Type*} [NormedAddCommGroup E]

/-- The radial Gaussian multiplier on frequency space. -/
noncomputable def gaussianCutoff (t : ℝ) (x : E) : ℂ :=
  (Real.exp (-t * ‖x‖ ^ 2) : ℂ)

theorem continuous_gaussianCutoff (t : ℝ) : Continuous (gaussianCutoff (E := E) t) := by
  unfold gaussianCutoff
  fun_prop

theorem norm_gaussianCutoff_le_one {t : ℝ} (ht : 0 ≤ t) (x : E) :
    ‖gaussianCutoff t x‖ ≤ 1 := by
  rw [gaussianCutoff, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) (sq_nonneg _))

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem memLp_gaussianCutoff {t : ℝ} (ht : 0 < t) :
    MemLp (gaussianCutoff (E := E) t) 2 volume := by
  rw [memLp_two_iff_integrable_sq_norm (continuous_gaussianCutoff t).aestronglyMeasurable]
  have hreal : Integrable (fun x : E => Complex.exp (-(2 * t : ℝ) * (‖x‖ : ℂ) ^ 2)) := by
    simpa only [Complex.ofReal_neg, zero_mul, add_zero] using
      (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
        (b := (↑(2 * t) : ℂ)) (by simpa) 0 (0 : E))
  have he (x : E) : ‖gaussianCutoff t x‖ ^ 2 =
      ‖Complex.exp (-(2 * t : ℝ) * (‖x‖ : ℂ) ^ 2)‖ := by
    rw [gaussianCutoff, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      ← Real.exp_nat_mul, Complex.norm_exp]
    have hc : (-(2 * t : ℝ) * (‖x‖ : ℂ) ^ 2) =
        ((-(2 * t) * ‖x‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hc, Complex.ofReal_re]
    congr 1
    ring
  simpa only [he] using hreal.norm

/-- Gaussian filtering of a square-integrable spectrum permits classical
inverse Fourier integration. -/
theorem integrable_gaussianCutoff_mul {t : ℝ} (ht : 0 < t) {u : E → ℂ}
    (hu : MemLp u 2 volume) : Integrable (fun x => gaussianCutoff t x * u x) :=
  (memLp_gaussianCutoff ht).integrable_mul hu

theorem memLp_gaussianCutoff_mul {t : ℝ} (ht : 0 ≤ t) {u : E → ℂ}
    (hu : MemLp u 2 volume) : MemLp (fun x => gaussianCutoff t x * u x) 2 volume :=
  hu.norm.mono' ((continuous_gaussianCutoff t).aestronglyMeasurable.mul hu.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x => by
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (norm_gaussianCutoff_le_one ht x))

/-- Removing a nonnegative Gaussian cutoff recovers the spectrum in
the square-integrable norm. -/
theorem tendsto_gaussianCutoff_toLp {t : ℕ → ℝ} (ht : ∀ n, 0 ≤ t n)
    (ht₀ : Tendsto t atTop (𝓝 0)) {u : E → ℂ} (hu : MemLp u 2 volume) :
    Tendsto (fun n => (memLp_gaussianCutoff_mul (ht n) hu).toLp
      (fun x => gaussianCutoff (t n) x * u x)) atTop (𝓝 (hu.toLp u)) := by
  let d (n : ℕ) (x : E) := gaussianCutoff (t n) x * u x - u x
  have hd (n : ℕ) : MemLp (d n) 2 volume := (memLp_gaussianCutoff_mul (ht n) hu).sub hu
  have hlim : Tendsto (fun n => ∫ x, ‖d n x‖ ^ 2) atTop (𝓝 (0 : ℝ)) := by
    have hbound : Integrable (fun x => ‖u x‖ ^ 2) :=
      (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mp hu
    simpa only [integral_zero] using
      (tendsto_integral_filter_of_dominated_convergence (f := fun _ : E => (0 : ℝ))
        (F := fun n x => ‖d n x‖ ^ 2)
        (fun x => ‖u x‖ ^ 2)
        (Eventually.of_forall fun n => (hd n).aestronglyMeasurable.norm.pow 2)
        (Eventually.of_forall fun n => ae_of_all _ fun x => by
          have hcut : ‖gaussianCutoff (t n) x - 1‖ ≤ 1 := by
            rw [gaussianCutoff, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
              Real.norm_eq_abs, abs_le]
            exact ⟨by linarith [Real.exp_pos (-t n * ‖x‖ ^ 2)], by
              linarith [Real.exp_le_one_iff.mpr
                (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (ht n)) (sq_nonneg ‖x‖))]⟩
          change ‖‖d n x‖ ^ 2‖ ≤ ‖u x‖ ^ 2
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          apply pow_le_pow_left₀ (norm_nonneg _) _ 2
          change ‖gaussianCutoff (t n) x * u x - u x‖ ≤ _
          have he : gaussianCutoff (t n) x * u x - u x =
              (gaussianCutoff (t n) x - 1) * u x := by rw [sub_mul, one_mul]
          rw [he, norm_mul]
          exact mul_le_of_le_one_left (norm_nonneg _) hcut)
        hbound (ae_of_all _ fun x => by
          have hc : Continuous (fun a : ℝ => ‖gaussianCutoff a x * u x - u x‖ ^ 2) := by
            unfold gaussianCutoff
            fun_prop
          simpa [Function.comp_def, d, gaussianCutoff] using hc.continuousAt.tendsto.comp ht₀))
  have he (n : ℕ) : ‖(hd n).toLp (d n)‖ ^ 2 = ∫ x, ‖d n x‖ ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), L2.inner_def]
    have hi : Integrable (fun x => inner ℂ ((hd n).toLp (d n) x) ((hd n).toLp (d n) x)) :=
      L2.integrable_inner _ _
    rw [← integral_re hi]
    apply integral_congr_ae
    filter_upwards [(hd n).coeFn_toLp] with x hx
    rw [hx, inner_self_eq_norm_sq]
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hsq : Tendsto (fun n => ‖(hd n).toLp (d n)‖ ^ 2) atTop (𝓝 0) := by
    simpa only [he] using hlim
  have hs := Real.continuous_sqrt.continuousAt.tendsto.comp hsq
  have hs' : Tendsto (fun n => Real.sqrt (‖(hd n).toLp (d n)‖ ^ 2)) atTop
      (𝓝 (Real.sqrt 0)) := hs
  have hsub (n : ℕ) : (hd n).toLp (d n) =
      (memLp_gaussianCutoff_mul (ht n) hu).toLp (fun x => gaussianCutoff (t n) x * u x) -
        hu.toLp u :=
    MemLp.toLp_sub (memLp_gaussianCutoff_mul (ht n) hu) hu
  simpa only [Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _), hsub] using hs'

/-- The Gaussian-filtered inverse transforms converge to the inverse of
the original spectrum in physical-space `L²`. -/
theorem tendsto_fourierInv_gaussianCutoff {t : ℕ → ℝ} (ht : ∀ n, 0 ≤ t n)
    (ht₀ : Tendsto t atTop (𝓝 0)) {u : E → ℂ} (hu : MemLp u 2 volume) :
    Tendsto (fun n => 𝓕⁻ ((memLp_gaussianCutoff_mul (ht n) hu).toLp
      (fun x => gaussianCutoff (t n) x * u x))) atTop (𝓝 (𝓕⁻ (hu.toLp u))) :=
  (Lp.fourierTransformₗᵢ E ℂ).symm.continuous.continuousAt.tendsto.comp
    (tendsto_gaussianCutoff_toLp ht ht₀ hu)

/-- Applying an integrable frequency window to a one-dimensional transform
gives convolution with the inverse transform of the window. -/
theorem fourierInv_mul_fourier_real {g f : ℝ → ℂ}
    (hg : Integrable g) (hf : Integrable f) (x : ℝ) :
    𝓕⁻ (fun r => g r * 𝓕 f r) x =
      ∫ s, f s * 𝓕⁻ g (x - s) := by
  let p (r : ℝ) := Complex.exp ((↑(2 * Real.pi * inner ℝ r x) : ℂ) * Complex.I)
  have hp : Continuous p := by
    have hi : Continuous (fun r : ℝ => inner ℝ r x) := continuous_id.inner continuous_const
    unfold p
    exact Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
      (continuous_const.mul hi)).mul continuous_const)
  have hnorm (r : ℝ) : ‖p r‖ = 1 := by
    simp [p, Complex.norm_exp, Complex.mul_re]
  let q (r : ℝ) := p r * g r
  have hq : Integrable q := hg.mono (hp.aestronglyMeasurable.mul hg.aestronglyMeasurable)
    (ae_of_all _ fun r => by simp [q, hnorm])
  have hswap := VectorFourier.integral_fourierIntegral_smul_eq_flip
    (L := (innerSL ℝ (E := ℝ)).toLinearMap₁₂)
    Real.continuous_fourierChar (innerSL ℝ (E := ℝ)).continuous₂ hf hq
  have hflip : ((innerSL ℝ (E := ℝ)).toLinearMap₁₂).flip =
      (innerSL ℝ (E := ℝ)).toLinearMap₁₂ := by
    apply LinearMap.ext
    intro a
    apply LinearMap.ext
    intro b
    change inner ℝ b a = inner ℝ a b
    exact real_inner_comm (a : ℝ) b
  rw [hflip] at hswap
  change (∫ r, 𝓕 f r • q r) = ∫ s, f s • 𝓕 q s at hswap
  have hqf (s : ℝ) : 𝓕 q s = 𝓕⁻ g (x - s) := by
    rw [Real.fourier_eq', Real.fourierInv_eq']
    apply integral_congr_ae
    filter_upwards [] with r
    simp only [smul_eq_mul, q, p, ← mul_assoc, ← Complex.exp_add]
    congr 2
    simp only [Real.inner_apply]
    push_cast
    ring
  rw [Real.fourierInv_eq']
  calc
    _ = ∫ r, 𝓕 f r • q r := by
      apply integral_congr_ae
      filter_upwards [] with r
      change p r • (g r * 𝓕 f r) = _
      simp only [smul_eq_mul, q]
      ring
    _ = _ := by simpa only [hqf, smul_eq_mul] using hswap

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem gaussianCutoff_eq_cexp (t : ℝ) :
    gaussianCutoff (E := E) t =
      (fun y : E => Complex.exp (-(t : ℂ) * (‖y‖ : ℂ) ^ 2)) := by
  funext y
  unfold gaussianCutoff
  rw [Complex.ofReal_exp]
  push_cast
  rfl

/-- The inverse of a Gaussian frequency window is the normalized
physical-space Gaussian with reciprocal scale. -/
theorem fourierInv_gaussianCutoff {c : ℝ} (hc : 0 < c) (x : E) :
    𝓕⁻ (gaussianCutoff (E := E) c⁻¹) x =
      ((Real.pi * c : ℂ) ^ (Module.finrank ℝ E / 2 : ℂ)) *
        Complex.exp (-Real.pi ^ 2 * c * (‖x‖ : ℂ) ^ 2) := by
  rw [Real.fourierInv_eq_fourier_neg]
  rw [gaussianCutoff_eq_cexp, fourier_gaussian_innerProductSpace (by simpa using inv_pos.mpr hc),
    norm_neg, Complex.ofReal_inv, div_inv_eq_mul, div_inv_eq_mul]
  congr 2
  ring

/-- Windowed one-dimensional Fourier inversion converges to the original
function at each continuity point, even for a spectrum outside `L¹`. -/
theorem tendsto_fourierInv_gaussianCutoff_mul_fourier_real
    {f : ℝ → ℂ} (hf : Integrable f) {x : ℝ} (hx : ContinuousAt f x) :
    Tendsto (fun c : ℝ => 𝓕⁻ (fun r : ℝ => gaussianCutoff c⁻¹ r * 𝓕 f r) x)
      atTop (𝓝 (f x)) := by
  apply (Real.tendsto_integral_gaussian_smul' hf hx).congr'
  filter_upwards [Ioi_mem_atTop (0 : ℝ)] with c hc
  have hg : Integrable (gaussianCutoff (E := ℝ) c⁻¹) := by
    have h := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
      (b := (↑(c⁻¹) : ℂ)) (by simpa using inv_pos.mpr hc) 0 (0 : ℝ)
    rw [gaussianCutoff_eq_cexp]
    simpa only [zero_mul, add_zero] using h
  rw [fourierInv_mul_fourier_real hg hf]
  apply integral_congr_ae
  filter_upwards [] with s
  rw [fourierInv_gaussianCutoff hc, smul_eq_mul, mul_comm (f s)]

private theorem norm_fourierInv_gaussianCutoff_real {c : ℝ} (hc : 0 < c) (x : ℝ) :
    ‖𝓕⁻ (gaussianCutoff (E := ℝ) c⁻¹) x‖ =
      Real.sqrt (Real.pi * c) * Real.exp (-(Real.pi ^ 2 * c) * x ^ 2) := by
  have hpc : 0 ≤ Real.pi * c := (mul_pos Real.pi_pos hc).le
  rw [fourierInv_gaussianCutoff hc, Module.finrank_self]
  have he : (- (Real.pi : ℂ) ^ 2 * c * (‖x‖ : ℂ) ^ 2) =
      ((-(Real.pi ^ 2 * c) * x ^ 2 : ℝ) : ℂ) := by
    have hsq : (‖x‖ : ℂ) ^ 2 = ((x ^ 2 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_pow, Real.norm_eq_abs]
      exact congrArg (fun a : ℝ => (a : ℂ)) (sq_abs x)
    rw [hsq]
    push_cast
    ring
  have hs : ((Real.pi * c : ℂ) ^ ((1 : ℕ) / 2 : ℂ)) =
      (Real.sqrt (Real.pi * c) : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hpc]
    push_cast
    rfl
  rw [he, hs, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Complex.norm_exp, Complex.ofReal_re]

/-- Gaussian-windowed inversion preserves a pointwise uniform norm bound.
This controls the angular integral independently of the window width. -/
theorem norm_fourierInv_gaussianCutoff_mul_fourier_real_le {c M : ℝ}
    (hc : 0 < c) {f : ℝ → ℂ} (hf : Integrable f)
    (hbound : ∀ s, ‖f s‖ ≤ M) (x : ℝ) :
    ‖𝓕⁻ (fun r : ℝ => gaussianCutoff c⁻¹ r * 𝓕 f r) x‖ ≤ M := by
  have hg : Integrable (gaussianCutoff (E := ℝ) c⁻¹) := by
    rw [gaussianCutoff_eq_cexp]
    simpa only [zero_mul, add_zero] using
      (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
        (b := (↑(c⁻¹) : ℂ)) (by simpa using inv_pos.mpr hc) 0 (0 : ℝ))
  let K (s : ℝ) := Real.sqrt (Real.pi * c) * Real.exp (-(Real.pi ^ 2 * c) * s ^ 2)
  have hK : Integrable K :=
    (integrable_exp_neg_mul_sq (mul_pos (sq_pos_of_pos Real.pi_pos) hc)).const_mul _
  have hKx : Integrable (fun s => K (x - s)) := hK.comp_sub_left x
  have hmass : (∫ s, K s) = 1 := by
    unfold K
    rw [integral_const_mul, integral_gaussian, ← Real.sqrt_mul (by positivity)]
    have he : Real.pi * c * (Real.pi / (Real.pi ^ 2 * c)) = 1 := by
      field_simp [Real.pi_ne_zero, hc.ne']
    rw [he, Real.sqrt_one]
  rw [fourierInv_mul_fourier_real hg hf]
  apply (norm_integral_le_integral_norm _).trans
  calc
    _ ≤ ∫ s, M * K (x - s) := by
      apply integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
        (hKx.const_mul M)
      exact ae_of_all _ fun s => by
        change ‖f s * 𝓕⁻ (gaussianCutoff (E := ℝ) c⁻¹) (x - s)‖ ≤ M * K (x - s)
        rw [norm_mul, norm_fourierInv_gaussianCutoff_real hc]
        exact mul_le_mul_of_nonneg_right (hbound s) (by positivity)
    _ = M := by
      rw [integral_const_mul, integral_sub_left_eq_self, hmass, mul_one]

/-- A pointwise limit of the real part of the classical regularized inverse
integrals represents the real part of the Plancherel inverse on that region. -/
theorem re_fourierInv_eqOn_ae_of_gaussianCutoff_ae_limit
    {u : EuclideanSpace ℝ (Fin 3) → ℂ} {v : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu : MemLp u 2 volume)
    {t : ℕ → ℝ} (ht : ∀ n, 0 < t n) (ht₀ : Tendsto t atTop (𝓝 0))
    {s : Set (EuclideanSpace ℝ (Fin 3))}
    (hlim : ∀ᵐ x ∂volume.restrict s, Tendsto (fun n => (𝓕⁻ (fun y => gaussianCutoff (t n) y * u y) x).re)
      atTop (𝓝 (v x))) :
    v =ᵐ[volume.restrict s]
      fun x => ((𝓕⁻ (hu.toLp u) : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) x).re := by
  let U n := (memLp_gaussianCutoff_mul (ht n).le hu).toLp
    (fun y => gaussianCutoff (t n) y * u y)
  have hU : Tendsto (fun n => 𝓕⁻ (U n)) atTop (𝓝 (𝓕⁻ (hu.toLp u))) :=
    tendsto_fourierInv_gaussianCutoff (fun n => (ht n).le) ht₀ hu
  obtain ⟨p, hp, hpa⟩ := (tendstoInMeasure_of_tendsto_Lp hU).exists_seq_tendsto_ae
  have he (n : ℕ) : 𝓕⁻ (fun y => gaussianCutoff (t n) y * u y) =ᵐ[volume]
      (𝓕⁻ (U n) : Lp ℂ 2 volume) :=
    fourierInvIntegral_ae_eq_plancherel (integrable_gaussianCutoff_mul (ht n) hu)
      (memLp_gaussianCutoff_mul (ht n).le hu)
  filter_upwards [hlim, ae_restrict_of_ae hpa,
    ae_restrict_of_ae (ae_all_iff.mpr he)] with x hx hseq heq
  exact tendsto_nhds_unique (hx.comp hp.tendsto_atTop)
    (Complex.continuous_re.continuousAt.tendsto.comp
      (hseq.congr fun n => (heq (p n)).symm))

theorem re_fourierInv_eqOn_ae_of_gaussianCutoff_limit
    {u : EuclideanSpace ℝ (Fin 3) → ℂ} {v : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu : MemLp u 2 volume)
    {t : ℕ → ℝ} (ht : ∀ n, 0 < t n) (ht₀ : Tendsto t atTop (𝓝 0))
    {s : Set (EuclideanSpace ℝ (Fin 3))} (hs : MeasurableSet s)
    (hlim : ∀ x ∈ s, Tendsto (fun n => (𝓕⁻ (fun y => gaussianCutoff (t n) y * u y) x).re)
      atTop (𝓝 (v x))) :
    v =ᵐ[volume.restrict s]
      fun x => ((𝓕⁻ (hu.toLp u) : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) x).re :=
  re_fourierInv_eqOn_ae_of_gaussianCutoff_ae_limit hu ht ht₀
    ((ae_restrict_mem hs).mono hlim)

/-- Rescaling the radial frequency by a positive projection length changes
the Gaussian scale and contributes the reciprocal length to the inversion. -/
theorem integral_gaussianCutoff_fourier_rescale (f : ℝ → ℂ)
    (a b t : ℝ) (ha : 0 < a) :
    (∫ r : ℝ, Complex.exp ((↑(2 * Real.pi * (r * b)) : ℂ) * Complex.I) *
      (gaussianCutoff t r * 𝓕 f (a * r))) =
      (a : ℂ)⁻¹ * 𝓕⁻ (fun r : ℝ => gaussianCutoff (t / a ^ 2) r * 𝓕 f r) (b / a) := by
  rw [Real.fourierInv_eq']
  let g (r : ℝ) := Complex.exp ((↑(2 * Real.pi * inner ℝ r (b / a)) : ℂ) * Complex.I) •
    (gaussianCutoff (t / a ^ 2) r * 𝓕 f r)
  change _ = (a : ℂ)⁻¹ * ∫ r, g r
  have hsub := Measure.integral_comp_mul_left g a
  rw [abs_of_pos (inv_pos.mpr ha), Complex.real_smul, Complex.ofReal_inv] at hsub
  rw [← hsub]
  apply integral_congr_ae
  filter_upwards [] with r
  have hin : inner ℝ (a * r) (b / a) = r * b := by
    rw [Real.inner_apply]
    field_simp [ha.ne']
  have hgauss : gaussianCutoff (t / a ^ 2) (a * r) = gaussianCutoff t r := by
    unfold gaussianCutoff
    rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    congr 2
    field_simp [ha.ne']
  dsimp only [g]
  rw [hin, hgauss, smul_eq_mul]

/-- The real part of an integrable Hermitian spectrum integrates over
positive frequencies to half its full-line integral. -/
theorem re_integral_Ioi_eq_half_of_hermitian {g : ℝ → ℂ}
    (hg : Integrable g) (hs : ∀ r, g (-r) = star (g r)) :
    (∫ r in Set.Ioi (0 : ℝ), g r).re = (∫ r, g r).re / 2 := by
  have h := integral_add_compl (s := Set.Ioi (0 : ℝ)) measurableSet_Ioi
    (Complex.reCLM.integrable_comp hg)
  rw [Set.compl_Ioi] at h
  change (∫ r in Set.Ioi (0 : ℝ), (g r).re) +
    (∫ r in Set.Iic (0 : ℝ), (g r).re) = ∫ r, (g r).re at h
  have he : (∫ r in Set.Iic (0 : ℝ), (g r).re) =
      ∫ r in Set.Ioi (0 : ℝ), (g r).re := by
    rw [← neg_zero, ← integral_comp_neg_Ioi]
    simp only [neg_zero, hs, Complex.star_def, Complex.conj_re]
  rw [he] at h
  change Complex.reCLM (∫ r in Set.Ioi (0 : ℝ), g r) =
    Complex.reCLM (∫ r, g r) / 2
  rw [← Complex.reCLM.integral_comp_comm hg.integrableOn,
    ← Complex.reCLM.integral_comp_comm hg]
  change (∫ r in Set.Ioi (0 : ℝ), (g r).re) = (∫ r, (g r).re) / 2
  linarith

/-- Real data have conjugate values at opposite Fourier frequencies. -/
theorem fourier_ofReal_neg (f : ℝ → ℝ)
    (hf : Integrable (fun s => (f s : ℂ))) (r : ℝ) :
    𝓕 (fun s => (f s : ℂ)) (-r) = star (𝓕 (fun s => (f s : ℂ)) r) := by
  rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul]
  let C : ℂ →L[ℝ] ℂ := Complex.conjCLE.toContinuousLinearMap
  have hi : Integrable (fun s : ℝ =>
      Complex.exp ((↑(-2 * Real.pi * s * r) : ℂ) * Complex.I) • (f s : ℂ)) := by
    apply hf.mono
    · exact (by fun_prop : Continuous (fun s : ℝ =>
        Complex.exp ((↑(-2 * Real.pi * s * r) : ℂ) * Complex.I))).aestronglyMeasurable.smul
          hf.aestronglyMeasurable
    · exact ae_of_all _ fun s => by
        simp [Complex.norm_exp, Complex.mul_re]
  change _ = C (∫ s : ℝ, Complex.exp ((↑(-2 * Real.pi * s * r) : ℂ) * Complex.I) •
    (f s : ℂ))
  rw [← C.integral_comp_comm hi]
  apply integral_congr_ae
  filter_upwards [] with s
  change _ = star (Complex.exp ((↑(-2 * Real.pi * s * r) : ℂ) * Complex.I) • (f s : ℂ))
  simp only [smul_eq_mul, star_mul', Complex.star_def, ← Complex.exp_conj, map_mul,
    Complex.conj_ofReal, Complex.conj_I]
  congr 2
  push_cast
  ring

/-- A positive Gaussian makes a radially scaled transform with a plane-wave phase integrable. -/
theorem integrable_gaussianCutoff_fourier_rescale {f : ℝ → ℂ}
    (hf : Integrable f) (a b t : ℝ) (ht : 0 < t) :
    Integrable (fun r : ℝ => Complex.exp ((↑(2 * Real.pi * (r * b)) : ℂ) * Complex.I) *
      (gaussianCutoff t r * 𝓕 f (a * r))) := by
  let g (r : ℝ) := Complex.exp ((↑(2 * Real.pi * (r * b)) : ℂ) * Complex.I) *
    (gaussianCutoff t r * 𝓕 f (a * r))
  change Integrable g
  have hcut : Integrable (gaussianCutoff (E := ℝ) t) := by
    rw [gaussianCutoff_eq_cexp]
    simpa only [zero_mul, add_zero] using
      (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
        (b := (t : ℂ)) (by simpa) 0 (0 : ℝ))
  have hF : Continuous (𝓕 f) := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (innerSL ℝ (E := ℝ)).continuous₂ hf
  have hgc : Continuous g := by
    unfold g
    exact (by fun_prop : Continuous (fun r : ℝ =>
      Complex.exp ((↑(2 * Real.pi * (r * b)) : ℂ) * Complex.I))).mul
      ((continuous_gaussianCutoff t).mul (hF.comp (continuous_const.mul continuous_id)))
  exact (hcut.norm.const_mul (∫ s, ‖f s‖)).mono'
    hgc.aestronglyMeasurable (ae_of_all _ fun r => by
      dsimp only [g]
      simp only [norm_mul, Complex.norm_exp, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
        mul_zero, zero_mul, sub_zero, Real.exp_zero, one_mul]
      simpa only [mul_comm] using
        mul_le_mul_of_nonneg_left (Real.norm_fourier_le_integral_norm
          f (a * r)) (norm_nonneg (gaussianCutoff t r)))

/-- The real half-line radial integral equals the full windowed inverse
transform with the factor `1 / (2 * a)` from symmetry and rescaling. -/
theorem re_integral_Ioi_gaussianCutoff_fourier_rescale (f : ℝ → ℝ)
    (hf : Integrable (fun s => (f s : ℂ))) (a b t : ℝ) (ha : 0 < a) (ht : 0 < t) :
    (∫ r in Set.Ioi (0 : ℝ), Complex.exp ((↑(2 * Real.pi * (r * b)) : ℂ) * Complex.I) *
      (gaussianCutoff t r * 𝓕 (fun s => (f s : ℂ)) (a * r))).re =
      (𝓕⁻ (fun r : ℝ => gaussianCutoff (t / a ^ 2) r *
        𝓕 (fun s => (f s : ℂ)) r) (b / a)).re / (2 * a) := by
  let g (r : ℝ) := Complex.exp ((↑(2 * Real.pi * (r * b)) : ℂ) * Complex.I) *
    (gaussianCutoff t r * 𝓕 (fun s => (f s : ℂ)) (a * r))
  have hg : Integrable g := integrable_gaussianCutoff_fourier_rescale hf a b t ht
  have hs (r : ℝ) : g (-r) = star (g r) := by
    dsimp only [g]
    rw [mul_neg, fourier_ofReal_neg f hf]
    simp only [star_mul', Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
      Complex.conj_I, gaussianCutoff, norm_neg]
    have he : (↑(2 * Real.pi * (-r * b)) : ℂ) * Complex.I =
        (↑(2 * Real.pi * (r * b)) : ℂ) * -Complex.I := by
      push_cast
      ring
    rw [he]
  change (∫ r in Set.Ioi (0 : ℝ), g r).re = _
  rw [re_integral_Ioi_eq_half_of_hermitian hg hs]
  have he := integral_gaussianCutoff_fourier_rescale (fun s => (f s : ℂ)) a b t ha
  change (∫ r, g r) = _ at he
  rw [he, ← Complex.ofReal_inv, Complex.re_ofReal_mul]
  field_simp [ha.ne']

end LeanSolid.Elastostatics.Eshelby
