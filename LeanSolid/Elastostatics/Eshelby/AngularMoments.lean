module

public import LeanSolid.Elastostatics.Eshelby.AngularTensor
public import LeanSolid.Elastostatics.Eshelby.SphericalVolume
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-! # Direction moments in the Eshelby angular integral -/

@[expose] public section

namespace LeanSolid.Elastostatics.Eshelby

open LeanSolid.Math MeasureTheory

/-- A component of the second moment of the normalized reciprocal-dilated direction. -/
noncomputable def directionMoment₂ (e : Ellipsoid) (i j : Fin 3) (θ φ : ℝ) : ℝ :=
  let ξ := e.scaledDirection θ φ
  ξ i * ξ j / (ξ ⬝ᵥ ξ)

/-- A component of the fourth moment of the same normalized direction. -/
noncomputable def directionMoment₄ (e : Ellipsoid) (i j k l : Fin 3) (θ φ : ℝ) : ℝ :=
  let ξ := e.scaledDirection θ φ
  ξ i * ξ j * ξ k * ξ l / (ξ ⬝ᵥ ξ) ^ 2

private theorem continuous_directionNormSq (e : Ellipsoid) :
    Continuous (fun p : ℝ × ℝ => e.scaledDirection p.1 p.2 ⬝ᵥ e.scaledDirection p.1 p.2) :=
  continuous_finsetSum _ fun i _ => (continuous_scaledDirection e i).mul (continuous_scaledDirection e i)

theorem continuous_directionMoment₂ (e : Ellipsoid) (i j : Fin 3) :
    Continuous (Function.uncurry (directionMoment₂ e i j)) :=
  ((continuous_scaledDirection e i).mul (continuous_scaledDirection e j)).div
    (continuous_directionNormSq e) (fun p => scaledDirection_dot_self_ne_zero e p.1 p.2)

theorem continuous_directionMoment₄ (e : Ellipsoid) (i j k l : Fin 3) :
    Continuous (Function.uncurry (directionMoment₄ e i j k l)) :=
  ((((continuous_scaledDirection e i).mul (continuous_scaledDirection e j)).mul
    (continuous_scaledDirection e k)).mul (continuous_scaledDirection e l)).div
    ((continuous_directionNormSq e).pow 2)
    (fun p => pow_ne_zero _ (scaledDirection_dot_self_ne_zero e p.1 p.2))

theorem angularGradientKernel_eq_directionMoments (e : Ellipsoid) (lam mu : ℝ)
    (hμ : mu ≠ 0) (_hLong : lam + 2 * mu ≠ 0) (j i k l : Fin 3) (θ φ : ℝ) :
    angularGradientKernel e lam mu j i k l θ φ =
      ((1 : Tensor 3) j k / mu) * directionMoment₂ e i l θ φ -
        ((lam + mu) / (mu * (lam + 2 * mu))) * directionMoment₄ e i j k l θ φ := by
  let ξ := e.scaledDirection θ φ
  let q := ξ ⬝ᵥ ξ
  have hq : q ≠ 0 := scaledDirection_dot_self_ne_zero e θ φ
  unfold angularGradientKernel directionMoment₂ directionMoment₄
  change (inverseAcoustic lam mu ξ j k * ξ l * ξ i) =
    ((1 : Tensor 3) j k / mu) * (ξ i * ξ l / q) -
      ((lam + mu) / (mu * (lam + 2 * mu))) * (ξ i * ξ j * ξ k * ξ l / q ^ 2)
  simp only [inverseAcoustic, Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
  change (((mu * q)⁻¹ * (1 : Tensor 3) j k -
    ((lam + mu) / (mu * (lam + 2 * mu) * q ^ 2)) * (ξ j * ξ k)) * ξ l * ξ i) = _
  field_simp [hμ, _hLong, hq]

/-- The radial Gaussian factor for the three-dimensional spherical Jacobian. -/
theorem integral_radialGaussian :
    (∫ r in Set.Ioi (0 : ℝ), r ^ 2 * Real.exp (-(r ^ 2))) = Real.sqrt Real.pi / 4 := by
  have h := integral_rpow_mul_exp_neg_rpow (p := 2) (q := 2) (by norm_num) (by norm_num)
  simp only [Real.rpow_two] at h
  rw [h, show ((2 : ℝ) + 1) / 2 = (1 / 2 : ℝ) + 1 by norm_num,
    Real.Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0), Real.Gamma_one_half_eq]
  ring

/-- A radially constant function has its angular average represented by a
Gaussian volume integral. -/
theorem integral_gaussian_eq_angularAverage (f : Vector 3 → ℝ)
    (hf : ∀ (r θ φ : ℝ), 0 < r →
      f (ContinuumMechanics.Spherical.position r θ φ) = f (sphereDirection θ φ))
    (hi : Integrable (fun x => Real.exp (-(x ⬝ᵥ x)) * f x)) :
    (∫ x, Real.exp (-(x ⬝ᵥ x)) * f x) =
      (Real.pi * Real.sqrt Real.pi) * angularAverage (fun θ φ => f (sphereDirection θ φ)) := by
  rw [ContinuumMechanics.Spherical.integral_spherical_interval_angular_first hi]
  have hr (θ φ : ℝ) :
      (∫ r in Set.Ioi (0 : ℝ), (r ^ 2 * Real.sin θ) •
        (Real.exp (-(ContinuumMechanics.Spherical.position r θ φ ⬝ᵥ
          ContinuumMechanics.Spherical.position r θ φ)) *
          f (ContinuumMechanics.Spherical.position r θ φ))) =
        (f (sphereDirection θ φ) * Real.sin θ) * (Real.sqrt Real.pi / 4) := by
    rw [← integral_radialGaussian, ← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r h
    dsimp only
    have hp : ContinuumMechanics.Spherical.position r θ φ ⬝ᵥ
        ContinuumMechanics.Spherical.position r θ φ = r ^ 2 := by
      have hs : sphereDirection θ φ ⬝ᵥ sphereDirection θ φ = 1 := by
        simpa only [dotProduct, pow_two] using sphereDirection_sq_sum θ φ
      change (r • sphereDirection θ φ) ⬝ᵥ (r • sphereDirection θ φ) = _
      rw [smul_dotProduct, dotProduct_smul, hs]
      simp [pow_two]
    rw [hp, hf r θ φ h]
    simp only [smul_eq_mul]
    ring
  unfold angularAverage
  simp_rw [hr, intervalIntegral.integral_mul_const]
  field_simp [Real.pi_ne_zero]

/-- Laplace integral for reciprocal powers, used for the second and fourth direction moments. -/
theorem integral_laplace_nat (m : ℕ) {q : ℝ} (hq : 0 < q) :
    (∫ s in Set.Ioi (0 : ℝ), s ^ m * Real.exp (-(q * s))) =
      (m.factorial : ℝ) / q ^ (m + 1) := by
  have hm : (-1 : ℝ) < (m : ℝ) := neg_one_lt_zero.trans_le (Nat.cast_nonneg m)
  rw [show (m.factorial : ℝ) = Real.Gamma ((m : ℝ) + 1) from
    (Real.Gamma_nat_eq_factorial m).symm, div_eq_mul_inv, mul_comm]
  have hcast : (m : ℝ) + 1 = ((m + 1 : ℕ) : ℝ) := by push_cast; rfl
  simpa only [Real.rpow_one, hcast, Real.rpow_natCast, neg_mul, div_one, one_div,
    inv_one, mul_one, Real.rpow_neg hq.le] using
    (integral_rpow_mul_exp_neg_mul_rpow (p := 1) zero_lt_one hm hq)

theorem integrableOn_laplace_nat (m : ℕ) {q : ℝ} (hq : 0 < q) :
    IntegrableOn (fun s : ℝ => s ^ m * Real.exp (-(q * s))) (Set.Ioi 0) := by
  by_contra h
  have hz := integral_undef h
  rw [integral_laplace_nat m hq] at hz
  exact (ne_of_gt (div_pos (by exact_mod_cast Nat.factorial_pos m) (pow_pos hq _))) hz

/-- Replace a reciprocal power by a Laplace integral and exchange the two integrals.
The numerator vanishes wherever the denominator is zero. -/
theorem integral_div_pow_eq_integral_laplace {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [SFinite μ] (m : ℕ) {p q : α → ℝ}
    (hp : Measurable p) (hq : Measurable q) (hq₀ : ∀ x, 0 ≤ q x)
    (hp₀ : ∀ x, q x = 0 → p x = 0)
    (h : Integrable (fun x => p x / q x ^ (m + 1)) μ) :
    (∫ s in Set.Ioi (0 : ℝ), ∫ x, p x * (s ^ m * Real.exp (-(q x * s))) ∂μ) =
      (m.factorial : ℝ) * ∫ x, p x / q x ^ (m + 1) ∂μ := by
  let ν : Measure ℝ := volume.restrict (Set.Ioi 0)
  let f : α × ℝ → ℝ := fun z => p z.1 * (z.2 ^ m * Real.exp (-(q z.1 * z.2)))
  have hf : Measurable f := (hp.comp measurable_fst).mul
    ((measurable_snd.pow_const m).mul
      ((Real.continuous_exp.measurable).comp (((hq.comp measurable_fst).mul measurable_snd).neg)))
  have heval (x : α) (c : ℝ) (hc : q x = 0 → c = 0) :
      (∫ s, c * (s ^ m * Real.exp (-(q x * s))) ∂ν) =
        (m.factorial : ℝ) * (c / q x ^ (m + 1)) := by
    rcases (hq₀ x).eq_or_lt with hz | hpos
    · simp [hc hz.symm]
    · rw [integral_const_mul, integral_laplace_nat m hpos]
      ring
  have hint : Integrable f (μ.prod ν) := by
    apply (integrable_prod_iff hf.aestronglyMeasurable).mpr
    constructor
    · exact ae_of_all _ fun x => by
        rcases (hq₀ x).eq_or_lt with hz | hpos
        · simp [f, hp₀ x hz.symm]
        · exact (integrableOn_laplace_nat m hpos).const_mul (p x)
    · have hnorm (x : α) : (∫ s, ‖f (x, s)‖ ∂ν) =
          (m.factorial : ℝ) * ‖p x / q x ^ (m + 1)‖ := by
        rw [norm_div, Real.norm_of_nonneg (pow_nonneg (hq₀ x) _),
          ← heval x ‖p x‖ (fun hz => by simp [hp₀ x hz])]
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem (μ := volume) (s := Set.Ioi (0 : ℝ)) measurableSet_Ioi]
          with s hs
        rw [show ‖f (x, s)‖ = ‖p x‖ * ‖s ^ m * Real.exp (-(q x * s))‖ from norm_mul _ _,
          Real.norm_of_nonneg (mul_nonneg (pow_nonneg (Set.mem_Ioi.mp hs).le _) (Real.exp_pos _).le)]
      simpa only [hnorm] using h.norm.const_mul (m.factorial : ℝ)
  calc
    _ = ∫ z, f z ∂(μ.prod ν) := (integral_prod_symm f hint).symm
    _ = ∫ x, ∫ s, f (x, s) ∂ν ∂μ := integral_prod f hint
    _ = _ := by simp_rw [f, heval _ _ (hp₀ _), integral_const_mul]

theorem integrable_gaussian_monomial (n : ℕ) {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : ℝ => x ^ n * Real.exp (-b * x ^ 2)) := by
  have hn : (-1 : ℝ) < (n : ℝ) := neg_one_lt_zero.trans_le (Nat.cast_nonneg n)
  simpa only [Real.rpow_natCast] using integrable_rpow_mul_exp_neg_mul_sq hb hn

theorem integral_gaussian_monomial (n : ℕ) {b : ℝ} (hb : 0 < b) :
    (∫ x : ℝ, x ^ n * Real.exp (-b * x ^ 2)) =
      ((1 + (-1 : ℝ) ^ n) / 2) *
        (b ^ (-((n : ℝ) + 1) / 2) * Real.Gamma (((n : ℝ) + 1) / 2)) := by
  let f : ℝ → ℝ := fun x => x ^ n * Real.exp (-b * x ^ 2)
  have hsplit : (∫ x, f x) = (1 + (-1 : ℝ) ^ n) * ∫ x in Set.Ioi (0 : ℝ), f x := by
    have hcomp := integral_add_compl (s := Set.Ioi (0 : ℝ)) measurableSet_Ioi
      (show Integrable f from integrable_gaussian_monomial n hb)
    rw [Set.compl_Ioi] at hcomp
    have hreflect : (∫ x in Set.Iic (0 : ℝ), f x) =
        (-1 : ℝ) ^ n * ∫ x in Set.Ioi (0 : ℝ), f x := by
      rw [← integral_const_mul]
      calc
        _ = ∫ x in Set.Ioi (0 : ℝ), f (-x) := by
          rw [integral_comp_neg_Ioi]
          simp
        _ = _ := by
          apply setIntegral_congr_fun measurableSet_Ioi
          intro x _
          have hx : (-x) ^ n = (-1 : ℝ) ^ n * x ^ n := by
            calc
              _ = ((-1 : ℝ) * x) ^ n := by rw [neg_one_mul]
              _ = _ := mul_pow _ _ _
          simp only [f, neg_sq, hx]
          ring
    rw [← hcomp, hreflect, add_mul, one_mul]
  have hhalf := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := (n : ℝ))
    (by norm_num) (neg_one_lt_zero.trans_le (Nat.cast_nonneg n)) hb
  simp only [Real.rpow_natCast, Real.rpow_two] at hhalf
  change (∫ x, f x) = _
  rw [hsplit, show (∫ x in Set.Ioi (0 : ℝ), f x) = _ from hhalf]
  ring

theorem integral_gaussian_monomial_two {b : ℝ} (hb : 0 < b) :
    (∫ x : ℝ, x ^ 2 * Real.exp (-b * x ^ 2)) = Real.sqrt (Real.pi / b) / (2 * b) := by
  rw [integral_gaussian_monomial 2 hb]
  rw [show (1 + (-1 : ℝ) ^ (2 : ℕ)) / 2 = 1 by norm_num, one_mul]
  push_cast
  rw [show ((2 : ℝ) + 1) / 2 = 1 / 2 + 1 by norm_num,
    Real.Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0), Real.Gamma_one_half_eq,
    show -((2 : ℝ) + 1) / 2 = -(1 / 2 + 1) by norm_num,
    Real.rpow_neg hb.le, Real.rpow_add hb, Real.rpow_one, ← Real.sqrt_eq_rpow,
    Real.sqrt_div Real.pi_pos.le]
  field_simp [hb.ne', (Real.sqrt_pos.2 hb).ne']

theorem integral_gaussian_monomial_four {b : ℝ} (hb : 0 < b) :
    (∫ x : ℝ, x ^ 4 * Real.exp (-b * x ^ 2)) = 3 * Real.sqrt (Real.pi / b) / (4 * b ^ 2) := by
  rw [integral_gaussian_monomial 4 hb]
  rw [show (1 + (-1 : ℝ) ^ (4 : ℕ)) / 2 = 1 by norm_num, one_mul]
  push_cast
  rw [show ((4 : ℝ) + 1) / 2 = 1 / 2 + 1 + 1 by norm_num,
    Real.Gamma_add_one (by norm_num : (1 / 2 + 1 : ℝ) ≠ 0),
    Real.Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0), Real.Gamma_one_half_eq,
    show -((4 : ℝ) + 1) / 2 = -(1 / 2 + 2) by norm_num,
    Real.rpow_neg hb.le, Real.rpow_add hb, Real.rpow_two, ← Real.sqrt_eq_rpow,
    Real.sqrt_div Real.pi_pos.le]
  field_simp [hb.ne', (Real.sqrt_pos.2 hb).ne']
  ring

/-- Gaussian-weighted monomial in the reciprocal semiaxis coordinates. -/
noncomputable def gaussianDirectionMonomial (e : Ellipsoid) (n : Fin 3 → ℕ)
    (s : ℝ) (x : Vector 3) : ℝ :=
  (∏ i, (x i / e.semiaxis i) ^ n i) *
    Real.exp (-(∑ i, (1 + s / e.semiaxis i ^ 2) * x i ^ 2))

theorem gaussianDirectionMonomial_eq_prod (e : Ellipsoid) (n : Fin 3 → ℕ)
    (s : ℝ) (x : Vector 3) : gaussianDirectionMonomial e n s x =
      ∏ i, ((x i / e.semiaxis i) ^ n i *
        Real.exp (-(1 + s / e.semiaxis i ^ 2) * x i ^ 2)) := by
  unfold gaussianDirectionMonomial
  rw [Finset.prod_mul_distrib, ← Real.exp_sum, ← Finset.sum_neg_distrib]
  simp only [neg_mul]

theorem integrable_gaussianDirectionMonomial (e : Ellipsoid) (n : Fin 3 → ℕ)
    {s : ℝ} (hs : 0 ≤ s) : Integrable (gaussianDirectionMonomial e n s) := by
  change Integrable (fun x => gaussianDirectionMonomial e n s x)
  simp_rw [gaussianDirectionMonomial_eq_prod]
  apply Integrable.fintype_prod (μ := fun _ : Fin 3 => volume)
    (f := fun i t => (t / e.semiaxis i) ^ n i * Real.exp (-(1 + s / e.semiaxis i ^ 2) * t ^ 2))
  intro i
  have hb : 0 < 1 + s / e.semiaxis i ^ 2 :=
    add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg hs (sq_nonneg _))
  simpa only [div_pow, div_eq_mul_inv, mul_pow, inv_pow, mul_left_comm, mul_comm, mul_assoc] using
    (integrable_gaussian_monomial (n i) hb).const_mul ((e.semiaxis i ^ n i)⁻¹)

theorem integral_gaussianDirectionMonomial (e : Ellipsoid) (n : Fin 3 → ℕ) (s : ℝ) :
    (∫ x, gaussianDirectionMonomial e n s x) =
      ∏ i, (∫ t : ℝ, t ^ n i * Real.exp (-(1 + s / e.semiaxis i ^ 2) * t ^ 2)) /
        e.semiaxis i ^ n i := by
  simp_rw [gaussianDirectionMonomial_eq_prod]
  rw [integral_fin_nat_prod_volume_eq_prod (E := fun _ : Fin 3 => ℝ)
    (fun i t => (t / e.semiaxis i) ^ n i * Real.exp (-(1 + s / e.semiaxis i ^ 2) * t ^ 2))]
  apply Finset.prod_congr rfl
  intro i _
  calc
    _ = ∫ t : ℝ, (e.semiaxis i ^ n i)⁻¹ *
        (t ^ n i * Real.exp (-(1 + s / e.semiaxis i ^ 2) * t ^ 2)) := by
      apply integral_congr_ae
      exact ae_of_all _ fun t => by
        dsimp only
        rw [div_pow, div_eq_mul_inv]
        ring
    _ = _ := by simp only [integral_const_mul, div_eq_mul_inv, mul_comm]

/-- The degree-dependent part of the normalized Gaussian moments through degree four. -/
noncomputable def gaussianMomentFactor (d : ℝ) : ℕ → ℝ
  | 0 => 1
  | 2 => 1 / (2 * d)
  | 4 => 3 / (4 * d ^ 2)
  | _ => 0

theorem scaled_gaussian_monomial {a s : ℝ} (ha : 0 < a) (hs : 0 ≤ s)
    {n : ℕ} (hn : n ≤ 4) :
    (∫ x : ℝ, x ^ n * Real.exp (-(1 + s / a ^ 2) * x ^ 2)) / a ^ n =
      (Real.sqrt Real.pi * (a / Real.sqrt (a ^ 2 + s))) *
        gaussianMomentFactor (a ^ 2 + s) n := by
  have hb : 0 < 1 + s / a ^ 2 :=
    add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg hs (sq_nonneg _))
  have hd : 0 < a ^ 2 + s := add_pos_of_pos_of_nonneg (pow_pos ha _) hs
  have hcoef : 1 + s / a ^ 2 = (a ^ 2 + s) / a ^ 2 := by
    rw [add_div, div_self (pow_ne_zero _ ha.ne')]
  have hsqrt : Real.sqrt (Real.pi / (1 + s / a ^ 2)) =
      Real.sqrt Real.pi * (a / Real.sqrt (a ^ 2 + s)) := by
    rw [Real.sqrt_div Real.pi_pos.le, hcoef, Real.sqrt_div hd.le, Real.sqrt_sq ha.le]
    rw [div_div_eq_mul_div, mul_div_assoc]
  interval_cases n
  · simp only [pow_zero, one_mul, div_one, gaussianMomentFactor, mul_one, integral_gaussian, hsqrt]
  · rw [integral_gaussian_monomial 1 hb]
    norm_num [gaussianMomentFactor]
  · rw [integral_gaussian_monomial_two hb, hsqrt, hcoef, gaussianMomentFactor]
    field_simp [ha.ne', hd.ne']
  · rw [integral_gaussian_monomial 3 hb]
    norm_num [gaussianMomentFactor]
  · rw [integral_gaussian_monomial_four hb, hsqrt, hcoef, gaussianMomentFactor]
    field_simp [ha.ne', hd.ne']

/-- The classical ellipsoidal denominator, the product of the three square roots. -/
noncomputable def semiaxisDelta (e : Ellipsoid) (s : ℝ) : ℝ :=
  ∏ i, Real.sqrt (e.semiaxis i ^ 2 + s)

theorem integral_gaussianDirectionMonomial_semiaxes (e : Ellipsoid) (n : Fin 3 → ℕ)
    (hn : ∀ i, n i ≤ 4) {s : ℝ} (hs : 0 ≤ s) :
    (∫ x, gaussianDirectionMonomial e n s x) =
      (Real.sqrt Real.pi ^ 3 * ((∏ i, e.semiaxis i) / semiaxisDelta e s)) *
        ∏ i, gaussianMomentFactor (e.semiaxis i ^ 2 + s) (n i) := by
  rw [integral_gaussianDirectionMonomial]
  simp_rw [fun i => scaled_gaussian_monomial (e.semiaxis_pos i) hs (hn i)]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.prod_div_distrib]
  simp [semiaxisDelta]

/-- Squared length of a direction after reciprocal semiaxis scaling. -/
noncomputable def reciprocalDirectionNormSq (e : Ellipsoid) (x : Vector 3) : ℝ :=
  ∑ i, (x i / e.semiaxis i) ^ 2

/-- Monomial in reciprocal semiaxis coordinates. -/
noncomputable def reciprocalDirectionMonomial (e : Ellipsoid) (n : Fin 3 → ℕ)
    (x : Vector 3) : ℝ := ∏ i, (x i / e.semiaxis i) ^ n i

theorem reciprocalDirectionNormSq_nonneg (e : Ellipsoid) (x : Vector 3) :
    0 ≤ reciprocalDirectionNormSq e x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem abs_reciprocalDirectionMonomial_le (e : Ellipsoid) (n : Fin 3 → ℕ)
    {k : ℕ} (hn : ∑ i, n i = 2 * k) (x : Vector 3) :
    |reciprocalDirectionMonomial e n x| ≤ reciprocalDirectionNormSq e x ^ k := by
  let q := reciprocalDirectionNormSq e x
  have hq : 0 ≤ q := reciprocalDirectionNormSq_nonneg e x
  unfold reciprocalDirectionMonomial
  simp only [Finset.abs_prod, abs_pow]
  calc
    _ ≤ ∏ i, (Real.sqrt q) ^ n i := by
      refine Finset.prod_le_prod₀ (fun i _ => pow_nonneg (abs_nonneg (x i / e.semiaxis i)) _) ?_
      intro i _
      apply pow_le_pow_left₀ (abs_nonneg _)
      apply Real.abs_le_sqrt
      exact Finset.single_le_sum (fun j _ => sq_nonneg (x j / e.semiaxis j)) (Finset.mem_univ i)
    _ = q ^ k := by
      rw [Finset.prod_pow_eq_pow_sum, hn, pow_mul, Real.sq_sqrt hq]

theorem abs_reciprocalDirection_ratio_le (e : Ellipsoid) (n : Fin 3 → ℕ)
    {k : ℕ} (hn : ∑ i, n i = 2 * k) (x : Vector 3) :
    |reciprocalDirectionMonomial e n x / reciprocalDirectionNormSq e x ^ k| ≤ 1 := by
  have hq := reciprocalDirectionNormSq_nonneg e x
  rw [abs_div, abs_of_nonneg (pow_nonneg hq _)]
  rcases (pow_nonneg hq k).eq_or_lt with hz | hp
  · simp [← hz]
  · exact (div_le_one hp).2 (abs_reciprocalDirectionMonomial_le e n hn x)

theorem continuous_reciprocalDirectionNormSq (e : Ellipsoid) :
    Continuous (reciprocalDirectionNormSq e) :=
  continuous_finsetSum _ fun i _ => ((continuous_apply i).div_const _).pow _

theorem continuous_reciprocalDirectionMonomial (e : Ellipsoid) (n : Fin 3 → ℕ) :
    Continuous (reciprocalDirectionMonomial e n) :=
  continuous_finsetProd _ fun i _ => ((continuous_apply i).div_const _).pow _

theorem integrable_gaussian_direction_ratio (e : Ellipsoid) (n : Fin 3 → ℕ)
    {k : ℕ} (hn : ∑ i, n i = 2 * k) :
    Integrable (fun x : Vector 3 => Real.exp (-(x ⬝ᵥ x)) *
      (reciprocalDirectionMonomial e n x / reciprocalDirectionNormSq e x ^ k)) := by
  have hg : Integrable (fun x : Vector 3 => Real.exp (-(x ⬝ᵥ x))) := by
    apply (integrable_gaussianDirectionMonomial e (fun _ => 0) (s := 0) le_rfl).congr
    exact ae_of_all _ fun x => by simp [gaussianDirectionMonomial, dotProduct, pow_two]
  refine hg.mono' ?_ (ae_of_all _ fun x => ?_)
  · have hcont : Continuous (fun x : Vector 3 => x ⬝ᵥ x) :=
      continuous_finsetSum _ fun i _ => (continuous_apply i).mul (continuous_apply i)
    exact (hcont.neg.rexp.measurable.mul ((continuous_reciprocalDirectionMonomial e n).measurable.div
      ((continuous_reciprocalDirectionNormSq e).measurable.pow_const k))).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (abs_reciprocalDirection_ratio_le e n hn x)

theorem direction_ratio_smul (e : Ellipsoid) (n : Fin 3 → ℕ) {k : ℕ}
    (hn : ∑ i, n i = 2 * k) {r : ℝ} (hr : r ≠ 0) (x : Vector 3) :
    reciprocalDirectionMonomial e n (r • x) / reciprocalDirectionNormSq e (r • x) ^ k =
      reciprocalDirectionMonomial e n x / reciprocalDirectionNormSq e x ^ k := by
  have hm : reciprocalDirectionMonomial e n (r • x) =
      r ^ (2 * k) * reciprocalDirectionMonomial e n x := by
    unfold reciprocalDirectionMonomial
    simp_rw [Pi.smul_apply, smul_eq_mul, mul_div_assoc, mul_pow]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hn]
  have hq : reciprocalDirectionNormSq e (r • x) = r ^ 2 * reciprocalDirectionNormSq e x := by
    unfold reciprocalDirectionNormSq
    simp_rw [Pi.smul_apply, smul_eq_mul, mul_div_assoc, mul_pow, Finset.mul_sum]
  rw [hm, hq, mul_pow, ← pow_mul, mul_div_mul_left _ _ (pow_ne_zero _ hr)]

/-- Reduction of normalized angular moments to one-dimensional semiaxis integrals. -/
theorem angularAverage_direction_ratio_semiaxes (e : Ellipsoid) (n : Fin 3 → ℕ) (m : ℕ)
    (hn : ∑ i, n i = 2 * (m + 1)) (hn₄ : ∀ i, n i ≤ 4) :
    (m.factorial : ℝ) * angularAverage (fun θ φ =>
      reciprocalDirectionMonomial e n (sphereDirection θ φ) /
        reciprocalDirectionNormSq e (sphereDirection θ φ) ^ (m + 1)) =
      ∫ s in Set.Ioi (0 : ℝ), s ^ m * ((∏ i, e.semiaxis i) / semiaxisDelta e s) *
        ∏ i, gaussianMomentFactor (e.semiaxis i ^ 2 + s) (n i) := by
  let q := reciprocalDirectionNormSq e
  let p : Vector 3 → ℝ := fun x => Real.exp (-(x ⬝ᵥ x)) * reciprocalDirectionMonomial e n x
  let f : Vector 3 → ℝ := fun x => reciprocalDirectionMonomial e n x / q x ^ (m + 1)
  have hcont : Continuous (fun x : Vector 3 => x ⬝ᵥ x) :=
    continuous_finsetSum _ fun i _ => (continuous_apply i).mul (continuous_apply i)
  have hp : Measurable p := (hcont.neg.rexp.mul (continuous_reciprocalDirectionMonomial e n)).measurable
  have hp₀ (x : Vector 3) (hz : q x = 0) : p x = 0 := by
    have h := abs_reciprocalDirectionMonomial_le e n hn x
    change |reciprocalDirectionMonomial e n x| ≤ q x ^ (m + 1) at h
    rw [hz, pow_succ, mul_zero] at h
    have habs := le_antisymm h (abs_nonneg _)
    have hzero : reciprocalDirectionMonomial e n x = 0 := by simpa using habs
    simp [p, hzero]
  have hi : Integrable (fun x => p x / q x ^ (m + 1)) volume := by
    simpa only [p, q, mul_div_assoc] using integrable_gaussian_direction_ratio e n hn
  have hF := integral_div_pow_eq_integral_laplace volume m hp
    (continuous_reciprocalDirectionNormSq e).measurable (reciprocalDirectionNormSq_nonneg e) hp₀ hi
  have hA := integral_gaussian_eq_angularAverage f
    (fun r θ φ hr => direction_ratio_smul e n hn hr.ne' (sphereDirection θ φ))
    (integrable_gaussian_direction_ratio e n hn)
  have hInner (s : ℝ) :
      (∫ x, p x * (s ^ m * Real.exp (-(q x * s)))) = s ^ m * ∫ x, gaussianDirectionMonomial e n s x := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    refine ae_of_all _ fun x => ?_
    have hExp : -(x ⬝ᵥ x) + -(q x * s) = -(∑ i, (1 + s / e.semiaxis i ^ 2) * x i ^ 2) := by
      simp only [q, reciprocalDirectionNormSq, dotProduct, Finset.sum_mul, add_mul, one_mul,
        ← Finset.sum_add_distrib, ← neg_add]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [div_pow]
      ring
    dsimp only [p, gaussianDirectionMonomial, reciprocalDirectionMonomial]
    rw [← hExp, Real.exp_add]
    ring
  change (∫ s in Set.Ioi (0 : ℝ), ∫ x : Vector 3, p x * (s ^ m * Real.exp (-(q x * s)))) =
    (m.factorial : ℝ) * ∫ x, p x / q x ^ (m + 1) at hF
  simp_rw [hInner] at hF
  simp only [p, mul_div_assoc] at hF
  change _ = (m.factorial : ℝ) * (∫ x : Vector 3, Real.exp (-(x ⬝ᵥ x)) * f x) at hF
  rw [hA] at hF
  have hNorm : Real.sqrt Real.pi ^ 3 = Real.pi * Real.sqrt Real.pi := by
    rw [pow_succ, Real.sq_sqrt Real.pi_pos.le]
  have hL : (∫ s in Set.Ioi (0 : ℝ), s ^ m * ∫ x, gaussianDirectionMonomial e n s x) =
      (Real.pi * Real.sqrt Real.pi) * ∫ s in Set.Ioi (0 : ℝ),
        s ^ m * ((∏ i, e.semiaxis i) / semiaxisDelta e s) *
          ∏ i, gaussianMomentFactor (e.semiaxis i ^ 2 + s) (n i) := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro s hs
    dsimp only
    rw [integral_gaussianDirectionMonomial_semiaxes e n hn₄ (Set.mem_Ioi.mp hs).le, hNorm]
    ring
  rw [hL] at hF
  apply mul_left_cancel₀ (mul_ne_zero Real.pi_ne_zero (Real.sqrt_pos.2 Real.pi_pos).ne')
  rw [hF]
  ring

/-- The contribution of one coordinate index to the monomial exponents. -/
def axisMultiplicity (i : Fin 3) (a : Fin 3) : ℕ := if a = i then 1 else 0

@[simp] theorem sum_axisMultiplicity (i : Fin 3) : ∑ a, axisMultiplicity i a = 1 := by
  simp [axisMultiplicity]

@[simp] theorem prod_pow_axisMultiplicity (v : Vector 3) (i : Fin 3) :
    (∏ a, v a ^ axisMultiplicity i a) = v i := by
  simp [axisMultiplicity]

/-- One-dimensional semiaxis integral for a direction moment of degree `2 * (m + 1)`. -/
noncomputable def semiaxisMoment (e : Ellipsoid) (n : Fin 3 → ℕ) (m : ℕ) : ℝ :=
  ∫ s in Set.Ioi (0 : ℝ), s ^ m * ((∏ i, e.semiaxis i) / semiaxisDelta e s) *
    ∏ i, gaussianMomentFactor (e.semiaxis i ^ 2 + s) (n i)

theorem angularAverage_directionMoment₂ (e : Ellipsoid) (i j : Fin 3) :
    angularAverage (directionMoment₂ e i j) =
      semiaxisMoment e (fun a => axisMultiplicity i a + axisMultiplicity j a) 0 := by
  let n : Fin 3 → ℕ := fun a => axisMultiplicity i a + axisMultiplicity j a
  have hn : ∑ a, n a = 2 * (0 + 1) := by simp [n, Finset.sum_add_distrib]
  have hn₄ (a : Fin 3) : n a ≤ 4 := by
    have h := Finset.single_le_sum (f := n) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
    rw [hn] at h
    omega
  have h := angularAverage_direction_ratio_semiaxes e n 0 hn hn₄
  have heq (θ φ : ℝ) : reciprocalDirectionMonomial e n (sphereDirection θ φ) /
      reciprocalDirectionNormSq e (sphereDirection θ φ) ^ (0 + 1) = directionMoment₂ e i j θ φ := by
    simp only [reciprocalDirectionMonomial, n, pow_add, Finset.prod_mul_distrib,
      Ellipsoid.scaledDirection, prod_pow_axisMultiplicity, zero_add, pow_one,
      reciprocalDirectionNormSq, directionMoment₂, dotProduct, pow_two]
  simpa only [heq, Nat.factorial_zero, Nat.cast_one, one_mul, semiaxisMoment, n] using h

theorem angularAverage_directionMoment₄ (e : Ellipsoid) (i j k l : Fin 3) :
    angularAverage (directionMoment₄ e i j k l) =
      semiaxisMoment e (fun a => axisMultiplicity i a + axisMultiplicity j a +
        axisMultiplicity k a + axisMultiplicity l a) 1 := by
  let n : Fin 3 → ℕ := fun a => axisMultiplicity i a + axisMultiplicity j a +
    axisMultiplicity k a + axisMultiplicity l a
  have hn : ∑ a, n a = 2 * (1 + 1) := by simp [n, Finset.sum_add_distrib]
  have hn₄ (a : Fin 3) : n a ≤ 4 := by
    have h := Finset.single_le_sum (f := n) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
    rw [hn] at h
    exact h
  have h := angularAverage_direction_ratio_semiaxes e n 1 hn hn₄
  have heq (θ φ : ℝ) : reciprocalDirectionMonomial e n (sphereDirection θ φ) /
      reciprocalDirectionNormSq e (sphereDirection θ φ) ^ (1 + 1) = directionMoment₄ e i j k l θ φ := by
    simp only [reciprocalDirectionMonomial, n, pow_add, Finset.prod_mul_distrib,
      Ellipsoid.scaledDirection, prod_pow_axisMultiplicity, reciprocalDirectionNormSq, pow_one,
      directionMoment₄, dotProduct, pow_two]
  simpa only [heq, Nat.factorial_one, Nat.cast_one, one_mul, semiaxisMoment, n] using h

private theorem angularAverage_sub (f g : ℝ → ℝ → ℝ)
    (hf : Continuous (Function.uncurry f)) (hg : Continuous (Function.uncurry g)) :
    angularAverage (fun θ φ => f θ φ - g θ φ) = angularAverage f - angularAverage g := by
  have hw (u : ℝ → ℝ → ℝ) (hu : Continuous (Function.uncurry u)) :
      Continuous (fun p : ℝ × ℝ => u p.1 p.2 * Real.sin p.1) :=
    hu.mul (Real.continuous_sin.comp continuous_fst)
  have hi (θ : ℝ) : (∫ φ in (0 : ℝ)..(2 * Real.pi), (f θ φ - g θ φ) * Real.sin θ) =
      (∫ φ in (0 : ℝ)..(2 * Real.pi), f θ φ * Real.sin θ) -
        ∫ φ in (0 : ℝ)..(2 * Real.pi), g θ φ * Real.sin θ := by
    simp_rw [sub_mul]
    exact intervalIntegral.integral_sub
      (((hw f hf).comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
      (((hw g hg).comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
  unfold angularAverage
  simp_rw [hi]
  rw [intervalIntegral.integral_sub
    ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (hw f hf) _ _).intervalIntegrable _ _)
    ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (hw g hg) _ _).intervalIntegrable _ _),
    sub_div]

/-- The unsymmetrized strain kernel evaluated by one-dimensional semiaxis integrals. -/
noncomputable def semiaxisGradientComponent (e : Ellipsoid) (lam mu : ℝ) (j i k l : Fin 3) : ℝ :=
  ((1 : Tensor 3) j k / mu) *
    semiaxisMoment e (fun a => axisMultiplicity i a + axisMultiplicity l a) 0 -
  ((lam + mu) / (mu * (lam + 2 * mu))) *
    semiaxisMoment e (fun a => axisMultiplicity i a + axisMultiplicity j a +
      axisMultiplicity k a + axisMultiplicity l a) 1

theorem angularGradientComponent_eq_semiaxis (e : Ellipsoid) (lam mu : ℝ)
    (hμ : mu ≠ 0) (hLong : lam + 2 * mu ≠ 0) (j i k l : Fin 3) :
    angularAverage (angularGradientKernel e lam mu j i k l) =
      semiaxisGradientComponent e lam mu j i k l := by
  let c := (1 : Tensor 3) j k / mu
  let d := (lam + mu) / (mu * (lam + 2 * mu))
  have h : angularGradientKernel e lam mu j i k l =
      fun θ φ => directionMoment₂ e i l θ φ * c - directionMoment₄ e i j k l θ φ * d := by
    funext θ φ
    rw [angularGradientKernel_eq_directionMoments e lam mu hμ hLong]
    exact congrArg₂ (· - ·) (mul_comm _ _) (mul_comm _ _)
  rw [h, angularAverage_sub (fun θ φ => directionMoment₂ e i l θ φ * c)
    (fun θ φ => directionMoment₄ e i j k l θ φ * d)
    ((continuous_directionMoment₂ e i l).mul continuous_const)
    ((continuous_directionMoment₄ e i j k l).mul continuous_const),
    angularAverage_mul_const, angularAverage_mul_const, angularAverage_directionMoment₂,
    angularAverage_directionMoment₄, semiaxisGradientComponent]
  exact congrArg₂ (· - ·) (mul_comm _ _) (mul_comm _ _)

theorem hillComponent_eq_semiaxis (e : Ellipsoid) (lam mu : ℝ)
    (hμ : mu ≠ 0) (hLong : lam + 2 * mu ≠ 0) (i j k l : Fin 3) :
    hillComponent e lam mu i j k l =
      (semiaxisGradientComponent e lam mu i j k l + semiaxisGradientComponent e lam mu j i k l) / 2 := by
  simp only [hillComponent, angularGradientComponent_eq_semiaxis e lam mu hμ hLong]

/-- The Eshelby map in principal coordinates, evaluated using only one-dimensional
semiaxis integrals and the isotropic stiffness applied to the eigenstrain. -/
theorem angularEshelby_apply_eq_semiaxis (e : Ellipsoid) (lam mu : ℝ)
    (hμ : mu ≠ 0) (hLong : lam + 2 * mu ≠ 0) (εStar : Tensor 3) (i j : Fin 3) :
    angularEshelby e lam mu εStar i j =
      ∑ k, ∑ l, ((semiaxisGradientComponent e lam mu i j k l +
        semiaxisGradientComponent e lam mu j i k l) / 2) *
        LinearElasticity.stiffness 3 lam mu εStar k l := by
  simp only [angularEshelby, LinearMap.comp_apply, angularHill, LinearMap.coe_mk,
    AddHom.coe_mk, Matrix.of_apply, hillComponent_eq_semiaxis e lam mu hμ hLong]

end LeanSolid.Elastostatics.Eshelby
