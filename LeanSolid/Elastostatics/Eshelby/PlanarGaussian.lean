module

public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Polar Gaussian integrals on a plane -/

@[expose] public section

namespace LeanSolid.Elastostatics.Eshelby

open MeasureTheory Set

/-- The polar change of variables and the azimuth convention give the same
full-circle integral. -/
theorem integral_polarAngle_eq_azimuth (g : ℝ → ℝ)
    (hg : Function.Periodic g (2 * Real.pi)) :
    (∫ φ in Ioo (-Real.pi) Real.pi, g φ) = ∫ φ in (0 : ℝ)..(2 * Real.pi), g φ := by
  rw [← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]
  have h := hg.intervalIntegral_add_eq (-Real.pi) 0
  rwa [show -Real.pi + 2 * Real.pi = Real.pi by ring, zero_add] at h

/-- The two-dimensional radial Jacobian gives the reciprocal of the
quadratic coefficient, up to the factor one half. -/
theorem integral_planarRadialGaussian {q : ℝ} (hq : 0 < q) :
    (∫ r in Ioi (0 : ℝ), r * Real.exp (-(q * r ^ 2))) = (2 * q)⁻¹ := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 1)
    (by norm_num) (by norm_num) hq
  rw [show (-(1 + 1) / 2 : ℝ) = -1 by norm_num,
    show ((1 + 1) / 2 : ℝ) = 1 by norm_num] at h
  simpa only [Real.rpow_one, Real.rpow_two, Real.rpow_neg_one, Real.Gamma_one,
    mul_one, neg_mul, mul_inv_rev, div_eq_mul_inv, one_mul, mul_comm] using h

/-- Integrating a polar Gaussian over the plane leaves the angular amplitude
divided by its positive directional quadratic coefficient. -/
theorem integral_planarGaussian_eq_angular (F : ℝ × ℝ → ℝ) (q g : ℝ → ℝ)
    (hq : ∀ φ ∈ Ioo (-Real.pi) Real.pi, 0 < q φ)
    (hpolar : ∀ r ∈ Ioi (0 : ℝ), ∀ φ ∈ Ioo (-Real.pi) Real.pi,
      F (polarCoord.symm (r, φ)) = q φ * Real.exp (-(q φ * r ^ 2)) * g φ)
    (hF : Integrable F) :
    (∫ x, F x) = (1 / 2 : ℝ) * (∫ φ in Ioo (-Real.pi) Real.pi, g φ) := by
  have hj := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
    polarCoord.open_target.measurableSet
    (fun p _ => (hasFDerivAt_polarCoord_symm p).hasFDerivWithinAt)
    polarCoord.symm.injOn F).mp (hF.integrableOn)
  have hi : IntegrableOn (fun p : ℝ × ℝ => p.1 * F (polarCoord.symm p))
      (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi) := by
    simp only [det_fderivPolarCoordSymm, smul_eq_mul] at hj
    rw [← polarCoord_target]
    apply hj.congr_fun _ polarCoord.open_target.measurableSet
    intro p hp
    exact congrArg (· * F (polarCoord.symm p)) (abs_of_pos hp.1)
  rw [← integral_comp_polarCoord_symm F, polarCoord_target]
  simp only [smul_eq_mul]
  let f (p : ℝ × ℝ) := p.1 * F (polarCoord.symm p)
  change (∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi, f p) = _
  rw [Measure.volume_eq_prod, ← setIntegral_prod_swap _ _ f]
  have hs : IntegrableOn (fun p : ℝ × ℝ => f p.swap) (Ioo (-Real.pi) Real.pi ×ˢ Ioi (0 : ℝ))
      ((volume : Measure ℝ).prod volume) := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hi
    rw [IntegrableOn, ← Measure.prod_restrict]
    exact Integrable.swap hi
  rw [setIntegral_prod _ hs]
  rw [← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro φ hφ
  calc
    (∫ r in Ioi (0 : ℝ), r * F (polarCoord.symm (r, φ))) =
        (q φ * g φ) * (∫ r in Ioi (0 : ℝ), r * Real.exp (-(q φ * r ^ 2))) := by
      rw [← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro r hr
      dsimp only
      rw [hpolar r hr φ hφ]
      ring
    _ = (1 / 2 : ℝ) * g φ := by
      rw [integral_planarRadialGaussian (hq φ hφ)]
      field_simp [(hq φ hφ).ne']

/-- Comparing the same Gaussian integral in two linear coordinate systems
transfers the determinant factor to the angular integral. -/
theorem angularIntegral_planarGaussian_linearEquiv (L : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ))
    (F : ℝ × ℝ → ℝ) (q g q' g' : ℝ → ℝ)
    (hq : ∀ φ ∈ Ioo (-Real.pi) Real.pi, 0 < q φ)
    (hq' : ∀ φ ∈ Ioo (-Real.pi) Real.pi, 0 < q' φ)
    (hpolar : ∀ r ∈ Ioi (0 : ℝ), ∀ φ ∈ Ioo (-Real.pi) Real.pi,
      F (polarCoord.symm (r, φ)) = q φ * Real.exp (-(q φ * r ^ 2)) * g φ)
    (hpolar' : ∀ r ∈ Ioi (0 : ℝ), ∀ φ ∈ Ioo (-Real.pi) Real.pi,
      F (L (polarCoord.symm (r, φ))) = q' φ * Real.exp (-(q' φ * r ^ 2)) * g' φ)
    (hF : Integrable F) :
    (∫ φ in Ioo (-Real.pi) Real.pi, g φ) =
      |L.toContinuousLinearMap.det| * (∫ φ in Ioo (-Real.pi) Real.pi, g' φ) := by
  have hd (p : ℝ × ℝ) (hp : p ∈ (univ : Set (ℝ × ℝ))) :
      HasFDerivWithinAt L L.toContinuousLinearMap univ p :=
    L.toContinuousLinearMap.hasFDerivAt.hasFDerivWithinAt
  have hdet : |L.toContinuousLinearMap.det| ≠ 0 := by
    rw [abs_ne_zero]
    exact L.toLinearEquiv.isUnit_det'.ne_zero
  have hi := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
    MeasurableSet.univ hd L.injective.injOn F).mp hF.integrableOn
  rw [integrableOn_univ] at hi
  have hi' : Integrable (fun p => F (L p)) := by
    simpa only [Pi.smul_def, smul_smul, inv_mul_cancel₀ hdet, one_smul] using
      Integrable.smul |L.toContinuousLinearMap.det|⁻¹ hi
  have he := integral_image_eq_integral_abs_det_fderiv_smul volume
    MeasurableSet.univ hd L.injective.injOn F
  rw [Set.image_univ, Set.range_eq_univ.mpr L.surjective, setIntegral_univ, setIntegral_univ,
    integral_smul] at he
  rw [integral_planarGaussian_eq_angular F q g hq hpolar hF,
    integral_planarGaussian_eq_angular (fun p => F (L p)) q' g' hq' hpolar' hi',
    smul_eq_mul] at he
  linarith only [he]

/-- A planar integrand of degree minus two transforms on the unit circle
by the reciprocal absolute determinant of the linear map. -/
theorem angularIntegral_homogeneous_negTwo (L : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ))
    (f : ℝ × ℝ → ℝ) (hf : Measurable f)
    (hscale : ∀ r : ℝ, 0 < r → ∀ p, f (r • p) = (r ^ 2)⁻¹ * f p)
    {M : ℝ} (hbound : ∀ p, ‖(p.1 ^ 2 + p.2 ^ 2) * f p‖ ≤ M) :
    (∫ φ in Ioo (-Real.pi) Real.pi, f (Real.cos φ, Real.sin φ)) =
      |L.toContinuousLinearMap.det| *
        (∫ φ in Ioo (-Real.pi) Real.pi, f (L (Real.cos φ, Real.sin φ))) := by
  let Q (p : ℝ × ℝ) := p.1 ^ 2 + p.2 ^ 2
  let F (p : ℝ × ℝ) := Real.exp (-Q p) * (Q p * f p)
  let u (φ : ℝ) := (Real.cos φ, Real.sin φ)
  have hG : Integrable (fun p : ℝ × ℝ => Real.exp (-Q p)) := by
    have h : Integrable (fun x : ℝ => Real.exp (-(x ^ 2))) := by
      simpa only [neg_mul, one_mul] using integrable_exp_neg_mul_sq (b := 1) zero_lt_one
    rw [Measure.volume_eq_prod]
    simpa only [Q, neg_add_rev, add_comm, Real.exp_add] using h.mul_prod h
  have hQ : Continuous Q := (continuous_fst.pow 2).add (continuous_snd.pow 2)
  have hF : Integrable F := by
    refine (hG.const_mul M).mono' (((hQ.neg.rexp.measurable).mul
      (hQ.measurable.mul hf)).aestronglyMeasurable) (ae_of_all _ fun p => ?_)
    change ‖Real.exp (-Q p) * (Q p * f p)‖ ≤ M * Real.exp (-Q p)
    rw [norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_comm M]
    exact mul_le_mul_of_nonneg_left (hbound p) (Real.exp_nonneg _)
  have hq (φ : ℝ) : Q (u φ) = 1 := by
    change Real.cos φ ^ 2 + Real.sin φ ^ 2 = 1
    rw [add_comm, Real.sin_sq_add_cos_sq]
  have hq' (φ : ℝ) : 0 < Q (L (u φ)) := by
    by_contra! h
    have hzero : L (u φ) = 0 := by
      apply Prod.ext <;> change _ = (0 : ℝ) <;> dsimp [Q] at h <;>
        nlinarith [sq_nonneg (L (u φ)).1, sq_nonneg (L (u φ)).2]
    have hu := L.injective (hzero.trans L.map_zero.symm)
    simpa [hu, Q] using hq φ
  have hrad (r : ℝ) (hr : 0 < r) (p : ℝ × ℝ) :
      F (r • p) = Q p * Real.exp (-(Q p * r ^ 2)) * f p := by
    have he : Q (r • p) = Q p * r ^ 2 := by
      change (r * p.1) ^ 2 + (r * p.2) ^ 2 = _
      dsimp [Q]
      ring
    dsimp only [F]
    rw [he, hscale r hr]
    field_simp [hr.ne']
  apply angularIntegral_planarGaussian_linearEquiv L F (Q ∘ u) (f ∘ u)
    (Q ∘ L ∘ u) (f ∘ L ∘ u) (fun φ _ => by simp [hq]) (fun φ _ => hq' φ) _ _ hF
  · intro r hr φ _
    exact hrad r hr (u φ)
  · intro r hr φ _
    change F (L (r • u φ)) = _
    rw [map_smul]
    exact hrad r hr (L (u φ))

end LeanSolid.Elastostatics.Eshelby
