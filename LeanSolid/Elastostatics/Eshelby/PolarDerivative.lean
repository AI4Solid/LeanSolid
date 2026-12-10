module

public import LeanSolid.Elastostatics.Eshelby.DirectionIntegration
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Radial differentiation of the exterior angular displacement -/

@[expose] public section

namespace LeanSolid.Elastostatics.Eshelby

open Filter MeasureTheory
open scoped Topology

/-- The azimuthal integral at polar angle `θ`. -/
noncomputable def azimuthIntegral (g : ℝ → ℝ → ℝ) (θ : ℝ) : ℝ :=
  ∫ φ in (0 : ℝ)..(2 * Real.pi), g θ φ

/-- Radial derivative of the exterior polar belt, written so that its
expression extends to the surface `r = 1`. -/
noncomputable def polarBeltRadialDerivative (g : ℝ → ℝ → ℝ) (r : ℝ) : ℝ :=
  ((∫ θ in (Real.arccos r⁻¹)..(Real.arccos (-r⁻¹)),
    azimuthIntegral g θ * Real.cos θ * Real.sin θ) +
    (azimuthIntegral g (Real.arccos (-r⁻¹)) - azimuthIntegral g (Real.arccos r⁻¹)) / r ^ 2) /
    (4 * Real.pi)

/-- Differentiating the exterior belt integral gives a bulk term and a
boundary term. The sine from the surface measure cancels the apparent
singularity of the moving endpoints. -/
theorem hasDerivAt_angularAverage_sectionProfile (g : ℝ → ℝ → ℝ)
    (hg : Continuous (Function.uncurry g)) {r : ℝ} (hr : 1 < r) :
    HasDerivAt (fun t => angularAverage (fun θ φ => g θ φ * sectionProfile (t * Real.cos θ)))
      (polarBeltRadialDerivative g r) r := by
  let a (t : ℝ) := Real.arccos t⁻¹
  let b (t : ℝ) := Real.arccos (-t⁻¹)
  let G (θ : ℝ) := azimuthIntegral g θ * Real.cos θ * Real.sin θ
  let J (t : ℝ) := ∫ θ in a t..b t, G θ
  let K (s : ℝ) := ∫ θ in (0 : ℝ)..s, G θ
  have hG : Continuous G :=
    ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hg _ _).mul
      Real.continuous_cos).mul Real.continuous_sin
  have hK (s : ℝ) : HasDerivAt K (G s) s :=
    intervalIntegral.integral_hasDerivAt_right (hG.intervalIntegrable 0 s)
      (hG.aestronglyMeasurable (μ := volume)).stronglyMeasurableAtFilter hG.continuousAt
  have hJ (t : ℝ) : J t = K (b t) - K (a t) := by
    have h := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (hG.intervalIntegrable 0 (a t))
      (hG.intervalIntegrable (a t) (b t))
    exact eq_sub_of_add_eq' h
  have hpos : 0 < r := zero_lt_one.trans hr
  have hInvPos : 0 < r⁻¹ := inv_pos.mpr hpos
  have hInvLt : r⁻¹ < 1 := inv_lt_one_of_one_lt₀ hr
  let d := Real.sqrt (1 - (r⁻¹) ^ 2)
  have hd : 0 < d := Real.sqrt_pos.2 (by nlinarith [mul_pos hInvPos (sub_pos.mpr hInvLt)])
  have ha : HasDerivAt a ((1 / d) * (r ^ 2)⁻¹) r := by
    have h := (Real.hasDerivAt_arccos (x := r⁻¹) (by linarith) hInvLt.ne).comp r
      (hasDerivAt_inv hpos.ne')
    simpa only [a, d, Function.comp_def, neg_mul_neg] using h
  have hb : HasDerivAt b (-(1 / d) * (r ^ 2)⁻¹) r := by
    have h := (Real.hasDerivAt_arccos (x := -r⁻¹) (by linarith) (by linarith)).comp r
      (hasDerivAt_inv hpos.ne').neg
    simpa only [b, d, Function.comp_def, Pi.neg_apply, neg_sq, neg_neg] using h
  have hdiff : HasDerivAt J
      (G (b r) * (-(1 / d) * (r ^ 2)⁻¹) - G (a r) * ((1 / d) * (r ^ 2)⁻¹)) r :=
    (((hK (b r)).comp r hb).sub ((hK (a r)).comp r ha)).congr_of_eventuallyEq
      (Eventually.of_forall hJ)
  have hmain := ((hasDerivAt_id r).mul hdiff).div_const (4 * Real.pi)
  have hEq : (fun t => t * J t / (4 * Real.pi)) =ᶠ[𝓝 r]
      fun t => angularAverage (fun θ φ => g θ φ * sectionProfile (t * Real.cos θ)) := by
    filter_upwards [Ioi_mem_nhds hr] with t ht
    rw [angularAverage_sectionProfile_eq_polarBelt g t (Set.mem_Ioi.mp ht).le]
    congr 1
    unfold J
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro θ _
    unfold G azimuthIntegral
    simp_rw [mul_assoc, intervalIntegral.integral_mul_const]
    ring
  have hcosA : Real.cos (a r) = r⁻¹ := Real.cos_arccos (by linarith) hInvLt.le
  have hcosB : Real.cos (b r) = -r⁻¹ := Real.cos_arccos (by linarith) (by linarith)
  have hsinA : Real.sin (a r) = d := Real.sin_arccos _
  have hsinB : Real.sin (b r) = d := by simp only [b, Real.sin_arccos, neg_sq, d]
  have hcoeff : r * (G (b r) * (-(1 / d) * (r ^ 2)⁻¹) -
      G (a r) * ((1 / d) * (r ^ 2)⁻¹)) =
      (azimuthIntegral g (b r) - azimuthIntegral g (a r)) / r ^ 2 := by
    dsimp only [G]
    rw [hcosA, hcosB, hsinA, hsinB]
    field_simp [hpos.ne', hd.ne']
  have he := hmain.congr_of_eventuallyEq hEq.symm
  simpa only [polarBeltRadialDerivative, id_eq, one_mul, hcoeff] using he

/-- The two moving edges reach the poles as the radius decreases to one.
Their contributions survive in the one-sided limit of the radial derivative. -/
theorem tendsto_deriv_angularAverage_sectionProfile_boundary (g : ℝ → ℝ → ℝ)
    (hg : Continuous (Function.uncurry g)) :
    Tendsto (deriv (fun t => angularAverage (fun θ φ => g θ φ * sectionProfile (t * Real.cos θ))))
      (𝓝[Set.Ioi 1] 1)
      (𝓝 (((∫ θ in (0 : ℝ)..Real.pi, azimuthIntegral g θ * Real.cos θ * Real.sin θ) +
        (azimuthIntegral g Real.pi - azimuthIntegral g 0)) / (4 * Real.pi))) := by
  let a (t : ℝ) := Real.arccos t⁻¹
  let b (t : ℝ) := Real.arccos (-t⁻¹)
  let G (θ : ℝ) := azimuthIntegral g θ * Real.cos θ * Real.sin θ
  let K (s : ℝ) := ∫ θ in (0 : ℝ)..s, G θ
  have hAz : Continuous (azimuthIntegral g) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hg _ _
  have hG : Continuous G := (hAz.mul Real.continuous_cos).mul Real.continuous_sin
  have hK : Continuous K := (intervalIntegral.differentiable_integral_of_continuous hG).continuous
  have hJ (t : ℝ) : (∫ θ in a t..b t, G θ) = K (b t) - K (a t) :=
    eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hG.intervalIntegrable 0 (a t)) (hG.intervalIntegrable (a t) (b t)))
  have hInv : ContinuousAt (fun t : ℝ => t⁻¹) 1 := continuousAt_id.inv₀ one_ne_zero
  have ha : ContinuousAt a 1 := Real.continuous_arccos.continuousAt.comp hInv
  have hb : ContinuousAt b 1 := Real.continuous_arccos.continuousAt.comp hInv.neg
  have hcont : ContinuousAt (polarBeltRadialDerivative g) 1 := by
    change ContinuousAt (fun t => ((∫ θ in a t..b t, G θ) +
      (azimuthIntegral g (b t) - azimuthIntegral g (a t)) / t ^ 2) / (4 * Real.pi)) 1
    simp_rw [hJ]
    exact (((hK.continuousAt.comp hb).sub (hK.continuousAt.comp ha)).add
      (((hAz.continuousAt.comp hb).sub (hAz.continuousAt.comp ha)).div
        (continuousAt_id.pow 2) (by norm_num))).div_const _
  have hlim := hcont.continuousWithinAt (s := Set.Ioi (1 : ℝ))
  have heq : polarBeltRadialDerivative g =ᶠ[𝓝[Set.Ioi (1 : ℝ)] 1]
      deriv (fun t => angularAverage (fun θ φ => g θ φ * sectionProfile (t * Real.cos θ))) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (hasDerivAt_angularAverage_sectionProfile g hg ht).deriv.symm
  have h := hlim.tendsto.congr' heq
  simpa only [polarBeltRadialDerivative, inv_one, Real.arccos_one, Real.arccos_neg_one,
    one_pow, div_one] using h

end LeanSolid.Elastostatics.Eshelby
