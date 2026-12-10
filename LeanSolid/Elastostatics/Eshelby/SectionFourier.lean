module

public import LeanSolid.Elastostatics.Eshelby.AngularDisplacement
public import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.Ring

/-! # Fourier differentiation of the ball section -/

@[expose] public section

namespace LeanSolid.Elastostatics.Eshelby

open MeasureTheory
open scoped FourierTransform

/-- The truncated linear section profile is bounded on the whole line. -/
theorem norm_sectionProfile_le_one (s : ℝ) : ‖(sectionProfile s : ℂ)‖ ≤ 1 := by
  by_cases hs : |s| < 1
  · simpa [sectionProfile, hs, Complex.norm_real, Real.norm_eq_abs] using hs.le
  · simp [sectionProfile, hs]

/-- The section derivative is integrable because it is a linear function
restricted to the finite interval of nonempty sections. -/
theorem integrable_sectionProfile : Integrable (fun s : ℝ => (sectionProfile s : ℂ)) := by
  have he : (fun s : ℝ => (sectionProfile s : ℂ)) =
      (Set.Ioo (-1 : ℝ) 1).indicator (fun s => (s : ℂ)) := by
    funext s
    by_cases hs : s ∈ Set.Ioo (-1 : ℝ) 1
    · rw [Set.indicator_of_mem hs]
      simp [sectionProfile, abs_lt.mpr hs]
    · rw [Set.indicator_of_notMem hs]
      have hn : ¬ |s| < 1 := fun h => hs (abs_lt.mp h)
      simp [sectionProfile, hn]
  rw [he, integrable_indicator_iff measurableSet_Ioo]
  exact (Complex.continuous_ofReal.continuousOn.integrableOn_compact isCompact_Icc).mono_set
    Set.Ioo_subset_Icc_self

/-- At an interior projection the cutoff is locally inactive. -/
theorem continuousAt_sectionProfile {s : ℝ} (hs : |s| < 1) :
    ContinuousAt (fun y : ℝ => (sectionProfile y : ℂ)) s := by
  have hmem : Set.Ioo (-1 : ℝ) 1 ∈ nhds s := isOpen_Ioo.mem_nhds (abs_lt.mp hs)
  apply Complex.continuous_ofReal.continuousAt.congr
  filter_upwards [hmem] with y hy
  simp [sectionProfile, abs_lt.mpr hy]

/-- The two endpoints of the section support are its only discontinuities. -/
theorem continuousAt_sectionProfile_of_abs_ne_one {s : ℝ} (hs : |s| ≠ 1) :
    ContinuousAt (fun y : ℝ => (sectionProfile y : ℂ)) s := by
  rcases lt_or_gt_of_ne hs with h | h
  · exact continuousAt_sectionProfile h
  · have hmem : {y : ℝ | 1 < |y|} ∈ nhds s :=
      (isOpen_lt continuous_const continuous_abs).mem_nhds h
    apply (continuousAt_const : ContinuousAt (fun _ : ℝ => (0 : ℂ)) s).congr
    filter_upwards [hmem] with y hy
    have hy' : 1 < |y| := hy
    simp [sectionProfile, not_lt_of_ge hy'.le]

/-- Fourier differentiation of the parabolic section on its support.
The vanishing endpoint values eliminate the boundary terms. -/
theorem integral_sectionProfile_exp (z : ℂ) :
    (2 : ℂ) * (∫ s in (-1 : ℝ)..1, (sectionProfile s : ℂ) * Complex.exp (z * s)) =
      z * ∫ s in (-1 : ℝ)..1, (1 - (s : ℂ) ^ 2) * Complex.exp (z * s) := by
  let p (s : ℝ) : ℂ := 1 - (s : ℂ) ^ 2
  let q (s : ℝ) : ℂ := Complex.exp (z * s)
  have hp (s : ℝ) : HasDerivAt p (-2 * (s : ℂ)) s := by
    have hs : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 s := Complex.ofRealCLM.hasFDerivAt.hasDerivAt
    have he : p = (fun _ : ℝ => (1 : ℂ)) - (fun t : ℝ => (t : ℂ)) * (fun t : ℝ => (t : ℂ)) := by
      funext t
      change 1 - (t : ℂ) ^ 2 = 1 - (t : ℂ) * (t : ℂ)
      rw [pow_two]
    rw [he]
    convert (hasDerivAt_const s (1 : ℂ)).sub (hs.mul hs) using 1
    ring
  have hq (s : ℝ) : HasDerivAt q (z * q s) s := by
    have hs : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 s := Complex.ofRealCLM.hasFDerivAt.hasDerivAt
    simpa [q, mul_comm] using (hs.const_mul z).cexp
  have hpc : Continuous p := by dsimp [p]; fun_prop
  have hqc : Continuous q := by dsimp [q]; fun_prop
  have hpd : Continuous (fun s : ℝ => -2 * (s : ℂ)) := by fun_prop
  have hqd : Continuous (fun s : ℝ => z * q s) := continuous_const.mul hqc
  have h := intervalIntegral.integral_deriv_mul_eq_sub_of_hasDerivAt (a := -1) (b := 1)
    hpc.continuousOn hqc.continuousOn (fun s _ => hp s) (fun s _ => hq s)
    (hpd.intervalIntegrable _ _) (hqd.intervalIntegrable _ _)
  have hadd := intervalIntegral.integral_add (a := (-1 : ℝ)) (b := 1) (μ := volume)
    (f := fun s => (-2 * (s : ℂ)) * q s) (g := fun s => p s * (z * q s))
    ((hpd.mul hqc).intervalIntegrable _ _) ((hpc.mul hqd).intervalIntegrable _ _)
  rw [hadd] at h
  have hleft : (fun s : ℝ => (-2 * (s : ℂ)) * q s) =
      fun s : ℝ => -2 * ((s : ℂ) * q s) := by funext s; ring
  have hright : (fun s : ℝ => p s * (z * q s)) =
      fun s => z * (p s * q s) := by funext s; ring
  rw [hleft, hright, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h
  have hprof : (∫ s in (-1 : ℝ)..1, (sectionProfile s : ℂ) * q s) =
      ∫ s in (-1 : ℝ)..1, (s : ℂ) * q s := by
    apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
    intro s hs
    simp [sectionProfile, abs_lt.mpr hs]
  change 2 * (∫ s in (-1 : ℝ)..1, (sectionProfile s : ℂ) * q s) = _
  rw [hprof]
  have h₁ : p 1 = 0 := by norm_num [p]
  have h₂ : p (-1) = 0 := by norm_num [p]
  rw [h₁, h₂, zero_mul, zero_mul, sub_self, neg_mul, neg_add_eq_sub] at h
  exact (sub_eq_zero.mp h).symm

/-- Parabolic cross-sectional area of the unit ball. -/
noncomputable def sectionArea (s : ℝ) : ℝ :=
  (ENNReal.ofReal ((1 - s ^ 2) * Real.pi)).toReal

private theorem integral_section_eq_interval (f g : ℝ → ℂ)
    (hin : ∀ s ∈ Set.Ioc (-1 : ℝ) 1, f s = g s)
    (hout : ∀ s ∉ Set.Ioc (-1 : ℝ) 1, f s = 0) :
    (∫ s, f s) = ∫ s in (-1 : ℝ)..1, g s := by
  have he : f = (Set.Ioc (-1 : ℝ) 1).indicator g := by
    funext s
    by_cases hs : s ∈ Set.Ioc (-1 : ℝ) 1
    · rw [Set.indicator_of_mem hs, hin s hs]
    · rw [Set.indicator_of_notMem hs, hout s hs]
  rw [he, integral_indicator measurableSet_Ioc, intervalIntegral.integral_of_le (by norm_num)]

/-- The one-dimensional Fourier transform of the section profile is the
transform of the area times `-i ξ` under the `2π` Fourier convention. -/
theorem fourier_sectionProfile (r : ℝ) :
    𝓕 (fun s : ℝ => (sectionProfile s : ℂ)) r =
      (-Complex.I * (r : ℂ)) * 𝓕 (fun s : ℝ => (sectionArea s : ℂ)) r := by
  let z : ℂ := -2 * Real.pi * r * Complex.I
  let q (s : ℝ) := Complex.exp (z * s)
  have hexp (s : ℝ) :
      Complex.exp ((↑(-2 * Real.pi * inner ℝ s r) : ℂ) * Complex.I) = q s := by
    unfold q z
    congr 1
    rw [Real.inner_apply]
    push_cast
    ring
  have hprof : (∫ s : ℝ, q s * (sectionProfile s : ℂ)) =
      ∫ s in (-1 : ℝ)..1, (sectionProfile s : ℂ) * q s := by
    apply integral_section_eq_interval
    · intro s _
      exact mul_comm _ _
    · intro s hs
      have h : ¬ |s| < 1 := fun h => hs ⟨(abs_lt.mp h).1, (abs_lt.mp h).2.le⟩
      simp [sectionProfile, h]
  have harea : (∫ s : ℝ, q s * (sectionArea s : ℂ)) =
      (Real.pi : ℂ) * ∫ s in (-1 : ℝ)..1, (1 - (s : ℂ) ^ 2) * q s := by
    rw [← intervalIntegral.integral_const_mul]
    apply integral_section_eq_interval
    · intro s hs
      have habs : |s| ≤ 1 := abs_le.mpr ⟨hs.1.le, hs.2⟩
      have hsq : s ^ 2 ≤ 1 := by nlinarith [sq_abs s, abs_nonneg s]
      rw [sectionArea, ENNReal.toReal_ofReal (mul_nonneg (sub_nonneg.mpr hsq) Real.pi_pos.le)]
      push_cast
      ring
    · intro s hs
      have h : 1 ≤ |s| := le_of_not_gt fun h => hs ⟨(abs_lt.mp h).1, (abs_lt.mp h).2.le⟩
      have hsq : 1 ≤ s ^ 2 := by nlinarith [sq_abs s]
      rw [sectionArea, ENNReal.ofReal_eq_zero.mpr (mul_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr hsq) Real.pi_pos.le)]
      simp
  rw [Real.fourier_eq', Real.fourier_eq']
  simp_rw [hexp, smul_eq_mul]
  rw [hprof, harea]
  have h := integral_sectionProfile_exp z
  change 2 * (∫ s in (-1 : ℝ)..1, (sectionProfile s : ℂ) * q s) =
    z * ∫ s in (-1 : ℝ)..1, (1 - (s : ℂ) ^ 2) * q s at h
  apply (mul_left_cancel₀ (show (2 : ℂ) ≠ 0 by norm_num))
  rw [h]
  dsimp [z]
  ring

end LeanSolid.Elastostatics.Eshelby
