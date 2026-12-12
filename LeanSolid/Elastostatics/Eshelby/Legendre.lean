module

public import LeanSolid.Elastostatics.Eshelby.AxisRecurrences
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Legendre integrals for a triaxial ellipsoid

The argument m is the parameter (modulus squared). The amplitude is in radians.
-/

@[expose] public section
namespace LeanSolid.Elastostatics.Eshelby
open MeasureTheory Filter
open scoped Topology

noncomputable def legendreRoot (m θ : ℝ) := Real.sqrt (1 - m * Real.sin θ ^ 2)

/-- Incomplete elliptic integral of the first kind. -/
noncomputable def legendreF (m φ : ℝ) := ∫ θ in (0 : ℝ)..φ, 1 / legendreRoot m θ

/-- Incomplete elliptic integral of the second kind. -/
noncomputable def legendreE (m φ : ℝ) := ∫ θ in (0 : ℝ)..φ, legendreRoot m θ

theorem legendreRoot_pos {m : ℝ} (hm : m < 1) (θ : ℝ) : 0 < legendreRoot m θ := by
  apply Real.sqrt_pos.mpr
  have h : Real.sin θ ^ 2 ≤ 1 := by nlinarith [Real.sin_sq_add_cos_sq θ]
  rcases le_total m 0 with h₀ | h₀
  · nlinarith [mul_nonpos_of_nonpos_of_nonneg h₀ (sq_nonneg (Real.sin θ))]
  linarith [mul_le_mul_of_nonneg_left h h₀]

theorem hasDerivAt_legendreF {m : ℝ} (hm : m < 1) (φ : ℝ) :
    HasDerivAt (legendreF m) (1 / legendreRoot m φ) φ := by
  have hc : Continuous (fun θ => 1 / legendreRoot m θ) :=
    continuous_const.div (by unfold legendreRoot; fun_prop) (fun θ => (legendreRoot_pos hm θ).ne')
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 φ)
    (hc.aestronglyMeasurable (μ := volume)).stronglyMeasurableAtFilter hc.continuousAt

theorem hasDerivAt_legendreE (m φ : ℝ) :
    HasDerivAt (legendreE m) (legendreRoot m φ) φ := by
  have hc : Continuous (legendreRoot m) := by unfold legendreRoot; fun_prop
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 φ)
    (hc.aestronglyMeasurable (μ := volume)).stronglyMeasurableAtFilter hc.continuousAt

noncomputable def confocalRoot (a s : ℝ) := Real.sqrt (a ^ 2 + s)

theorem confocalRoot_pos {a s : ℝ} (ha : 0 < a) (hs : 0 ≤ s) :
    0 < confocalRoot a s := by unfold confocalRoot; positivity

theorem confocalRoot_sq (a : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    confocalRoot a s ^ 2 = a ^ 2 + s := Real.sq_sqrt (by positivity)

theorem hasDerivAt_confocalRoot {a s : ℝ} (ha : 0 < a) (hs : 0 ≤ s) :
    HasDerivAt (confocalRoot a) (1 / (2 * confocalRoot a s)) s :=
  ((hasDerivAt_id' s).const_add (a ^ 2)).sqrt (by positivity)

noncomputable def confocalAngle (c d s : ℝ) := Real.arctan (d / confocalRoot c s)

theorem hasDerivAt_confocalAngle {a c d s : ℝ} (hc : 0 < c) (hs : 0 ≤ s)
    (hd : d ^ 2 = a ^ 2 - c ^ 2) :
    HasDerivAt (confocalAngle c d) (-d / (2 * confocalRoot c s * confocalRoot a s ^ 2)) s := by
  have hp := confocalRoot_pos hc hs
  have ht := ((hasDerivAt_confocalRoot hc hs).inv hp.ne' |>.const_mul d).arctan
  unfold confocalAngle
  simp only [div_eq_mul_inv]
  simp only [Pi.inv_apply] at ht
  convert ht using 1
  rw [show confocalRoot a s ^ 2 = confocalRoot c s ^ 2 + d ^ 2 by
    rw [confocalRoot_sq a hs, confocalRoot_sq c hs, hd]; ring]
  field_simp

theorem legendreRoot_confocal {a b c d m s : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hs : 0 ≤ s) (hd : d ^ 2 = a ^ 2 - c ^ 2)
    (hm : m * d ^ 2 = a ^ 2 - b ^ 2) :
    legendreRoot m (confocalAngle c d s) = confocalRoot b s / confocalRoot a s := by
  have hp := confocalRoot_pos hc hs
  have hq := confocalRoot_pos ha hs
  have ht := confocalRoot_pos hb hs
  have he : 1 + (d / confocalRoot c s) ^ 2 =
      confocalRoot a s ^ 2 / confocalRoot c s ^ 2 := by
    field_simp
    rw [confocalRoot_sq a hs, confocalRoot_sq c hs, hd]
    ring
  unfold legendreRoot confocalAngle
  rw [Real.sin_arctan, div_pow, Real.sq_sqrt (by positivity), he]
  rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity)]
  field_simp
  nlinarith [confocalRoot_sq a hs, confocalRoot_sq b hs]

theorem tendsto_confocalAngle (c d : ℝ) :
    Tendsto (confocalAngle c d) atTop (𝓝 0) := by
  have ht : Tendsto (confocalRoot c) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_left _ _ tendsto_id)
  have hh := (Real.continuous_arctan.tendsto 0).comp (ht.const_div_atTop d)
  rw [Real.arctan_zero] at hh
  exact hh


theorem hasDerivAt_confocalF {a b c d m s : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hs : 0 ≤ s) (hd : d ^ 2 = a ^ 2 - c ^ 2)
    (hm : m * d ^ 2 = a ^ 2 - b ^ 2) (hlt : m < 1) (hn : d ≠ 0) :
    HasDerivAt (fun x => legendreF m (confocalAngle c d x) / d)
      (-1 / (2 * confocalRoot a s * confocalRoot b s * confocalRoot c s)) s := by
  have h := ((hasDerivAt_legendreF hlt _).comp s (hasDerivAt_confocalAngle hc hs hd)).div_const d
  simp only [Function.comp_apply, legendreRoot_confocal ha hb hc hs hd hm] at h
  have hp := confocalRoot_pos ha hs
  have hq := confocalRoot_pos hb hs
  have hr := confocalRoot_pos hc hs
  convert h using 1
  field_simp

theorem hasDerivAt_confocalE {a b c d m s : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hs : 0 ≤ s) (hd : d ^ 2 = a ^ 2 - c ^ 2)
    (hm : m * d ^ 2 = a ^ 2 - b ^ 2) (hn : d ≠ 0) :
    HasDerivAt (fun x => legendreE m (confocalAngle c d x) / d)
      (-confocalRoot b s ^ 2 / (2 * confocalRoot a s * confocalRoot b s *
        confocalRoot c s * confocalRoot a s ^ 2)) s := by
  have h := ((hasDerivAt_legendreE m _).comp s (hasDerivAt_confocalAngle hc hs hd)).div_const d
  simp only [Function.comp_apply, legendreRoot_confocal ha hb hc hs hd hm] at h
  have hp := confocalRoot_pos ha hs
  have hq := confocalRoot_pos hb hs
  have hr := confocalRoot_pos hc hs
  convert h using 1
  field_simp


theorem hasDerivAt_confocalBoundary {a b c s : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hs : 0 ≤ s) :
    HasDerivAt (fun x => confocalRoot b x / (confocalRoot a x * confocalRoot c x))
      ((1 - confocalRoot b s ^ 2 / confocalRoot a s ^ 2 -
        confocalRoot b s ^ 2 / confocalRoot c s ^ 2) /
        (2 * confocalRoot a s * confocalRoot b s * confocalRoot c s)) s := by
  have hp := confocalRoot_pos ha hs
  have hq := confocalRoot_pos hb hs
  have hr := confocalRoot_pos hc hs
  have h := (hasDerivAt_confocalRoot hb hs).div
    ((hasDerivAt_confocalRoot ha hs).mul (hasDerivAt_confocalRoot hc hs)) (mul_ne_zero hp.ne' hr.ne')
  simp only [Pi.mul_apply] at h
  convert h using 1

  field_simp
  ring


end LeanSolid.Elastostatics.Eshelby
