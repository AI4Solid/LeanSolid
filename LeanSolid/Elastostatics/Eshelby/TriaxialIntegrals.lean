module

public import LeanSolid.Elastostatics.Eshelby.Legendre
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Triaxial principal integrals in Legendre form -/

@[expose] public section
namespace LeanSolid.Elastostatics.Eshelby
open MeasureTheory Filter
open scoped Topology

private theorem boundary_limit {a b c : ℝ} (hb : 0 < b) (hba : b < a) (hc : 0 < c) :
    Tendsto (fun s => confocalRoot b s / (confocalRoot a s * confocalRoot c s))
      atTop (𝓝 0) := by
  have ht : Tendsto (confocalRoot c) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_left _ _ tendsto_id)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (ht.const_div_atTop 1) ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
    unfold confocalRoot
    positivity
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
  have ha := confocalRoot_pos (hb.trans hba) hs
  have hp := confocalRoot_pos hc hs
  rw [div_mul_eq_div_div]
  exact div_le_div_of_nonneg_right ((div_le_one ha).mpr
    (Real.sqrt_le_sqrt (by nlinarith))) hp.le

private theorem recover_weight (e : Ellipsoid) (i : Fin 3) (g : ℝ → ℝ)
    (hd : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivAt g (-(axisDensity e i s)) s)
    (ht : Tendsto g atTop (𝓝 0)) : axisWeight e i = g 0 := by
  have he := integral_Ioi_of_hasDerivAt_of_tendsto' hd (axisDensity_integrable e i).neg ht
  rw [integral_neg, axisDensity_integral, zero_sub] at he
  exact neg_injective he

private theorem axisDensity_eq (e : Ellipsoid) (i : Fin 3) {s : ℝ} (hs : 0 ≤ s) :
    axisDensity e i s = e.semiaxis 0 * e.semiaxis 1 * e.semiaxis 2 /
      (2 * confocalRoot (e.semiaxis 0) s * confocalRoot (e.semiaxis 1) s *
        confocalRoot (e.semiaxis 2) s * confocalRoot (e.semiaxis i) s ^ 2) := by
  rw [confocalRoot_sq _ hs]
  simp only [axisDensity, semiaxisDelta, Fin.prod_univ_three, confocalRoot, div_eq_mul_inv,
    mul_inv_rev]
  ring

private theorem long_algebra {A B C k p : ℝ} (ha : 0 < A) (hb : 0 < B) (hc : 0 < C)
    (hk : 0 < k) (he : A ^ 2 - B ^ 2 = k) :
    p / k * (-1 / (2 * A * B * C) - -B ^ 2 / (2 * A * B * C * A ^ 2)) =
    -(p / (2 * A * B * C * A ^ 2)) := by
  field_simp
  rw [← he]
  ring

private theorem short_algebra {A B C k p : ℝ} (ha : 0 < A) (hb : 0 < B) (hc : 0 < C)
    (hk : 0 < k) (he : B ^ 2 - C ^ 2 = k) :
    p / k * ((1 - B ^ 2 / A ^ 2 - B ^ 2 / C ^ 2) / (2 * A * B * C) -
      -B ^ 2 / (2 * A * B * C * A ^ 2)) = -(p / (2 * A * B * C * C ^ 2)) := by
  field_simp
  rw [← he]
  ring

/-- Equation (3.9) with the three solid-angle integrals divided by 4π.
The middle weight follows from their sum. -/
theorem axisWeight_triaxial (e : Ellipsoid)
    (hba : e.semiaxis 1 < e.semiaxis 0) (hcb : e.semiaxis 2 < e.semiaxis 1) :
    let a := e.semiaxis 0
    let b := e.semiaxis 1
    let c := e.semiaxis 2
    let d := Real.sqrt (a ^ 2 - c ^ 2)
    let m := (a ^ 2 - b ^ 2) / (a ^ 2 - c ^ 2)
    let φ := Real.arctan (d / c)
    axisWeight e 0 = a * b * c / (a ^ 2 - b ^ 2) *
      (legendreF m φ / d - legendreE m φ / d) ∧
    axisWeight e 2 = a * b * c / (b ^ 2 - c ^ 2) *
      (b / (a * c) - legendreE m φ / d) ∧
    axisWeight e 1 = 1 - axisWeight e 0 - axisWeight e 2 := by
  intro a b c d m φ
  have ha : 0 < a := e.semiaxis_pos 0
  have hb : 0 < b := e.semiaxis_pos 1
  have hc : 0 < c := e.semiaxis_pos 2
  change b < a at hba
  change c < b at hcb
  have hab : 0 < a ^ 2 - b ^ 2 := by nlinarith
  have hbc : 0 < b ^ 2 - c ^ 2 := by nlinarith
  have hac : 0 < a ^ 2 - c ^ 2 := by linarith
  have hd : d ^ 2 = a ^ 2 - c ^ 2 := Real.sq_sqrt hac.le
  have hn : d ≠ 0 := (Real.sqrt_pos.mpr hac).ne'
  have hm : m * d ^ 2 = a ^ 2 - b ^ 2 := by rw [hd]; exact div_mul_cancel₀ _ hac.ne'
  have hl : m < 1 := (div_lt_one hac).mpr (by linarith)
  let F := fun s => legendreF m (confocalAngle c d s) / d
  let E := fun s => legendreE m (confocalAngle c d s) / d
  let B := fun s => confocalRoot b s / (confocalRoot a s * confocalRoot c s)
  have hφ : confocalAngle c d 0 = φ := by simp [confocalAngle, confocalRoot, Real.sqrt_sq hc.le, φ]
  have ht := tendsto_confocalAngle c d
  have hF : Tendsto F atTop (𝓝 0) := by
    have hf := (((hasDerivAt_legendreF hl 0).continuousAt.tendsto).comp ht).div_const d
    rw [show legendreF m 0 = 0 by simp [legendreF], zero_div] at hf
    exact hf
  have hE : Tendsto E atTop (𝓝 0) := by
    have hf := (((hasDerivAt_legendreE m 0).continuousAt.tendsto).comp ht).div_const d
    rw [show legendreE m 0 = 0 by simp [legendreE], zero_div] at hf
    exact hf
  refine ⟨?_, ?_, ?_⟩
  · let K := a * b * c / (a ^ 2 - b ^ 2)
    have ht₀ := (hF.sub hE).const_mul K
    rw [sub_zero, mul_zero] at ht₀
    rw [← hφ]
    apply recover_weight e 0 (fun s => K * (F s - E s)) _ ht₀
    intro s hs
    rw [axisDensity_eq e 0 hs, ← long_algebra (confocalRoot_pos ha hs)
      (confocalRoot_pos hb hs) (confocalRoot_pos hc hs) hab (by
        rw [confocalRoot_sq _ hs, confocalRoot_sq _ hs]; ring)]
    exact ((hasDerivAt_confocalF ha hb hc hs hd hm hl hn).sub
      (hasDerivAt_confocalE ha hb hc hs hd hm hn)).const_mul K
  · let K := a * b * c / (b ^ 2 - c ^ 2)
    have ht₂ := ((boundary_limit hb hba hc).sub hE).const_mul K
    rw [sub_zero, mul_zero] at ht₂
    have hB : B 0 = b / (a * c) := by
      simp [B, confocalRoot, Real.sqrt_sq ha.le, Real.sqrt_sq hb.le, Real.sqrt_sq hc.le]
    rw [← hφ, ← hB]
    apply recover_weight e 2 (fun s => K * (B s - E s)) _ ht₂
    intro s hs
    rw [axisDensity_eq e 2 hs, ← short_algebra (confocalRoot_pos ha hs)
      (confocalRoot_pos hb hs) (confocalRoot_pos hc hs) hbc (by
        rw [confocalRoot_sq _ hs, confocalRoot_sq _ hs]; ring)]
    exact ((hasDerivAt_confocalBoundary ha hb hc hs).sub
      (hasDerivAt_confocalE ha hb hc hs hd hm hn)).const_mul K
  · have h := sum_axisWeight e
    rw [Fin.sum_univ_three] at h
    linarith


end LeanSolid.Elastostatics.Eshelby
