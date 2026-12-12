module

public import LeanSolid.Elastostatics.Eshelby.AxisRecurrences
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Closed axial integrals for spheroidal inclusions -/

@[expose] public section
namespace LeanSolid.Elastostatics.Eshelby
open MeasureTheory Filter
open scoped Topology

private noncomputable def radiusInv (c s : ℝ) := 1 / Real.sqrt (c ^ 2 + s)

private theorem radiusInv_deriv {c s : ℝ} (hc : 0 < c) (hs : 0 ≤ s) :
    HasDerivAt (radiusInv c) (-(1 / (2 * Real.sqrt (c ^ 2 + s) ^ 3))) s := by
  have h := (((hasDerivAt_id' s).const_add (c ^ 2)).sqrt (by positivity)).inv (by positivity)
  unfold radiusInv
  simp only [one_div]
  convert h using 1
  field_simp


private theorem radiusInv_limit (c : ℝ) : Tendsto (radiusInv c) atTop (𝓝 0) := by
  unfold radiusInv
  simp only [one_div]
  exact (Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_left _ _ tendsto_id)).inv_tendsto_atTop

private theorem spheroid_density (e : Ellipsoid) (h : e.semiaxis 0 = e.semiaxis 1)
    {s : ℝ} (hs : 0 ≤ s) :
    axisDensity e 2 s = e.semiaxis 0 ^ 2 * e.semiaxis 2 /
      ((e.semiaxis 0 ^ 2 + s) * (2 * Real.sqrt (e.semiaxis 2 ^ 2 + s) ^ 3)) := by
  simp only [axisDensity, semiaxisDelta, Fin.prod_univ_three, ← h, ← sq,
    Real.sq_sqrt (by positivity : 0 ≤ e.semiaxis 0 ^ 2 + s)]
  rw [pow_succ (Real.sqrt _) 2, Real.sq_sqrt (by positivity)]
  have h₀ := e.semiaxis_pos 0
  have h₂ := e.semiaxis_pos 2
  field_simp

private theorem primitive_factor {a c s : ℝ} (ha : 0 < a) (hc : 0 < c) (hs : 0 ≤ s)
    (hn : a ^ 2 - c ^ 2 ≠ 0) :
    a ^ 2 * c / (a ^ 2 - c ^ 2) *
      ((1 / (1 + (a ^ 2 - c ^ 2) * radiusInv c s ^ 2)) *
        (-(1 / (2 * Real.sqrt (c ^ 2 + s) ^ 3))) - (-(1 / (2 * Real.sqrt (c ^ 2 + s) ^ 3)))) =
      a ^ 2 * c / ((a ^ 2 + s) * (2 * Real.sqrt (c ^ 2 + s) ^ 3)) := by
  have he : 1 + (a ^ 2 - c ^ 2) * radiusInv c s ^ 2 = (a ^ 2 + s) / (c ^ 2 + s) := by
    rw [radiusInv, div_pow, Real.sq_sqrt (by positivity)]
    field_simp
    ring
  rw [he]
  field_simp
  ring

private theorem spheroid_primitive (e : Ellipsoid) (h : e.semiaxis 0 = e.semiaxis 1)
    (hn : e.semiaxis 0 ^ 2 - e.semiaxis 2 ^ 2 ≠ 0) (F : ℝ → ℝ) (hz : F 0 = 0)
    (hd : ∀ t ∈ Set.Icc 0 (1 / e.semiaxis 2), HasDerivAt F
      (1 / (1 + (e.semiaxis 0 ^ 2 - e.semiaxis 2 ^ 2) * t ^ 2)) t) :
    axisWeight e 2 = e.semiaxis 0 ^ 2 * e.semiaxis 2 / (e.semiaxis 0 ^ 2 - e.semiaxis 2 ^ 2) *
      (1 / e.semiaxis 2 - F (1 / e.semiaxis 2)) := by
  let a := e.semiaxis 0
  let c := e.semiaxis 2
  have ha : 0 < a := e.semiaxis_pos 0
  have hc : 0 < c := e.semiaxis_pos 2
  let K := a ^ 2 * c / (a ^ 2 - c ^ 2)
  let g := fun s => K * (F (radiusInv c s) - radiusInv c s)
  have h0 := (hd 0 ⟨le_rfl, by change 0 ≤ 1 / c; positivity⟩).continuousAt
  have ht : Tendsto g atTop (𝓝 0) := by
    have hh := tendsto_const_nhds (x := K) |>.mul ((h0.tendsto.comp
      (radiusInv_limit c)).sub (radiusInv_limit c))
    simpa only [g, Function.comp_apply, hz, sub_zero, mul_zero] using hh
  have hg (s : ℝ) (hs : s ∈ Set.Ici (0 : ℝ)) : HasDerivAt g (axisDensity e 2 s) s := by
    change 0 ≤ s at hs
    have hr : radiusInv c s ∈ Set.Icc 0 (1 / e.semiaxis 2) := by
      unfold radiusInv
      refine ⟨by positivity, one_div_le_one_div_of_le hc ?_⟩
      exact (Real.le_sqrt hc.le (by positivity)).mpr (by linarith)
    rw [spheroid_density e h hs, ← primitive_factor ha hc hs hn]
    exact (((hd _ hr).comp s (radiusInv_deriv hc hs)).sub (radiusInv_deriv hc hs)).const_mul K
  have hp (s : ℝ) (hs : s ∈ Set.Ioi (0 : ℝ)) : 0 ≤ axisDensity e 2 s := by
    rw [spheroid_density e h (le_of_lt hs)]
    change 0 < s at hs
    change 0 ≤ a ^ 2 * c / ((a ^ 2 + s) * (2 * Real.sqrt (c ^ 2 + s) ^ 3))
    positivity
  rw [axisWeight_integral]
  change (∫ s in Set.Ioi (0 : ℝ), axisDensity e 2 s) = K * (1 / c - F (1 / c))
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hg hp ht]
  simp only [g, radiusInv, add_zero, Real.sqrt_sq hc.le]
  ring


/-- Axial weight for an oblate spheroid with polar axis 2. -/
theorem axisWeight_oblate (e : Ellipsoid) (h : e.semiaxis 0 = e.semiaxis 1)
    (ho : e.semiaxis 2 < e.semiaxis 0) :
    let d := Real.sqrt (e.semiaxis 0 ^ 2 - e.semiaxis 2 ^ 2)
    axisWeight e 2 = e.semiaxis 0 ^ 2 * e.semiaxis 2 / (e.semiaxis 0 ^ 2 - e.semiaxis 2 ^ 2) *
      (1 / e.semiaxis 2 - Real.arctan (d * (1 / e.semiaxis 2)) / d) := by
  have hp : 0 < e.semiaxis 0 ^ 2 - e.semiaxis 2 ^ 2 := by nlinarith [e.semiaxis_pos 2]
  let d := Real.sqrt (e.semiaxis 0 ^ 2 - e.semiaxis 2 ^ 2)
  have hd : 0 < d := Real.sqrt_pos.mpr hp
  apply spheroid_primitive e h hp.ne' (fun t => Real.arctan (d * t) / d) (by simp)
  intro t _
  have he : d ^ 2 = e.semiaxis 0 ^ 2 - e.semiaxis 2 ^ 2 := Real.sq_sqrt hp.le
  convert (((hasDerivAt_id' t).const_mul d).arctan.div_const d) using 1
  rw [mul_pow, he]
  field_simp

private theorem logPrimitive_deriv {d t : ℝ} (hd : 0 < d) (ht : 0 ≤ t) (hlt : d * t < 1) :
    HasDerivAt (fun x => (Real.log (1 + d * x) - Real.log (1 - d * x)) / (2 * d))
      (1 / (1 - d ^ 2 * t ^ 2)) t := by
  have hp : 0 < 1 - d * t := sub_pos.mpr hlt
  have hm := (hasDerivAt_id' t).const_mul d
  have h₁ := (hm.const_add 1).log (by positivity)
  have h₂ := ((hasDerivAt_const t (1 : ℝ)).sub hm).log hp.ne'
  convert (h₁.sub h₂).div_const (2 * d) using 1
  simp only [Pi.sub_apply]
  have he : 1 - d ^ 2 * t ^ 2 = (1 + d * t) * (1 - d * t) := by ring
  rw [he]
  field_simp
  ring


/-- Axial weight for a prolate spheroid with polar axis 2. -/
theorem axisWeight_prolate (e : Ellipsoid) (h : e.semiaxis 0 = e.semiaxis 1)
    (ho : e.semiaxis 0 < e.semiaxis 2) :
    let d := Real.sqrt (e.semiaxis 2 ^ 2 - e.semiaxis 0 ^ 2)
    axisWeight e 2 = e.semiaxis 0 ^ 2 * e.semiaxis 2 / (e.semiaxis 0 ^ 2 - e.semiaxis 2 ^ 2) *
      (1 / e.semiaxis 2 - (Real.log (1 + d * (1 / e.semiaxis 2)) -
        Real.log (1 - d * (1 / e.semiaxis 2))) / (2 * d)) := by
  have hp : 0 < e.semiaxis 2 ^ 2 - e.semiaxis 0 ^ 2 := by nlinarith [e.semiaxis_pos 0]
  let d := Real.sqrt (e.semiaxis 2 ^ 2 - e.semiaxis 0 ^ 2)
  have hd : 0 < d := Real.sqrt_pos.mpr hp
  apply spheroid_primitive e h (by linarith)
    (fun t => (Real.log (1 + d * t) - Real.log (1 - d * t)) / (2 * d)) (by simp)
  intro t ht
  have he : d ^ 2 = e.semiaxis 2 ^ 2 - e.semiaxis 0 ^ 2 := Real.sq_sqrt hp.le
  have hlt : d * t < 1 := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ht.2 hd.le) ?_
    rw [← mul_div_assoc, mul_one, div_lt_one (e.semiaxis_pos 2)]
    nlinarith [e.semiaxis_pos 2, sq_pos_of_pos (e.semiaxis_pos 0)]
  rw [show 1 + (e.semiaxis 0 ^ 2 - e.semiaxis 2 ^ 2) * t ^ 2 =
    1 - d ^ 2 * t ^ 2 by rw [he]; ring]
  exact logPrimitive_deriv hd ht.1 hlt

/-- Both equatorial weights are determined by the polar weight. -/
theorem axisWeight_equatorial (e : Ellipsoid) (h : e.semiaxis 0 = e.semiaxis 1) :
    axisWeight e 0 = (1 - axisWeight e 2) / 2 ∧ axisWeight e 1 = axisWeight e 0 := by
  have he : axisWeight e 1 = axisWeight e 0 := by
    rw [axisWeight_integral, axisWeight_integral, h]
  have hs := sum_axisWeight e
  rw [Fin.sum_univ_three, he] at hs
  exact ⟨by linarith, he⟩


end LeanSolid.Elastostatics.Eshelby
