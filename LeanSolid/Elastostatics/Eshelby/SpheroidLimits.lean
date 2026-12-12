module

public import LeanSolid.Elastostatics.Eshelby.Spheroid
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Thin and slender limits of the spheroidal axial integrals -/

@[expose] public section
namespace LeanSolid.Elastostatics.Eshelby
open Filter
open scoped Topology

private noncomputable def thinWeight (r : ℝ) :=
  let d := Real.sqrt (1 - r ^ 2)
  (1 - r * Real.arctan (d * (1 / r)) / d) / (1 - r ^ 2)

private noncomputable def slenderWeight (x : ℝ) :=
  (1 + x) / x ^ 2 * (((1 - x) * Real.log (1 + x) -
    (1 - x) * Real.log (1 - x)) / (2 * x) - (1 - x))

private theorem slenderWeight_cont : ContinuousAt slenderWeight 1 := by
  have h : Continuous (fun x : ℝ => (1 - x) * Real.log (1 - x)) :=
    Real.continuous_mul_log.comp (continuous_const.sub continuous_id)
  have hh := h.continuousAt (x := 1)
  unfold slenderWeight
  fun_prop (disch := norm_num)

private theorem shape_sqrt {a c : ℝ} (ha : 0 < a) :
    Real.sqrt (1 - (c / a) ^ 2) = Real.sqrt (a ^ 2 - c ^ 2) / a := by
  rw [show 1 - (c / a) ^ 2 = (a ^ 2 - c ^ 2) / a ^ 2 by field_simp,
    Real.sqrt_div' _ (sq_nonneg a), Real.sqrt_sq ha.le]

private theorem oblate_ratio {a c : ℝ} (hc : 0 < c) (h : c < a) :
    let d := Real.sqrt (a ^ 2 - c ^ 2)
    a ^ 2 * c / (a ^ 2 - c ^ 2) * (1 / c - Real.arctan (d * (1 / c)) / d) =
      thinWeight (c / a) := by
  have ha := hc.trans h
  have hp : 0 < a ^ 2 - c ^ 2 := by nlinarith
  have hq : 0 < 1 - (c / a) ^ 2 := by
    nlinarith [div_lt_one ha |>.mpr h, div_pos hc ha]
  simp only [thinWeight, shape_sqrt ha]
  rw [show Real.sqrt (a ^ 2 - c ^ 2) / a * (1 / (c / a)) =
    Real.sqrt (a ^ 2 - c ^ 2) * (1 / c) by field_simp]
  field_simp

private theorem prolate_ratio {a c : ℝ} (ha : 0 < a) (h : a < c) :
    let d := Real.sqrt (c ^ 2 - a ^ 2)
    a ^ 2 * c / (a ^ 2 - c ^ 2) * (1 / c - (Real.log (1 + d * (1 / c)) -
      Real.log (1 - d * (1 / c))) / (2 * d)) =
      slenderWeight (Real.sqrt (1 - (a / c) ^ 2)) := by
  have hc := ha.trans h
  have hp : 0 < c ^ 2 - a ^ 2 := by nlinarith
  let d := Real.sqrt (c ^ 2 - a ^ 2)
  have hd : 0 < d := Real.sqrt_pos.mpr hp
  have he : a ^ 2 - c ^ 2 = -(d ^ 2) := by rw [show d ^ 2 = _ from Real.sq_sqrt hp.le]; ring
  simp only [slenderWeight, shape_sqrt hc, mul_one_div]
  rw [he]
  have he' : a ^ 2 = c ^ 2 - d ^ 2 := by linarith
  change a ^ 2 * c / -(d ^ 2) * _ = _
  nth_rw 1 [he']
  field_simp
  ring

private theorem thinWeight_limit : Tendsto thinWeight (𝓝[>] 0) (𝓝 1) := by
  have hr : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hd := (tendsto_const_nhds (x := (1 : ℝ))).sub (hr.pow 2)
  have hs := hd.sqrt
  norm_num at hd hs
  have ht := (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp
    (hs.pos_mul_atTop zero_lt_one (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)))
  have hh := ((tendsto_const_nhds (x := (1 : ℝ))).sub
    ((hr.mul ht).div hs one_ne_zero)).div hd one_ne_zero
  norm_num at hh
  apply hh.congr'
  exact Eventually.of_forall fun r => by simp [thinWeight, one_div]

variable {ι : Type*} {l : Filter ι}

/-- In the thin disk limit the full normalized weight lies on the polar axis. -/
theorem tendsto_axisWeight_oblate (e : ι → Ellipsoid)
    (h : ∀ᶠ n in l, (e n).semiaxis 0 = (e n).semiaxis 1)
    (hr : Tendsto (fun n => (e n).semiaxis 2 / (e n).semiaxis 0) l (𝓝 0)) :
    Tendsto (fun n => axisWeight (e n) 2) l (𝓝 1) := by
  have ht := tendsto_nhdsWithin_iff.mpr ⟨hr, Eventually.of_forall fun n =>
    (show (e n).semiaxis 2 / (e n).semiaxis 0 ∈ Set.Ioi 0 from
      div_pos ((e n).semiaxis_pos 2) ((e n).semiaxis_pos 0))⟩
  apply (thinWeight_limit.comp ht).congr'
  filter_upwards [h, hr.eventually (gt_mem_nhds zero_lt_one)] with n hn hh
  have ho := (div_lt_one ((e n).semiaxis_pos 0)).mp hh
  exact ((axisWeight_oblate (e n) hn ho).trans (oblate_ratio ((e n).semiaxis_pos 2) ho)).symm


/-- In the needle limit the polar weight vanishes. -/
theorem tendsto_axisWeight_prolate (e : ι → Ellipsoid)
    (h : ∀ᶠ n in l, (e n).semiaxis 0 = (e n).semiaxis 1)
    (hr : Tendsto (fun n => (e n).semiaxis 0 / (e n).semiaxis 2) l (𝓝 0)) :
    Tendsto (fun n => axisWeight (e n) 2) l (𝓝 0) := by
  have hs := ((tendsto_const_nhds (x := (1 : ℝ))).sub (hr.pow 2)).sqrt
  norm_num at hs
  have ht := slenderWeight_cont.tendsto.comp hs
  rw [show slenderWeight 1 = 0 by simp [slenderWeight]] at ht
  apply ht.congr'
  filter_upwards [h, hr.eventually (gt_mem_nhds zero_lt_one)] with n hn hh
  have ho := (div_lt_one ((e n).semiaxis_pos 2)).mp hh
  exact ((axisWeight_prolate (e n) hn ho).trans (prolate_ratio ((e n).semiaxis_pos 0) ho)).symm

/-- Equatorial limits follow from the normalization, for either aspect-ratio regime. -/
theorem tendsto_axisWeight_equatorial (e : ι → Ellipsoid)
    (h : ∀ᶠ n in l, (e n).semiaxis 0 = (e n).semiaxis 1)
    {w : ℝ} (hw : Tendsto (fun n => axisWeight (e n) 2) l (𝓝 w)) :
    Tendsto (fun n => axisWeight (e n) 0) l (𝓝 ((1 - w) / 2)) ∧
    Tendsto (fun n => axisWeight (e n) 1) l (𝓝 ((1 - w) / 2)) := by
  have ht := ((tendsto_const_nhds (x := (1 : ℝ))).sub hw).div_const 2
  constructor
  · exact ht.congr' (h.mono fun n hn => (axisWeight_equatorial (e n) hn).1.symm)
  · exact ht.congr' (h.mono fun n hn => by
      obtain ⟨h₀, h₁⟩ := axisWeight_equatorial (e n) hn
      exact (h₁.trans h₀).symm)


private theorem thinWeight_firstOrder :
    Tendsto (fun r => (1 - thinWeight r) / r) (𝓝[>] 0) (𝓝 (Real.pi / 2)) := by
  have hr : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hd := (tendsto_const_nhds (x := (1 : ℝ))).sub (hr.pow 2)
  have hs := hd.sqrt
  norm_num at hd hs
  have ht := (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp
    (hs.pos_mul_atTop zero_lt_one (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)))
  have hh := (((ht.div hs one_ne_zero).sub hr).div hd one_ne_zero)
  norm_num at hh
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin, hr.eventually (gt_mem_nhds zero_lt_one)] with r h₀ h₁
  change 0 < r at h₀
  change r < 1 at h₁
  have hp : 0 < 1 - r ^ 2 := by nlinarith
  simp only [thinWeight, Pi.div_apply, one_div]
  field_simp
  ring

/-- The axial weight deficit divided by thickness ratio tends to π/2. -/
theorem tendsto_oblate_deficit_div_ratio (e : ι → Ellipsoid)
    (h : ∀ᶠ n in l, (e n).semiaxis 0 = (e n).semiaxis 1)
    (hr : Tendsto (fun n => (e n).semiaxis 2 / (e n).semiaxis 0) l (𝓝 0)) :
    Tendsto (fun n => (1 - axisWeight (e n) 2) /
      ((e n).semiaxis 2 / (e n).semiaxis 0)) l (𝓝 (Real.pi / 2)) := by
  have ht := tendsto_nhdsWithin_iff.mpr ⟨hr, Eventually.of_forall fun n =>
    (show (e n).semiaxis 2 / (e n).semiaxis 0 ∈ Set.Ioi 0 from
      div_pos ((e n).semiaxis_pos 2) ((e n).semiaxis_pos 0))⟩
  apply (thinWeight_firstOrder.comp ht).congr'
  filter_upwards [h, hr.eventually (gt_mem_nhds zero_lt_one)] with n hn hh
  have ho := (div_lt_one ((e n).semiaxis_pos 0)).mp hh
  rw [(axisWeight_oblate (e n) hn ho).trans (oblate_ratio ((e n).semiaxis_pos 2) ho)]
  rfl

end LeanSolid.Elastostatics.Eshelby
