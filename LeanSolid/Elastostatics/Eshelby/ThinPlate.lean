module

public import LeanSolid.Elastostatics.Eshelby.Accommodation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! # Thin triaxial ellipsoids with unrestricted in-plane aspect ratio -/

@[expose] public section
namespace LeanSolid.Elastostatics.Eshelby
open MeasureTheory Filter
open scoped Topology

private theorem radial_mono {a b s : ℝ} (ha : 0 < a) (hab : a ≤ b) (hs : 0 < s) :
    a / Real.sqrt (a ^ 2 + s) ≤ b / Real.sqrt (b ^ 2 + s) := by
  have hb := ha.trans_le hab
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha.le hab 2) hs.le]

/-- Enlarging the transverse axes with the selected semiaxis fixed can only
increase its normalized weight. -/
theorem axisWeight_mono_transverse (e f : Ellipsoid) (i : Fin 3)
    (hi : e.semiaxis i = f.semiaxis i) (h : ∀ j, e.semiaxis j ≤ f.semiaxis j) :
    axisWeight e i ≤ axisWeight f i := by
  rw [← axisDensity_integral, ← axisDensity_integral]
  apply integral_mono_ae (axisDensity_integrable e i) (axisDensity_integrable f i)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  change 0 < s at hs
  unfold axisDensity semiaxisDelta
  rw [hi, ← Finset.prod_div_distrib, ← Finset.prod_div_distrib]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact Finset.prod_le_prod₀ (fun j _ => div_nonneg (e.semiaxis_pos j).le (Real.sqrt_nonneg _))
    (fun j _ => radial_mono (e.semiaxis_pos j) (h j) hs)

private noncomputable def innerDisk (e : Ellipsoid) : Ellipsoid where
  center := e.center
  semiaxis i := if i = 2 then e.semiaxis 2 else min (e.semiaxis 0) (e.semiaxis 1)
  semiaxis_pos i := by
    split
    · exact e.semiaxis_pos 2
    exact lt_min (e.semiaxis_pos 0) (e.semiaxis_pos 1)

private theorem innerDisk_le (e : Ellipsoid) :
    axisWeight (innerDisk e) 2 ≤ axisWeight e 2 := by
  apply axisWeight_mono_transverse (innerDisk e) e 2 rfl
  intro j
  fin_cases j <;> simp [innerDisk]

private theorem weight_bounds (e : Ellipsoid) :
    0 ≤ axisWeight e 0 ∧ 0 ≤ axisWeight e 1 ∧
    axisWeight e 0 + axisWeight e 1 + axisWeight e 2 = 1 := by
  refine ⟨(axisPairWeight_nonneg e 0 0).trans (axisPairWeight_le e 0 0),
    (axisPairWeight_nonneg e 1 1).trans (axisPairWeight_le e 1 1), ?_⟩
  simpa only [Fin.sum_univ_three, add_assoc] using sum_axisWeight e

variable {ι : Type*} {l : Filter ι}

/-- Only the two thickness ratios must vanish. -/
theorem tendsto_axisWeight_thinPlate (e : ι → Ellipsoid)
    (hx : Tendsto (fun n => (e n).semiaxis 2 / (e n).semiaxis 0) l (𝓝 0))
    (hy : Tendsto (fun n => (e n).semiaxis 2 / (e n).semiaxis 1) l (𝓝 0)) :
    Tendsto (fun n => axisWeight (e n) 0) l (𝓝 0) ∧
    Tendsto (fun n => axisWeight (e n) 1) l (𝓝 0) ∧
    Tendsto (fun n => axisWeight (e n) 2) l (𝓝 1) := by
  have hr : Tendsto (fun n => (innerDisk (e n)).semiaxis 2 /
      (innerDisk (e n)).semiaxis 0) l (𝓝 0) := by
    have hm := hx.max hy
    rw [max_self] at hm
    apply hm.congr'
    refine Eventually.of_forall fun n => ?_
    have hp := ((e n).semiaxis_pos 2).le
    rcases le_total ((e n).semiaxis 0) ((e n).semiaxis 1) with h | h
    · exact (max_eq_left (div_le_div_of_nonneg_left hp ((e n).semiaxis_pos 0) h)).trans
        (by simp [innerDisk, min_eq_left h])
    · exact (max_eq_right (div_le_div_of_nonneg_left hp ((e n).semiaxis_pos 1) h)).trans
        (by simp [innerDisk, min_eq_right h])
  have hd := tendsto_axisWeight_oblate (fun n => innerDisk (e n))
    (Eventually.of_forall fun _ => rfl) hr
  have hz : Tendsto (fun n => axisWeight (e n) 2) l (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hd tendsto_const_nhds
      (fun n => innerDisk_le (e n)) (fun n => by linarith [weight_bounds (e n)])
  have ht := (tendsto_const_nhds (x := (1 : ℝ))).sub hz
  rw [sub_self] at ht
  refine ⟨?_, ?_, hz⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun n => (weight_bounds (e n)).1) (fun n => by linarith [weight_bounds (e n)])
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun n => (weight_bounds (e n)).2.1) (fun n => by linarith [weight_bounds (e n)])

/-- Accommodation for both transverse shears and the in-plane shear. -/
theorem tendsto_shearAccommodation_thinPlate (e : ι → Ellipsoid) (lam mu : ℝ)
    (hx : Tendsto (fun n => (e n).semiaxis 2 / (e n).semiaxis 0) l (𝓝 0))
    (hy : Tendsto (fun n => (e n).semiaxis 2 / (e n).semiaxis 1) l (𝓝 0)) :
    Tendsto (fun n => shearAccommodation (e n) lam mu 0 2) l (𝓝 0) ∧
    Tendsto (fun n => shearAccommodation (e n) lam mu 1 2) l (𝓝 0) ∧
    Tendsto (fun n => shearAccommodation (e n) lam mu 0 1) l (𝓝 1) := by
  obtain ⟨h₀, h₁, h₂⟩ := tendsto_axisWeight_thinPlate e hx hy
  refine ⟨?_, ?_, ?_⟩
  · simpa using tendsto_shearAccommodation_of_axisWeight_zero e lam mu 0 2 h₀ h₂
  · simpa using tendsto_shearAccommodation_of_axisWeight_zero e lam mu 1 2 h₁ h₂
  · simpa using tendsto_shearAccommodation_of_axisWeight_zero e lam mu 0 1 h₀ h₁


end LeanSolid.Elastostatics.Eshelby
