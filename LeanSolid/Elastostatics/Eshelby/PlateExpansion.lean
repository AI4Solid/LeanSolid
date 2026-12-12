module

public import LeanSolid.Elastostatics.Eshelby.ThinPlate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Leading shear accommodation of thin plates -/

@[expose] public section
namespace LeanSolid.Elastostatics.Eshelby
open Filter
open scoped Topology

private theorem scaled_pair (e : Ellipsoid) (i j : Fin 3) (h : i ≠ j)
    (r : ℝ) (hr : r = e.semiaxis j / e.semiaxis i) (hlt : r < 1) :
    axisPairWeight e i j / r =
      (axisWeight e i / r - r * axisWeight e j) / (2 * (1 - r ^ 2)) := by
  have hp : 0 < r := hr.symm ▸ div_pos (e.semiaxis_pos j) (e.semiaxis_pos i)
  have h₁ : 0 < 1 - r ^ 2 := by nlinarith
  have h₂ := axisPairWeight_reduction e i j
  have h₃ := axisPairWeight_reduction e j i
  rw [ite_eq_right h.symm, one_mul] at h₂
  rw [ite_eq_right h, one_mul, axisPairWeight_comm e j i, axisIntegral₂_comm e j i] at h₃
  have he : e.semiaxis j = r * e.semiaxis i := (div_eq_iff (e.semiaxis_pos i).ne').mp hr.symm
  rw [he] at h₂
  field_simp
  linear_combination h₂ - r ^ 2 * h₃

variable {ι : Type*} {l : Filter ι}

/-- The leading mixed fourth moment is half of the in-plane second moment. -/
theorem tendsto_axisPairWeight_div_ratio (e : ι → Ellipsoid) (i j : Fin 3) (h : i ≠ j)
    (r : ι → ℝ) (he : ∀ n, r n = (e n).semiaxis j / (e n).semiaxis i)
    (hr : Tendsto r l (𝓝 0)) {u v : ℝ}
    (hi : Tendsto (fun n => axisWeight (e n) i / r n) l (𝓝 u))
    (hj : Tendsto (fun n => axisWeight (e n) j) l (𝓝 v)) :
    Tendsto (fun n => axisPairWeight (e n) i j / r n) l (𝓝 (u / 2)) := by
  have hd := ((tendsto_const_nhds (x := (1 : ℝ))).sub (hr.pow 2)).const_mul 2
  have ht := (hi.sub (hr.mul hj)).div hd (by norm_num)
  norm_num at ht
  apply ht.congr'
  filter_upwards [hr.eventually (gt_mem_nhds zero_lt_one)] with n hn
  exact (scaled_pair (e n) i j h (r n) (he n) hn).symm

/-- Transverse shear accommodation to first order in the polar/equatorial ratio. -/
theorem tendsto_shearAccommodation_oblate_div_ratio (e : ι → Ellipsoid) (lam mu : ℝ)
    (h : ∀ᶠ n in l, (e n).semiaxis 0 = (e n).semiaxis 1)
    (hr : Tendsto (fun n => (e n).semiaxis 2 / (e n).semiaxis 0) l (𝓝 0)) :
    Tendsto (fun n => shearAccommodation (e n) lam mu 0 2 /
      ((e n).semiaxis 2 / (e n).semiaxis 0)) l
      (𝓝 (Real.pi / 4 + 4 * (lam + mu) / (lam + 2 * mu) * (Real.pi / 8))) := by
  let r := fun n => (e n).semiaxis 2 / (e n).semiaxis 0
  have hi : Tendsto (fun n => axisWeight (e n) 0 / r n) l (𝓝 (Real.pi / 4)) := by
    have ht := (tendsto_oblate_deficit_div_ratio e h hr).div_const 2
    rw [show Real.pi / 2 / 2 = Real.pi / 4 by ring] at ht
    apply ht.congr'
    filter_upwards [h] with n hn
    rw [(axisWeight_equatorial (e n) hn).1]
    unfold r
    ring
  have hp := tendsto_axisPairWeight_div_ratio e 0 2 (by decide) r (fun _ => rfl) hr hi
    (tendsto_axisWeight_oblate e h hr)
  rw [show Real.pi / 4 / 2 = Real.pi / 8 by ring] at hp
  apply (hi.add (hp.const_mul (4 * (lam + mu) / (lam + 2 * mu)))).congr'
  filter_upwards [h] with n hn
  simp only [shearAccommodation, (axisWeight_equatorial (e n) hn).1, r]
  ring

private theorem oblate_pairs (e : Ellipsoid) (h : e.semiaxis 0 = e.semiaxis 1) :
    4 * axisPairWeight e 0 1 + axisPairWeight e 0 2 = axisWeight e 0 := by
  have hs := sum_axisPairWeight e 0
  rw [Fin.sum_univ_three, axisPairWeight_repeated e 0 1 (by decide) h] at hs
  linarith

theorem shearAccommodation_equatorial_symmetry (e : Ellipsoid) (lam mu : ℝ)
    (h : e.semiaxis 0 = e.semiaxis 1) :
    shearAccommodation e lam mu 1 2 = shearAccommodation e lam mu 0 2 := by
  rw [shearAccommodation, shearAccommodation, (axisWeight_equatorial e h).2,
    axisPairWeight_integral e 1 2 (by decide), axisPairWeight_integral e 0 2 (by decide), h]

/-- First-order loss of in-plane accommodation relative to the rigid matrix. -/
theorem tendsto_inPlane_deficit_oblate_div_ratio (e : ι → Ellipsoid) (lam mu : ℝ)
    (h : ∀ᶠ n in l, (e n).semiaxis 0 = (e n).semiaxis 1)
    (hr : Tendsto (fun n => (e n).semiaxis 2 / (e n).semiaxis 0) l (𝓝 0)) :
    Tendsto (fun n => (1 - shearAccommodation (e n) lam mu 0 1) /
      ((e n).semiaxis 2 / (e n).semiaxis 0)) l
      (𝓝 (Real.pi / 2 - 4 * (lam + mu) / (lam + 2 * mu) * (Real.pi / 32))) := by
  let C := 4 * (lam + mu) / (lam + 2 * mu)
  have ht := tendsto_shearAccommodation_oblate_div_ratio e lam mu h hr
  have hd := tendsto_oblate_deficit_div_ratio e h hr
  have hh := hd.sub ((((hd.div_const 2).const_mul (1 + C)).sub ht).div_const 4)
  rw [show Real.pi / 2 - ((1 + C) * (Real.pi / 2 / 2) -
    (Real.pi / 4 + 4 * (lam + mu) / (lam + 2 * mu) * (Real.pi / 8))) / 4 =
    Real.pi / 2 - C * (Real.pi / 32) by unfold C; ring] at hh
  apply hh.congr'
  filter_upwards [h] with n hn
  have he := oblate_pairs (e n) hn
  rw [(axisWeight_equatorial (e n) hn).1] at he
  simp only [shearAccommodation, (axisWeight_equatorial (e n) hn).2,
    (axisWeight_equatorial (e n) hn).1, C]
  rw [show axisPairWeight (e n) 0 2 = (1 - axisWeight (e n) 2) / 2 -
    4 * axisPairWeight (e n) 0 1 by linarith]
  ring


end LeanSolid.Elastostatics.Eshelby
