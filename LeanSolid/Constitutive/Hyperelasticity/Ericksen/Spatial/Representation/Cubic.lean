module

public import LeanSolid.Constitutive.Hyperelasticity.Ericksen.Spatial.Representation.Newton
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Real discriminants and complex perturbations of a monic cubic -/

@[expose] public section

noncomputable section
namespace LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial.Representation

open Real
open scoped ContDiff Topology

theorem coeffs_surjective (s : CV) : ∃ x y z : ℂ, s = coeffs x y z := by
  let P : Cubic ℂ := ⟨1, -s 0, s 1, -s 2⟩
  have ha : P.a ≠ 0 := one_ne_zero
  obtain ⟨x, y, z, h⟩ := (Cubic.splits_iff_roots_eq_three (φ := RingHom.id ℂ) ha).mp
    (IsAlgClosed.splits _)
  have hb := Cubic.b_eq_three_roots ha h
  have hc := Cubic.c_eq_three_roots ha h
  have hd := Cubic.d_eq_three_roots ha h
  simp [P] at hb hc hd
  have h0 : s 0 = x + y + z := by linear_combination -hb
  refine ⟨x, y, z, ?_⟩
  funext i
  fin_cases i <;> simp [coeffs, h0, hc, hd]
  ring

/-- Monic cubic with elementary symmetric coefficients s, evaluated at w. -/
def eval3 (s : CV) (w : ℂ) := w ^ 3 - s 0 * w ^ 2 + s 1 * w - s 2

theorem eval3_coeffs (x y z w : ℂ) :
    eval3 (coeffs x y z) w = (w - x) * (w - y) * (w - z) := by
  simp [eval3, coeffs]
  ring

/-- Discriminant of the monic cubic with elementary symmetric coefficients s. -/
def disc (s : V) : ℝ :=
  s 0 ^ 2 * s 1 ^ 2 - 4 * s 1 ^ 3 - 4 * s 0 ^ 3 * s 2 - 27 * s 2 ^ 2 +
    18 * s 0 * s 1 * s 2

open LeanSolid.ContinuumMechanics.Hyperelasticity in
theorem disc_nonneg (u : V) : 0 ≤ disc (elementary u) := by
  rw [show disc (elementary u) =
      ((u 0 - u 1) * (u 1 - u 2) * (u 2 - u 0)) ^ 2 by
    simp [disc, elementary, rivlin_diagonal_invariants]
    ring]
  exact sq_nonneg _

theorem disc_nonreal {s : V} {z : ℂ} (hz : eval3 (complexify s) z = 0)
    (hi : z.im ≠ 0) :
    disc s = -4 * z.im ^ 2 * ((s 0 - 3 * z.re) ^ 2 + z.im ^ 2) ^ 2 := by
  change z ^ 3 - (s 0 : ℂ) * z ^ 2 + (s 1 : ℂ) * z - (s 2 : ℂ) = 0 at hz
  have hr := congrArg Complex.re hz
  have hb := congrArg Complex.im hz
  simp [pow_succ, Complex.mul_re, Complex.mul_im] at hr hb
  have h1 : s 1 = -3 * z.re ^ 2 + z.im ^ 2 + 2 * s 0 * z.re := by
    apply mul_left_cancel₀ hi
    linarith
  have h2 : s 2 = (s 0 - 2 * z.re) * (z.re ^ 2 + z.im ^ 2) := by
    rw [h1] at hr
    linarith
  rw [disc, h1, h2]
  ring

theorem imag_bound {s : V} {z : ℂ} {L : ℝ} (hl : 0 < L)
    (hd : -1 ≤ L ^ 6 * disc s) (hz : eval3 (complexify s) z = 0) :
    |z.im| ≤ L⁻¹ := by
  by_cases hi : z.im = 0
  · simp [hi, hl.le]
  rw [disc_nonreal hz hi] at hd
  have hh := pow_le_pow_left₀ (sq_nonneg z.im)
    (le_add_of_nonneg_left (sq_nonneg (s 0 - 3 * z.re))) 2
  have he := mul_le_mul_of_nonneg_left hh (show 0 ≤ 4 * L ^ 6 * z.im ^ 2 by positivity)
  rw [← one_div, le_div_iff₀ hl]
  by_contra! h
  have ht := pow_lt_pow_left₀ h zero_le_one (by decide : (6 : ℕ) ≠ 0)
  rw [one_pow, mul_pow, show |z.im| ^ 6 = z.im ^ 6 from (show Even (6 : ℕ) from ⟨3, rfl⟩).pow_abs _] at ht
  linarith

theorem lower_terms (s : CV) (z : ℂ) :
    ‖s 0 * z ^ 2 - s 1 * z + s 2‖ ≤ ‖s‖ * (‖z‖ ^ 2 + ‖z‖ + 1) := by
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add (norm_sub_le _ _) (le_refl _)).trans ?_
  rw [norm_mul, norm_pow, norm_mul, mul_add, mul_add, mul_one]
  gcongr <;> exact norm_le_pi_norm _ _

theorem root_norm {s : CV} {z : ℂ} (hz : eval3 s z = 0) : ‖z‖ ≤ 3 * ‖s‖ + 1 := by
  by_contra! hn
  have h : 1 ≤ ‖z‖ := by linarith [norm_nonneg s]
  have he : z ^ 3 = s 0 * z ^ 2 - s 1 * z + s 2 := by unfold eval3 at hz; linear_combination hz
  have hu : ‖z‖ ^ 3 ≤ ‖s‖ * (‖z‖ ^ 2 + ‖z‖ + 1) := by
    rw [← norm_pow, he]
    exact lower_terms s z
  have hs : ‖z‖ ^ 2 + ‖z‖ + 1 ≤ 3 * ‖z‖ ^ 2 := by nlinarith
  have hl : 3 * ‖s‖ < ‖z‖ := by linarith
  have hp : 0 < ‖z‖ := by linarith
  linarith [mul_le_mul_of_nonneg_left hs (norm_nonneg s),
    mul_lt_mul_of_pos_right hl (pow_pos hp 2)]

theorem near_root {s : CV} {z : ℂ} {ε : ℝ} (he : 0 < ε)
    (h : ‖eval3 s z‖ ≤ ε ^ 3) :
    ∃ w : ℂ, eval3 s w = 0 ∧ ‖z - w‖ ≤ ε := by
  obtain ⟨x, y, t, rfl⟩ := coeffs_surjective s
  rw [eval3_coeffs, norm_mul, norm_mul] at h
  by_contra! hnone
  have hx := hnone x (by simp [eval3_coeffs])
  have hy := hnone y (by simp [eval3_coeffs])
  have ht := hnone t (by simp [eval3_coeffs])
  apply (not_lt_of_ge h)
  rw [pow_succ, pow_two]
  gcongr

/-- Explicit bound in terms of R used to control the roots of a perturbed cubic. -/
def allowance (R : ℝ) : ℝ :=
  let B := 3 * (R + 1) + 1
  B ^ 2 + B + 1

theorem perturbed_residual {s t : CV} {R ε : ℝ} {z : ℂ} (hs : ‖s‖ ≤ R)
    (hp : 0 ≤ ε) (he : ε ≤ 1) (hd : dist t s ≤ ε ^ 3 / allowance R) (hz : eval3 t z = 0) :
    ‖eval3 s z‖ ≤ ε ^ 3 := by
  have hr := (norm_nonneg s).trans hs
  have ha : 1 ≤ allowance R := by simp only [allowance]; nlinarith
  have hd' := (le_div_iff₀ (by linarith : 0 < allowance R)).mp hd
  have hd1 : dist t s ≤ 1 := by
    have := pow_le_pow_left₀ hp he 3
    nlinarith [dist_nonneg (x := t) (y := s)]
  have ht := (norm_le_norm_add_const_of_dist_le hd1).trans (add_le_add hs (le_refl 1))
  have hb : ‖z‖ ≤ 3 * (R + 1) + 1 := (root_norm hz).trans (by gcongr)
  have hdiff : eval3 s z = (t - s) 0 * z ^ 2 - (t - s) 1 * z + (t - s) 2 := by
    unfold eval3 at hz ⊢
    simp only [Pi.sub_apply]
    linear_combination hz
  rw [hdiff]
  refine (lower_terms _ _).trans (le_trans ?_ hd')
  rw [dist_eq_norm]
  simp only [allowance]
  gcongr

theorem perturbed_imag {s : V} {t : CV} {R L : ℝ} {z : ℂ}
    (hs : ‖complexify s‖ ≤ R) (hl : 1 ≤ L) (hd : -1 ≤ L ^ 6 * disc s)
    (ht : dist t (complexify s) ≤ L⁻¹ ^ 3 / allowance R) (hz : eval3 t z = 0) :
    |z.im| ≤ 2 * L⁻¹ := by
  have hp : 0 < L := by linarith
  obtain ⟨w, hw, hn⟩ := near_root (inv_pos.mpr hp)
    (perturbed_residual hs (by positivity) (inv_le_one_of_one_le₀ hl) ht hz)
  have hi := (Complex.abs_im_le_norm (z - w)).trans hn
  rw [Complex.sub_im] at hi
  have hb := imag_bound hp hd hw
  rw [abs_le] at hi hb ⊢
  constructor <;> linarith

theorem phase_bound {L a : ℝ} {z : ℂ} (hl : 0 < L) (ha : |a| ≤ L)
    (hz : |z.im| ≤ 2 * L⁻¹) :
    ‖Complex.exp (phase a * z)‖ ≤ Real.exp (4 * π) := by
  rw [Complex.norm_exp, Real.exp_le_exp]
  simp [phase, Complex.mul_re, Complex.mul_im]
  have h := mul_le_mul ha hz (abs_nonneg _) hl.le
  rw [← mul_assoc, mul_comm L, mul_assoc, mul_inv_cancel₀ hl.ne', mul_one, ← abs_mul, abs_le] at h
  nlinarith [Real.pi_pos]

theorem kernel_bound {ξ : Frequency} {s : V} {t : CV} {R L : ℝ}
    (hs : ‖complexify s‖ ≤ R) (hl : 1 ≤ L) (hξ : ‖ξ‖ ≤ L)
    (hd : -1 ≤ L ^ 6 * disc s) (ht : dist t (complexify s) ≤ L⁻¹ ^ 3 / allowance R) :
    ‖kernel ξ t‖ ≤ Real.exp (4 * π) ^ 3 := by
  obtain ⟨x, y, z, rfl⟩ := coeffs_surjective t
  have h (i j : Fin 3) :
      ‖Complex.exp (phase (ξ i) * ![x, y, z] j)‖ ≤ Real.exp (4 * π) := by
    have hi : |ξ i| ≤ L := by
      rw [← Real.norm_eq_abs]
      exact (PiLp.norm_apply_le ξ i).trans hξ
    apply phase_bound (by linarith : 0 < L) hi
    apply perturbed_imag hs hl hd ht
    fin_cases j <;> simp [eval3_coeffs]
  rw [kernel_coeffs, norm_mul, norm_inv]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity : 0 ≤ ‖(6:ℂ)‖⁻¹)).trans ?_
  refine le_trans (b := ‖(6:ℂ)‖⁻¹ * ∑ _i : Fin 6, Real.exp (4 * π) ^ 3) ?_ ?_
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Finset.sum_le_sum
    intro i _
    rw [norm_mul, norm_mul, pow_succ, pow_two]
    gcongr <;> apply h
  · apply le_of_eq
    norm_num
    ring

end LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial.Representation
