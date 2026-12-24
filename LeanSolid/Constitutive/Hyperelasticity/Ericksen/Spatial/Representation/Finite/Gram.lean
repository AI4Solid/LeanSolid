module

public import LeanSolid.Constitutive.Hyperelasticity.Ericksen.Spatial.Representation.Finite.Obstruction
import LeanSolid.Math.Theorems
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Squared area of the trace-free parts of a matrix and its square -/

@[expose] public section

noncomputable section
namespace LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial.Representation.Finite

open LeanSolid.Math LeanSolid.ContinuumMechanics
open LeanSolid.ContinuumMechanics.Hyperelasticity
open scoped ContDiff Matrix.Norms.Operator Topology
open Filter

/-- Index of a matrix entry. -/
abbrev Entry := Fin 3 × Fin 3

/-- Ordered pair of matrix entry indices. -/
abbrev Pairs := Entry × Entry

/-- Value of a matrix at an entry index. -/
def atEntry (a : Mat) (i : Entry) := a i.1 i.2

/-- Frobenius pairing of two matrices. -/
def pair (a b : Mat) := (a * b.transpose).trace

theorem pair_sum (a b : Mat) : pair a b = ∑ i, atEntry a i * atEntry b i := by
  simp [pair, atEntry, Fintype.sum_prod_type, Matrix.trace, Matrix.mul_apply]

/-- Two-by-two minors of a pair of matrices viewed as nine-component vectors. -/
def wedge (a b : Mat) (ij : Pairs) : ℝ :=
  atEntry a ij.1 * atEntry b ij.2 - atEntry b ij.1 * atEntry a ij.2

/-- Weighted sum of squares of the minors. -/
def areaSq (z : Pairs → ℝ) := (3 / 2 : ℝ) * ∑ i, z i ^ 2

theorem area_gram (a b : Mat) :
    areaSq (wedge a b) = 3 * (pair a a * pair b b - pair a b ^ 2) := by
  have h : ∑ i, wedge a b i ^ 2 =
      pair a a * pair b b + pair b b * pair a a - 2 * (pair a b * pair a b) := by
    simp only [wedge, Fintype.sum_prod_type, pair_sum, Finset.sum_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro l _
    apply Finset.sum_congr rfl
    intro r _
    ring
  rw [areaSq, h]
  ring

theorem conj_product (a b Q : Mat) (h : Q.transpose * Q = 1) :
    conjugate Q (a * b) = conjugate Q a * conjugate Q b := by
  unfold conjugate
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Q.transpose Q, h, one_mul]

theorem pair_conj (a b Q : Mat) (h : Q.transpose * Q = 1) :
    pair (conjugate Q a) (conjugate Q b) = pair a b := by
  rw [pair, conjugate_transpose, ← conj_product a b.transpose Q h, trace_conjugate _ _ h]
  rfl

/-- Deviatoric part of a matrix. -/
def dev (a : Mat) := a - (a.trace / 3) • (1 : Mat)

theorem dev_conj (a Q : Mat) (h : Q.transpose * Q = 1) :
    dev (conjugate Q a) = conjugate Q (dev a) := by
  rw [dev, trace_conjugate _ _ h, dev]
  simp only [conjugate, mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one,
    mul_eq_one_comm.mp h]

/-- Minors formed by the deviators of a and of its square. They vanish at repeated eigenvalues. -/
def minors (a : Mat) := wedge (dev a) (dev (a * a))

/-- Power p of the squared area, an isotropic measure of the distance from repeated eigenvalues.
-/
def gapPower (p : ℝ) (a : Mat) := areaSq (minors a) ^ p

theorem gap_isotropic (p : ℝ) : IsIsotropic (gapPower p) := by
  intro a _ Q hQ
  simp only [gapPower, minors, ← conj_product a a Q hQ.1, dev_conj _ Q hQ.1, area_gram,
    pair_conj _ _ Q hQ.1]

theorem area_split (t : ℝ) :
    areaSq (minors (Matrix.diagonal ![1+t, 1-t, 2])) = 4 * t^2 * (1-t^2)^2 := by
  rw [minors, area_gram]
  simp [pair_sum, Fintype.sum_prod_type, Fin.sum_univ_three, atEntry, dev, Matrix.trace,
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
  ring

/-- The deviatoric part as a linear map. -/
def devLinear : Mat →ₗ[ℝ] Mat where
  toFun := dev
  map_add' := by intro a b; simp only [dev, Matrix.trace_add, add_div, add_smul]; abel
  map_smul' := by
    intro c a
    simp only [dev, Matrix.trace_smul, RingHom.id_apply, smul_eq_mul, mul_div_assoc,
      smul_sub, smul_smul]

theorem dev_regular : ContDiff ℝ ∞ dev := devLinear.toContinuousLinearMap.contDiff

theorem minors_regular : ContDiff ℝ ∞ minors := by
  have hd (i : Entry) : ContDiff ℝ ∞ (fun a : Mat => atEntry (dev a) i) :=
    (Matrix.entryLinearMap ℝ ℝ i.1 i.2).toContinuousLinearMap.contDiff.comp dev_regular
  have hs : ContDiff ℝ ∞ (fun a : Mat => a * a) := contDiff_id.mul contDiff_id
  exact contDiff_pi.mpr fun i => ((hd i.1).mul ((hd i.2).comp hs)).sub
    (((hd i.1).comp hs).mul (hd i.2))

theorem area_pos {z : Pairs → ℝ} (hz : z ≠ 0) : 0 < areaSq z := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hz
  exact mul_pos (by norm_num) (Finset.sum_pos' (fun _ _ => sq_nonneg _)
    ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero hi⟩)

theorem area_regular {n : ℕ} {p : ℝ} (hp : (n : ℝ) < 2 * p) :
    ContDiff ℝ n (fun z => areaSq z ^ p) := by
  have hs : Scales (2*p) (fun z => areaSq z ^ p) := by
    intro c hc z
    have h : areaSq (c • z) = c ^ 2 * areaSq z := by
      simp only [areaSq, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
      ring
    have hz : 0 ≤ areaSq z := by unfold areaSq; positivity
    change areaSq (c • z) ^ p = c ^ (2*p) • areaSq z ^ p
    rw [h, Real.mul_rpow (sq_nonneg c) hz, smul_eq_mul, ← Real.rpow_natCast_mul hc.le]
    norm_num
  have hp' : p ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  refine hs.regular (by simp [areaSq, Real.zero_rpow hp']) (fun z hz => ?_) n hp
  have h : ContDiff ℝ ∞ areaSq := by unfold areaSq; fun_prop
  exact h.contDiffAt.rpow_const_of_ne (area_pos hz).ne'

theorem gap_regular (k : ℕ) (hk : 1 ≤ k) :
    ContDiff ℝ ((2 * k - 1 : ℕ) : ℕ∞ω) (gapPower (k - 1/4)) := by
  have h : ((2*k - 1 : ℕ) : ℝ) < 2 * ((k : ℝ) - 1/4) := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    linarith
  exact (area_regular h).comp (minors_regular.of_le (WithTop.coe_le_coe.mpr le_top))

end LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial.Representation.Finite
