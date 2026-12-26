module

public import LeanSolid.Constitutive.Hyperelasticity.Ericksen.Spatial.Representation.Finite.Representation
import LeanSolid.Math.Theorems
import LeanSolid.Constitutive.Hyperelasticity.Theorems
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # A homogeneous obstruction at a scalar metric -/

@[expose] public section

noncomputable section
namespace LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial.Representation.Finite

open LeanSolid.Math LeanSolid.ContinuumMechanics
open LeanSolid.ContinuumMechanics.Hyperelasticity
open scoped ContDiff Matrix.Norms.Operator Topology
open Filter

/-- Squared Frobenius norm divided by six. -/
def sizeSq (a : Mat) : ℝ := pair a a / 6

theorem size_pos {a : Mat} (ha : a ≠ 0) : 0 < sizeSq a := by
  have h : ∃ i : Entry, atEntry a i ≠ 0 := by
    by_contra! he
    apply ha
    ext i j
    exact he (i, j)
  obtain ⟨i, hi⟩ := h
  rw [sizeSq, pair_sum]
  exact div_pos (Finset.sum_pos' (fun _ _ => mul_self_nonneg _)
    ⟨i, Finset.mem_univ _, mul_self_pos.mpr hi⟩) (by norm_num)

theorem size_scale (c : ℝ) (a : Mat) : sizeSq (c • a) = c ^ 2 * sizeSq a := by
  rw [sizeSq, sizeSq, pair_sum, pair_sum, ← mul_div_assoc, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp [atEntry]
  ring

theorem size_regular : ContDiff ℝ ∞ sizeSq := by
  have he (i : Entry) : ContDiff ℝ ∞ (fun a : Mat => atEntry a i) :=
    (Matrix.entryLinearMap ℝ ℝ i.1 i.2).toContinuousLinearMap.contDiff
  unfold sizeSq
  simp only [pair_sum]
  exact (ContDiff.sum (fun i _ => (he i).mul (he i))).div_const 6

/-- Determinant power divided by a fractional power of the norm, singular only at zero. -/
def rawTriple (k : ℕ) (a : Mat) := a.det ^ k / sizeSq a ^ (1/4 : ℝ)

theorem raw_scales (k : ℕ) : Scales (3*k - 1/2) (rawTriple k) := by
  intro c hc a
  have ha : 0 ≤ sizeSq a := by
    by_cases h : a = 0
    · simp [h, sizeSq, pair]
    exact (size_pos h).le
  simp only [rawTriple, Matrix.det_smul, Fintype.card_fin, size_scale,
    Real.mul_rpow (sq_nonneg c) ha, mul_pow, smul_eq_mul]
  have h : c ^ (3*(k:ℝ) - 1/2) = (c^3)^k / (c^2)^(1/4 : ℝ) := by
    rw [Real.rpow_sub hc, show (3:ℝ) * k = ((3:ℕ):ℝ) * k by norm_num,
      Real.rpow_natCast_mul hc.le 3, Real.rpow_natCast, ← Real.rpow_natCast_mul hc.le 2]
    norm_num
  rw [h]
  ring

theorem raw_off (k : ℕ) (a : Mat) (ha : a ≠ 0) : ContDiffAt ℝ ∞ (rawTriple k) a := by
  have hd : ContDiff ℝ ∞ (fun x : Mat => x.det) :=
    (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 2).comp smooth_invariants
  exact (hd.contDiffAt.pow k).div
    (size_regular.contDiffAt.rpow_const_of_ne (size_pos ha).ne')
    (Real.rpow_pos_of_pos (size_pos ha) _).ne'

/-- The triple-root test energy, evaluated on the deviatoric part. -/
def tripleEnergy (k : ℕ) := rawTriple k ∘ dev

theorem triple_regular (k : ℕ) (hk : 1 ≤ k) :
    ContDiff ℝ ((3*k-1 : ℕ) : ℕ∞ω) (tripleEnergy k) := by
  have hz : rawTriple k 0 = 0 := by
    simp [rawTriple, sizeSq, pair]
  have hp : ((3*k - 1 : ℕ) : ℝ) < 3*(k:ℝ)-1/2 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    linarith
  exact ((raw_scales k).regular hz (raw_off k) _ hp).comp
    (dev_regular.of_le (WithTop.coe_le_coe.mpr le_top))

theorem triple_isotropic (k : ℕ) : IsIsotropic (tripleEnergy k) := by
  intro a _ Q h
  have hd : (conjugate Q (dev a)).det = (dev a).det := by
    simp [conjugate, Matrix.det_mul, h.2]
  simp only [tripleEnergy, Function.comp_apply, rawTriple, dev_conj a Q h.1, hd,
    sizeSq, pair_conj _ _ Q h.1]

theorem size_diag (u : V) :
    sizeSq (dev (Matrix.diagonal u)) = center (elementary u) 1 := by
  simp [sizeSq, pair_sum, Fintype.sum_prod_type, Fin.sum_univ_three, atEntry, dev,
    Matrix.trace, Matrix.diagonal_apply, Matrix.one_apply, center, elementary,
    rivlin_diagonal_invariants]
  ring

theorem det_diag (u : V) :
    (dev (Matrix.diagonal u)).det = center (elementary u) 2 := by
  simp [dev, Matrix.det_fin_three, Matrix.trace, Fin.sum_univ_three, center, elementary, rivlin_diagonal_invariants]
  ring

theorem triple_diag (k : ℕ) (u : V) :
    tripleEnergy k (Matrix.diagonal u) =
      (center (elementary u) 2)^k / (center (elementary u) 1)^(1/4 : ℝ) := by
  rw [tripleEnergy, Function.comp_apply, rawTriple, det_diag, size_diag]

end LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial.Representation.Finite
