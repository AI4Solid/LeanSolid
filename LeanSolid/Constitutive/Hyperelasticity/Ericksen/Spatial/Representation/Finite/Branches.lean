module

public import LeanSolid.Constitutive.Hyperelasticity.Ericksen.Spatial.Representation.Finite.Moments
import LeanSolid.Math.Calculus.Theorems
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Real and nonreal branches of a coefficient function -/

@[expose] public section

noncomputable section
namespace LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial.Representation.Finite

open LeanSolid.Math LeanSolid.ContinuumMechanics
open LeanSolid.ContinuumMechanics.Hyperelasticity
open scoped ContDiff Matrix.Norms.Operator Topology
open Filter
variable {H f : V → ℝ} {n N m : ℕ} {b : Fin N → ℝ}

/-- Replacement of the last coordinate by d times its square. -/
def side (d : ℝ) (v : V) : V := ![v 0, v 1, d * v 2 ^ 2]

/-- Pullback of H to square-root coordinates on the side selected by the sign d. -/
def branch (d : ℝ) (H : V → ℝ) (v : V) := H (chart (side d v))

theorem even_branch (d : ℝ) (H : V → ℝ) : SymLast (branch d H) := by
  funext v
  change branch d H ![v 0,v 1,-1*v 2] = _
  simp [branch, side]

theorem branch_root {d : ℝ} (hd : d^2 = 1) {v : V} (hv : 0 ≤ d * v 2) (H : V → ℝ) :
    branch d H (rootAt d v) = H (chart v) := by
  have he : side d (rootAt d v) = v := by
    funext i
    fin_cases i <;> simp [side, rootAt, Real.sq_sqrt hv, ← mul_assoc, ← pow_two, hd]
  rw [branch, he]

theorem blend_zero (hb : Moments m b) (f : V → ℝ) {v : V} (hv : v 2 = 0) :
    blend b f v = f v := by
  have hs (c : ℝ) : stretch c v = v := by
    change ![v 0, v 1, c * v 2] = v
    funext i
    fin_cases i <;> simp [hv]
  have h : ∑ i, b i = 1 := by simpa using hb 0 (Nat.zero_le _)
  simp only [blend, hs, ← Finset.sum_mul, h, one_mul]

theorem lift_plus (hs : PermInvariantOn Set.univ f) (b : Fin N → ℝ) :
    branch 1 (liftRoots b f) = f ∘ frame := by
  funext v
  have h : side 1 v = squareLast v := by simp [side, squareLast]
  rw [branch, h, ← centered_frame, lift_value hs]
  rfl

theorem lift_minus (hs : PermInvariantOn Set.univ f) (hb : Moments m b) :
    branch (-1) (liftRoots b f) = blend b (f ∘ frame) := by
  funext v
  by_cases hv : v 2 = 0
  · have he : side (-1) v = side 1 v := by simp [side, hv]
    rw [blend_zero hb _ hv, branch, he]
    exact congrFun (lift_plus hs b) v
  have hn : ¬0 ≤ side (-1) v 2 := by simp [side, hv]
  rw [branch, lift_chart hs, extendSq, ite_eq_right hn, blend]
  apply Finset.sum_congr rfl
  intro i _
  have he : rootAt (node i) (side (-1) v) = rootAt 1 (squareLast (stretch (scale i) v)) := by
    change rootAt _ _ = rootAt 1 (squareLast ![v 0, v 1, scale i * v 2])
    simp [rootAt, side, squareLast, mul_pow, scale_sq]
  rw [he]
  have hh := extendSq_value (frame_even hs) b (v 0) (v 1) (scale i * v 2)
  rw [extendSq, ite_eq_left (show 0 ≤ (![v 0, v 1, (scale i * v 2)^2] : V) 2 from sq_nonneg _)] at hh
  exact congrArg (b i * ·) hh

/-- Difference between the negative branch and the blended positive branch. -/
def errorTerm (b : Fin N → ℝ) (H : V → ℝ) (v : V) :=
  branch (-1) H v - blend b (branch 1 H) v

/-- The positive branch is `Cⁿ` and the mismatch with the negative branch is flat to order n. -/
structure Joined (n : ℕ) (b : Fin N → ℝ) (H : V → ℝ) : Prop where
  plus : ContDiff ℝ n (branch 1 H)
  vanish : Flat n (errorTerm b H)

theorem lift_joined (hf : ContDiff ℝ n f) (hs : PermInvariantOn Set.univ f)
    (hb : Moments m b) : Joined n b (liftRoots b f) := by
  constructor
  · rw [lift_plus hs]
    exact hf.comp (frame_regular.of_le (by simp))
  · have he : errorTerm b (liftRoots b f) = fun _ => 0 := by
      funext v
      rw [errorTerm, lift_minus hs hb, lift_plus hs, sub_self]
    rw [he]
    exact flat_zero n

theorem Joined.minus (h : Joined n b H) : ContDiff ℝ n (branch (-1) H) := by
  simpa only [errorTerm, sub_add_cancel] using h.vanish.regular.add (blend_regular h.plus b)

theorem Joined.cont (h : Joined n b H) : Continuous H := by
  apply chart_quotient.continuous_iff.mpr
  have hc (d : ℝ) : Continuous (rootAt d) := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp [rootAt] <;> fun_prop
  have he : H ∘ chart = (fun v : V => if 0 ≤ v 2 then branch 1 H (rootAt 1 v)
      else branch (-1) H (rootAt (-1) v)) := by
    funext v
    split
    · exact (branch_root (by norm_num : (1:ℝ)^2 = 1) (by linarith : 0 ≤ 1 * v 2) H).symm
    · exact (branch_root (by norm_num : (-1:ℝ)^2 = 1) (by linarith : 0 ≤ -1 * v 2) H).symm
  rw [he]
  apply (h.plus.continuous.comp (hc 1)).if_le (h.minus.continuous.comp (hc (-1)))
    continuous_const (continuous_apply 2)
  intro v hv
  exact (branch_root (d := 1) (v := v) (by norm_num) (by linarith) H).trans
    (branch_root (d := -1) (v := v) (by norm_num) (by linarith) H).symm

end LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial.Representation.Finite
