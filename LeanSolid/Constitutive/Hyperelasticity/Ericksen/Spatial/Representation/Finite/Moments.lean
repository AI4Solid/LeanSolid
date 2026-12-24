module

public import LeanSolid.Constitutive.Hyperelasticity.Ericksen.Spatial.Representation.Finite.Ratios
import LeanSolid.Math.Calculus.Theorems
import LeanSolid.Constitutive.Hyperelasticity.Ericksen.Calculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Cancellation of interpolation errors in all mixed partials -/

@[expose] public section

noncomputable section
namespace LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial.Representation.Finite

open LeanSolid.Math LeanSolid.ContinuumMechanics
open LeanSolid.ContinuumMechanics.Hyperelasticity
open scoped ContDiff Matrix.Norms.Operator Topology
open Filter
variable {f : V → ℝ} {n N : ℕ} {b : Fin N → ℝ} {p : ℝ}

/-- Square root of the absolute value of node i. -/
def scale (i : Fin N) := Real.sqrt (-node i)

theorem scale_sq (i : Fin N) : scale i ^ 2 = -node i :=
  Real.sq_sqrt (neg_nonneg.mpr (node_neg i).le)

/-- Weighted sum of f over stretches of the last coordinate. -/
def blend (b : Fin N → ℝ) (f : V → ℝ) (v : V) := ∑ i, b i * f (stretch (scale i) v)

theorem blend_regular (hf : ContDiff ℝ n f) (b : Fin N → ℝ) :
    ContDiff ℝ n (blend b f) :=
  ContDiff.sum fun i _ => contDiff_const.mul (hf.comp (stretch (scale i)).contDiff)

/-- Weights after differentiating a blend along axis j. -/
def move (b : Fin N → ℝ) (j : Fin 3) (i : Fin N) := b i * factor (scale i) j

theorem blend_partial (hf : Differentiable ℝ f) (b : Fin N → ℝ) (j : Fin 3) :
    partialDeriv (blend b f) j = blend (move b j) (partialDeriv f j) := by
  funext v
  unfold blend
  have hd (i : Fin N) := (hf.comp (stretch (scale i)).differentiable).const_mul (b i)
  change partialDeriv (fun w => ∑ i, b i * (f ∘ stretch (scale i)) w) j v = _
  rw [partial_sum_at (fun i => hd i v)]
  apply Finset.sum_congr rfl
  intro i _
  rw [partial_const_mul_at (b i) ((hf.comp (stretch (scale i)).differentiable) v),
    stretch_partial hf, move, mul_assoc]

/-- Reflection of the last coordinate multiplies f by p. -/
def Parity (p : ℝ) (f : V → ℝ) : Prop := ∀ v, f v = p * f (stretch (-1) v)

theorem Parity.partial (h : Parity p f) (hf : Differentiable ℝ f) (i : Fin 3) :
    Parity (p * factor (-1) i) (partialDeriv f i) := by
  intro v
  have he : (fun w => p * (f ∘ stretch (-1)) w) = f := funext fun w => (h w).symm
  have hd := congrArg (fun g => partialDeriv g i v) he
  change partialDeriv (fun w => p * (f ∘ stretch (-1)) w) i v = partialDeriv f i v at hd
  rw [partial_const_mul_at p ((hf.comp (stretch (-1)).differentiable) v),
    stretch_partial hf, ← mul_assoc] at hd
  exact hd.symm

/-- Weighted moments up to order n vanish for the powers of parity p. -/
def Cancels (n : ℕ) (p : ℝ) (b : Fin N → ℝ) : Prop :=
  ∀ j ≤ n, p * (-1)^j = 1 → ∑ i, b i * scale i ^ j = 0

theorem Cancels.vanish (h : Cancels n p b) (he : Parity p f) {v : V} (hv : v 2 = 0) :
    blend b f v = 0 := by
  have hs (c : ℝ) : stretch c v = v := by
    change ![v 0, v 1, c*v 2] = v
    funext i
    fin_cases i <;> simp [hv]
  simp only [blend, hs, ← Finset.sum_mul]
  by_cases hp : p = 1
  · have hh : ∑ i, b i = 0 := by simpa using h 0 (Nat.zero_le _) (by simp [hp])
    rw [hh, zero_mul]
  have hh := he v
  rw [hs] at hh
  have hz : (p - 1) * f v = 0 := by linarith
  rw [(mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hp), mul_zero]

theorem Cancels.shift (h : Cancels (n+1) p b) (i : Fin 3) :
    Cancels n (p * factor (-1) i) (move b i) := by
  intro j hj hp
  by_cases hi : i = 2
  · simp only [factor, hi, ↓reduceIte] at hp
    simp only [move, factor, hi, ↓reduceIte, mul_assoc]
    simpa only [pow_succ'] using h (j+1) (by omega) (by rw [pow_succ', ← mul_assoc]; exact hp)
  · simp [factor, hi] at hp
    simpa [move, factor, hi] using h j (by omega) hp

theorem Cancels.flat (h : Cancels n p b) (he : Parity p f) (hf : ContDiff ℝ n f) :
    Flat n (blend b f) := by
  induction n generalizing f p b with
  | zero =>
    exact ⟨by simpa using blend_regular hf b, fun _ hv => h.vanish he hv⟩
  | succ n ih =>
    refine ⟨blend_regular hf b, fun _ hv => h.vanish he hv, fun i => ?_⟩
    have hd := hf.differentiable (by simp)
    rw [blend_partial hd]
    exact ih (h.shift i) (he.partial hd i) (contDiff_partial hf (by simp) i)

/-- Weights that arise when the squared radius is moved through a blend. -/
def defect (b : Fin N → ℝ) (i : Fin N) := b i * (1 + scale i ^ 2)

theorem defect_flat {m : ℕ} (hb : Moments m b) (hm : n+1 ≤ m)
    (hf : ContDiff ℝ n f) (he : SymLast f) : Flat n (blend (defect b) f) := by
  refine Cancels.flat (p := 1) ?_ (fun v => by rw [one_mul]; exact (congrFun he v).symm) hf
  intro j hj hh
  rw [one_mul] at hh
  obtain ⟨l, rfl⟩ := (neg_one_pow_eq_one_iff_even (by norm_num : (-1 : ℝ) ≠ 1)).mp hh
  calc
    _ = (-1 : ℝ)^l * ((∑ i, b i * node i ^ l) - ∑ i, b i * node i ^ (l+1)) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [defect, ← two_mul, pow_mul, scale_sq, show -node i = (-1)*node i by ring, mul_pow, pow_succ]
      ring
    _ = 0 := by rw [hb l (by omega), hb (l+1) (by omega), sub_self, mul_zero]

end LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial.Representation.Finite
