module

public import LeanSolid.Math.Calculus.Definitions
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section

open scoped ContDiff

namespace LeanSolid.Math

/-- Partial derivative of a Cartesian coordinate function. -/
theorem partial_coord {n : ℕ} (i j : Fin n) (x : Vector n) :
    partialDeriv (fun y => y i) j x = (Pi.single j (1 : ℝ) : Vector n) i := by
  simp [partialDeriv, (hasFDerivAt_apply i x).fderiv]

variable {n : ℕ} {f : Vector n → ℝ}

theorem contDiff_partial {k m : WithTop ℕ∞} (hf : ContDiff ℝ m f)
    (hk : k + 1 ≤ m) (j : Fin n) : ContDiff ℝ k (partialDeriv f j) :=
  (hf.fderiv_right hk).clm_apply contDiff_const

theorem partial_neg (f : Vector n → ℝ) (j : Fin n) :
    partialDeriv (fun x => -f x) j = fun x => -partialDeriv f j x := by
  funext x
  simp [partialDeriv]

theorem partial_const (c : ℝ) (j : Fin n) :
    partialDeriv (fun _ => c) j = fun _ => 0 := by
  funext x
  simp [partialDeriv]

/-- The sum rule for Cartesian partial derivatives at a point. -/
theorem partial_add_at {g : Vector n → ℝ} {x : Vector n}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (j : Fin n) :
    partialDeriv (fun y => f y + g y) j x = partialDeriv f j x + partialDeriv g j x := by
  unfold partialDeriv
  rw [fderiv_fun_add hf hg]
  rfl

theorem partial_add {g : Vector n → ℝ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (j : Fin n) :
    partialDeriv (fun x => f x + g x) j =
      fun x => partialDeriv f j x + partialDeriv g j x :=
  funext fun x => partial_add_at (hf x) (hg x) j

theorem partial_sub {g : Vector n → ℝ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (j : Fin n) :
    partialDeriv (fun x => f x - g x) j =
      fun x => partialDeriv f j x - partialDeriv g j x := by
  funext x
  simp [partialDeriv, fderiv_fun_sub (hf x) (hg x)]

theorem partial_mul {g : Vector n → ℝ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (j : Fin n) :
    partialDeriv (fun x => f x * g x) j =
      fun x => partialDeriv f j x * g x + f x * partialDeriv g j x := by
  funext x
  simp [partialDeriv, fderiv_fun_mul (hf x) (hg x)]
  ring

/-- The constant-factor rule for Cartesian partial derivatives at a point. -/
theorem partial_const_mul_at (c : ℝ) {x : Vector n} (hf : DifferentiableAt ℝ f x)
    (j : Fin n) :
    partialDeriv (fun y => c * f y) j x = c * partialDeriv f j x := by
  unfold partialDeriv
  rw [fderiv_const_mul hf c]
  rfl

theorem partial_const_mul (c : ℝ) (hf : Differentiable ℝ f) (j : Fin n) :
    partialDeriv (fun x => c * f x) j = fun x => c * partialDeriv f j x :=
  funext fun x => partial_const_mul_at c (hf x) j

theorem partial_linear_sub {g : Vector n → ℝ} (a b : ℝ)
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (j : Fin n) :
    partialDeriv (fun x => a * f x - b * g x) j =
      fun x => a * partialDeriv f j x - b * partialDeriv g j x := by
  rw [partial_sub (hf.const_mul a) (hg.const_mul b),
    partial_const_mul a hf, partial_const_mul b hg]

/-- Mixed Cartesian partials commute at a point of local `C²` regularity.
Adapted from lean-mechanics, Elastostatics/Korn.lean (Apache-2.0). -/
theorem partial_partial_comm_at {x : Vector n} (hf : ContDiffAt ℝ 2 f x)
    (i j : Fin n) :
    partialDeriv (partialDeriv f i) j x = partialDeriv (partialDeriv f j) i x := by
  have hs := hf.isSymmSndFDerivAt (by simp)
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  change fderiv ℝ (fun y => fderiv ℝ f y (Pi.single i 1)) x (Pi.single j 1) =
    fderiv ℝ (fun y => fderiv ℝ f y (Pi.single j 1)) x (Pi.single i 1)
  rw [fderiv_clm_apply hd (differentiableAt_const _), fderiv_clm_apply hd
    (differentiableAt_const _)]
  simp only [fderiv_fun_const, Pi.zero_apply, ContinuousLinearMap.comp_zero, zero_add,
    ContinuousLinearMap.flip_apply]
  exact hs _ _

theorem partial_partial_comm (hf : ContDiff ℝ 2 f) (i j : Fin n) :
    partialDeriv (partialDeriv f i) j = partialDeriv (partialDeriv f j) i :=
  funext fun x => partial_partial_comm_at (hf.contDiffAt (x := x)) i j

end LeanSolid.Math
