module

public import LeanSolid.Math.FieldCalculus
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Ring

/-! # Pointwise integration by parts for Cartesian partial derivatives -/

@[expose] public section

open scoped ContDiff

namespace LeanSolid.Math

variable {d : ℕ}

/-- A finite ordered list of coordinate partials, outermost derivative first. -/
noncomputable def iteratedPartial : List (Fin d) → (Vector d → ℝ) → Vector d → ℝ
  | [], f => f
  | j :: js, f => partialDeriv (iteratedPartial js f) j

/-- The coefficient obtained by transferring the listed derivatives off a
test function, with a minus sign for each derivative. -/
noncomputable def formalAdjointPartial : List (Fin d) → (Vector d → ℝ) → Vector d → ℝ
  | [], A => A
  | j :: js, A => formalAdjointPartial js (fun x => -partialDeriv A j x)

/-- The boundary current for repeated integration by parts. The current takes
values in the coordinate space and is oriented so its divergence joins the
formal-adjoint term with a plus sign. -/
noncomputable def partialBoundaryCurrent :
    List (Fin d) → (Vector d → ℝ) → (Vector d → ℝ) → Vector d → Vector d
  | [], _, _ => 0
  | j :: js, A, f => fun x i =>
      (if i = j then A x * iteratedPartial js f x else 0) +
        partialBoundaryCurrent js (fun y => -partialDeriv A j y) f x i

theorem contDiff_iteratedPartial (js : List (Fin d)) {f : Vector d → ℝ}
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (iteratedPartial js f) := by
  induction js with
  | nil => exact hf
  | cons j js ih => exact contDiff_partial ih (by simp) j

theorem contDiff_formalAdjointPartial (js : List (Fin d)) {A : Vector d → ℝ}
    (hA : ContDiff ℝ ∞ A) : ContDiff ℝ ∞ (formalAdjointPartial js A) := by
  induction js generalizing A with
  | nil => exact hA
  | cons j js ih =>
    have hd : ContDiff ℝ ∞ (partialDeriv A j) := contDiff_partial hA (by simp) j
    exact ih hd.neg

/-- Each component of the recursively defined boundary current is smooth. -/
theorem contDiff_partialBoundaryCurrent_component (js : List (Fin d))
    {A f : Vector d → ℝ} (hA : ContDiff ℝ ∞ A) (hf : ContDiff ℝ ∞ f) (i : Fin d) :
    ContDiff ℝ ∞ (fun x => partialBoundaryCurrent js A f x i) := by
  induction js generalizing A with
  | nil => exact contDiff_const
  | cons j js ih =>
    have hd : ContDiff ℝ ∞ (partialDeriv A j) := contDiff_partial hA (by simp) j
    have hnext := ih hd.neg
    by_cases hij : i = j
    · simpa only [partialBoundaryCurrent, hij, ite_true] using
        (hA.mul (contDiff_iteratedPartial js hf)).add hnext
    · simpa only [partialBoundaryCurrent, hij, ite_false, zero_add] using hnext

/-- Pointwise integration by parts for a single term of Noether's equation (6).
The boundary term is obtained by recursion over the derivative directions. -/
theorem iteratedPartial_mul_eq_adjoint_add_divergence (js : List (Fin d))
    {A f : Vector d → ℝ} (hA : ContDiff ℝ ∞ A) (hf : ContDiff ℝ ∞ f) (x : Vector d) :
    A x * iteratedPartial js f x =
      formalAdjointPartial js A x * f x +
        coordinateDivergence (partialBoundaryCurrent js A f) x := by
  induction js generalizing A with
  | nil =>
    simp [iteratedPartial, formalAdjointPartial, partialBoundaryCurrent, coordinateDivergence,
      partial_const]
  | cons j js ih =>
    let g := iteratedPartial js f
    let B : Vector d → ℝ := fun y => -partialDeriv A j y
    let C := partialBoundaryCurrent js B f
    have hd : ContDiff ℝ ∞ (partialDeriv A j) := contDiff_partial hA (by simp) j
    have hB : ContDiff ℝ ∞ B := hd.neg
    have hAd := hA.differentiable (by simp)
    have hgd : Differentiable ℝ g :=
      (contDiff_iteratedPartial js hf).differentiable (by simp)
    have hCd (i : Fin d) : Differentiable ℝ (fun y => C y i) :=
      (contDiff_partialBoundaryCurrent_component js hB hf i).differentiable (by simp)
    have hhead (i : Fin d) : Differentiable ℝ (fun y => if i = j then A y * g y else 0) := by
      by_cases hij : i = j
      · simp only [ite_eq_left hij]
        exact hAd.mul hgd
      · simp only [ite_eq_right hij]
        exact differentiable_const (0 : ℝ)
    have hsum : coordinateDivergence (partialBoundaryCurrent (j :: js) A f) x =
        partialDeriv (fun y => A y * g y) j x + coordinateDivergence C x := by
      have hi (i : Fin d) :
          partialDeriv (fun y => (if i = j then A y * g y else 0) + C y i) i x =
            (if i = j then partialDeriv (fun y => A y * g y) j x else 0) +
              partialDeriv (fun y => C y i) i x := by
        rw [partial_add (hhead i) (hCd i) i]
        by_cases hij : i = j
        · subst i
          simp
        · simp [hij, partial_const]
      change (∑ i, partialDeriv (fun y => (if i = j then A y * g y else 0) + C y i) i x) = _
      simp [hi, Finset.sum_add_distrib, coordinateDivergence]
    have hrest := ih hB
    change A x * partialDeriv g j x =
      formalAdjointPartial js B x * f x +
        coordinateDivergence (partialBoundaryCurrent (j :: js) A f) x
    rw [hsum, partial_mul hAd hgd j]
    calc
      _ = B x * g x + (partialDeriv A j x * g x + A x * partialDeriv g j x) := by
        simp only [B]
        ring
      _ = _ := by rw [hrest]; ring

/-- Pointwise first-variation identity for a finite list of jet slots.
Each slot contributes its formal-adjoint coefficient and a boundary current. -/
theorem sum_iteratedPartial_mul_eq_adjoint_add_divergence {ι : Type*}
    (slots : Finset ι) (dirs : ι → List (Fin d))
    (A f : ι → Vector d → ℝ)
    (hA : ∀ i ∈ slots, ContDiff ℝ ∞ (A i))
    (hf : ∀ i ∈ slots, ContDiff ℝ ∞ (f i)) (x : Vector d) :
    (∑ i ∈ slots, A i x * iteratedPartial (dirs i) (f i) x) =
      (∑ i ∈ slots, formalAdjointPartial (dirs i) (A i) x * f i x) +
        coordinateDivergence (fun y j =>
          ∑ i ∈ slots, partialBoundaryCurrent (dirs i) (A i) (f i) y j) x := by
  have hD (j : Fin d) :
      partialDeriv (fun y => ∑ i ∈ slots, partialBoundaryCurrent (dirs i) (A i) (f i) y j)
        j x =
      ∑ i ∈ slots, partialDeriv
        (fun y => partialBoundaryCurrent (dirs i) (A i) (f i) y j) j x := by
    have hdiff (i : ι) (hi : i ∈ slots) :
        DifferentiableAt ℝ (fun y => partialBoundaryCurrent (dirs i) (A i) (f i) y j) x :=
      ContDiff.differentiable
        (contDiff_partialBoundaryCurrent_component (dirs i) (hA i hi) (hf i hi) j)
        (by simp) x
    exact (congrArg (fun D : Vector d →L[ℝ] ℝ => D (Pi.single j 1))
      (fderiv_fun_sum hdiff)).trans (sum_apply _ _ _)
  have hdiv :
      coordinateDivergence (fun y j => ∑ i ∈ slots,
        partialBoundaryCurrent (dirs i) (A i) (f i) y j) x =
        ∑ i ∈ slots, coordinateDivergence (partialBoundaryCurrent (dirs i) (A i) (f i)) x := by
    simp only [coordinateDivergence, hD]
    exact Finset.sum_comm
  rw [hdiv, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i hi =>
    iteratedPartial_mul_eq_adjoint_add_divergence (dirs i) (hA i hi) (hf i hi) x

end LeanSolid.Math
