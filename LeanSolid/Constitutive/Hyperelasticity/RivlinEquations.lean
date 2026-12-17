module

public import LeanSolid.Constitutive.Hyperelasticity.RivlinMotion
import LeanSolid.Math.Calculus.Theorems
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Rivlin (1948), Part IV, §§8–11. Material equations of motion and
boundary conditions. The sign of p here is Rivlin's, so the library
constraint multiplier is -p. Indices i and j are spatial and material. -/

@[expose] public section
noncomputable section
namespace LeanSolid.ContinuumMechanics.Hyperelasticity
open LeanSolid.Math
open scoped Matrix

/-- Derivatives of I₁, I₂, I₃ with respect to the Cartesian components of F
in that order. Each matrix maps reference directions to spatial vectors. -/
def rivlinD (F : Tensor 3) : Fin 3 → Tensor 3 :=
  ![(2 : ℝ) • F,
    (2 : ℝ) • (F * ((rightCauchyGreen F).trace • (1 : Tensor 3) - rightCauchyGreen F)),
    (2 * jacobian F) • F.adjugate.transpose]

theorem rivlin_nominal_expansion {W : Vector 3 → ℝ} {F : Tensor 3}
    (hw : DifferentiableAt ℝ W (principalInvariants (rightCauchyGreen F))) (p : ℝ) :
    rivlinNominal W (-p) F =
      (∑ k, partialDeriv W k (principalInvariants (rightCauchyGreen F)) • rivlinD F k) +
        p • F.adjugate.transpose := by
  have ha : F * (rightCauchyGreen F).adjugate.transpose =
      jacobian F • F.adjugate.transpose := by
    rw [Matrix.adjugate_transpose, rightCauchyGreen_transpose, rightCauchyGreen,
      Matrix.adjugate_mul_distrib, ← Matrix.mul_assoc, Matrix.mul_adjugate,
      Matrix.smul_mul, one_mul, Matrix.adjugate_transpose]
    rfl
  rw [rivlinNominal, rivlin_invariant_piola hw]
  simp only [invariantSecondPiola, invariantGradient, rightCauchyGreen_transpose,
    Matrix.mul_smul, Matrix.mul_add, mul_one, ha, Fin.sum_univ_three, rivlinD,
    Matrix.cons_val_zero, Matrix.cons_val_one,
    neg_smul, sub_neg_eq_add]
  ext i j
  simp [Matrix.smul_apply]
  ring

/-- Equations (10.2) and (11.2) per reference area. Use p = 0 for
compressible response and W₃ = 0 for a two-invariant extension. -/
theorem rivlin_boundary_expansion {W : Vector 3 → ℝ} {F : Tensor 3}
    (hw : DifferentiableAt ℝ W (principalInvariants (rightCauchyGreen F)))
    (p : ℝ) (N : Vector 3) :
    nominalTraction (rivlinNominal W (-p) F) N =
      (∑ k, partialDeriv W k (principalInvariants (rightCauchyGreen F)) •
        (rivlinD F k *ᵥ N)) + p • (F.adjugate.transpose *ᵥ N) := by
  rw [nominalTraction, rivlin_nominal_expansion hw]
  simp only [Fin.sum_univ_three, Matrix.add_mulVec, Matrix.smul_mulVec]

private theorem weighted_div (u : Vector 3 → ℝ) (T : Vector 3 → Tensor 3)
    (hu : Differentiable ℝ u) (ht : ∀ i j, Differentiable ℝ (fun x => T x i j))
    (x : Vector 3) (i : Fin 3) :
    tensorDivergence (fun y => u y • T y) x i =
      u x * tensorDivergence T x i + ∑ j, T x i j * partialDeriv u j x := by
  simp only [tensorDivergence, Matrix.smul_apply, smul_eq_mul, partial_mul hu (ht i _),
    Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring


/-- Material invariant field of a Cartesian placement. -/
def rivlinState (χ : Vector 3 → Vector 3) (Y : Vector 3) :=
  principalInvariants (rightCauchyGreen (deformationGradient χ Y))

/-- Material divergence in (8.14), (9.4). The two sums in each invariant
term are the geometric and Hessian contributions. The smoothness hypotheses
on the invariant field and its coefficients concern only the given motion. -/
theorem rivlin_material_div {W : Vector 3 → ℝ} {χ : Vector 3 → Vector 3}
    {p : Vector 3 → ℝ} (hp : Differentiable ℝ p)
    (hχ : ∀ i, ContDiff ℝ 2 (fun X => χ X i))
    (hw : ∀ X, DifferentiableAt ℝ W (rivlinState χ X))
    (hu : ∀ X k, DifferentiableAt ℝ (partialDeriv W k) (rivlinState χ X))
    (hs : Differentiable ℝ (rivlinState χ))
    (ht : ∀ k i j, Differentiable ℝ
      (fun Y => rivlinD (deformationGradient χ Y) k i j))
    (X : Vector 3) (i : Fin 3) :
    let S := rivlinState χ
    let F := deformationGradient χ
    let T := fun k Y => rivlinD (F Y) k
    tensorDivergence (fun Y => rivlinNominal W (-(p Y)) (F Y)) X i =
      (∑ k, (partialDeriv W k (S X) * tensorDivergence (T k) X i +
        ∑ j, T k X i j * ∑ l, partialDeriv (partialDeriv W k) l (S X) *
          partialDeriv (fun Y => S Y l) j X)) +
      ∑ j, (F X).adjugate.transpose i j * partialDeriv p j X := by
  intro S F T
  let U := fun v k => partialDeriv W k v
  let u := fun k Y => U (S Y) k
  let C := fun Y => (F Y).adjugate.transpose
  have hU (Y) : DifferentiableAt ℝ U (S Y) := differentiableAt_pi.mpr (hu Y)
  have hd (k) : Differentiable ℝ (u k) := fun Y => (hu Y k).comp Y (hs Y)
  have hc (i j) : Differentiable ℝ (fun Y => C Y i j) := by
    have hF (a b : Fin 3) : Differentiable ℝ (fun Y => F Y a b) :=
      (contDiff_partial (hχ a) (k := 1) (by norm_num) b).differentiable one_ne_zero
    fin_cases i <;> fin_cases j <;> simp [C, Matrix.adjugate_fin_three] <;> fun_prop
  have chain (k j) : partialDeriv (u k) j X =
      ∑ l, partialDeriv (partialDeriv W k) l (S X) *
        partialDeriv (fun Y => S Y l) j X :=
    congrArg (fun A : Tensor 3 => A k j) (deformationGradient_comp (hs X) (hU X))
  have he : (fun Y => rivlinNominal W (-(p Y)) (F Y)) =
      fun Y => (∑ k, u k Y • T k Y) + p Y • C Y :=
    funext fun Y => rivlin_nominal_expansion (hw Y) (p Y)
  rw [he]
  have split : tensorDivergence (fun Y => (∑ k, u k Y • T k Y) + p Y • C Y) X i =
      (∑ k, tensorDivergence (fun Y => u k Y • T k Y) X i) +
        tensorDivergence (fun Y => p Y • C Y) X i := by
    have h (k j) : Differentiable ℝ (fun Y => u k Y * T k Y i j) :=
      (hd k).mul (ht k i j)
    have g (j) : Differentiable ℝ (fun Y => p Y * C Y i j) := hp.mul (hc i j)
    simp only [Fin.sum_univ_three]
    simp only [tensorDivergence, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    have ha : Differentiable ℝ (fun Y => u 0 Y * T 0 Y i j + u 1 Y * T 1 Y i j) := (h 0 j).add (h 1 j)
    have hb : Differentiable ℝ (fun Y => u 0 Y * T 0 Y i j + u 1 Y * T 1 Y i j + u 2 Y * T 2 Y i j) := ha.add (h 2 j)
    rw [partial_add hb (g j),
      partial_add ha (h 2 j), partial_add (h 0 j) (h 1 j)]
  have zeroC : tensorDivergence C X i = 0 :=
    congrFun (tensorDivergence_cofactor_deformationGradient χ hχ X) i
  rw [split, weighted_div p C hp hc, zeroC, mul_zero, zero_add]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [weighted_div _ _ (hd k) (ht k)]
  simp only [chain]
  rfl

end LeanSolid.ContinuumMechanics.Hyperelasticity
