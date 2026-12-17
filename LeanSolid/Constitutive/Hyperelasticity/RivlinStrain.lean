module

public import LeanSolid.ContinuumMechanics.Theorems
public import LeanSolid.ContinuumMechanics.Invariants
import Mathlib.Tactic.FinCases
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Rivlin (1948), Part IV, §2, p. 380. Direction cosines and the six
coefficients of the material strain quadratic form in orthonormal coordinates. -/

@[expose] public section
noncomputable section
namespace LeanSolid.ContinuumMechanics.Hyperelasticity
open LeanSolid.Math
open scoped Matrix

/-- Length of a Cartesian line element, in either configuration. -/
def elementLength (d : Vector 3) : ℝ := Real.sqrt (dotProduct d d)

/-- Direction cosines of a nonzero element in its own Cartesian frame.
At zero the algebraic value has no interpretation as a direction. -/
def elementDirection (d : Vector 3) : Vector 3 := (elementLength d)⁻¹ • d

theorem elementLength_sq (d : Vector 3) : elementLength d ^ 2 = dotProduct d d := by
  apply Real.sq_sqrt
  simp only [dotProduct, Fin.sum_univ_three, ← pow_two]
  positivity

/-- Equations (2.1) and (2.3), in current and reference components respectively. -/
theorem elementDirection_apply (d : Vector 3) (i : Fin 3) :
    elementDirection d i = d i / elementLength d := by
  simp [elementDirection, div_eq_mul_inv, mul_comm]

theorem elementDirection_unit {d : Vector 3} (hd : elementLength d ≠ 0) :
    dotProduct (elementDirection d) (elementDirection d) = 1 := by
  rw [elementDirection, smul_dotProduct, dotProduct_smul, ← elementLength_sq,
    smul_eq_mul, smul_eq_mul]
  field_simp

/-- Equation (2.2) for the differential of the placement. -/
theorem rivlin_line_differential {χ : Vector 3 → Vector 3} {X : Vector 3}
    (hχ : DifferentiableAt ℝ χ X) (d : Vector 3) :
    fderiv ℝ χ X d = deformationGradient χ X *ᵥ d := by
  rw [deformationGradient_eq_toMatrix hχ]
  simp

/-- Equation (2.4) in vector form. -/
theorem rivlin_direction_change (F : Tensor 3) {d : Vector 3} (hd : elementLength d ≠ 0) :
    elementDirection (F *ᵥ d) =
      (elementLength d / elementLength (F *ᵥ d)) • (F *ᵥ elementDirection d) := by
  rw [elementDirection, elementDirection, Matrix.mulVec_smul, smul_smul,
    div_mul_eq_mul_div, mul_inv_cancel₀ hd, one_div]

/-- Equation (2.5) with C = FᵀF. -/
theorem rivlin_length_ratio (F : Tensor 3) (d : Vector 3) :
    (elementLength (F *ᵥ d) / elementLength d)^2 =
      dotProduct (elementDirection d) (rightCauchyGreen F *ᵥ elementDirection d) := by
  rw [div_pow, elementLength_sq, elementDirection, Matrix.mulVec_smul, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, smul_eq_mul, rightCauchyGreen, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec d F.transpose, Matrix.vecMul_transpose, div_eq_mul_inv, ← inv_pow]
  ring

/-- Equation (2.6). The three mixed coefficients are twice the corresponding
off-diagonal Green strain components, in the order yz, zx, xy. -/
theorem rivlin_six_strains (F : Tensor 3) {d : Vector 3} (hd : elementLength d ≠ 0) :
    let E := greenStrain F
    let u := elementDirection d
    ((elementLength (F *ᵥ d) / elementLength d)^2 - 1) / 2 =
      E 0 0 * u 0^2 + E 1 1 * u 1^2 + E 2 2 * u 2^2 +
      2 * E 1 2 * u 1 * u 2 + 2 * E 2 0 * u 2 * u 0 + 2 * E 0 1 * u 0 * u 1 := by
  dsimp only
  rw [rivlin_length_ratio, ← elementDirection_unit hd]
  simp [greenStrain, rightCauchyGreen, Matrix.mul_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_three]
  ring


/-- Relative extension of the initially unit material line along basis vector i.
The i-th column of F gives its current Cartesian components. -/
def lineExtension (F : Tensor 3) (i : Fin 3) : ℝ := elementLength (F.col i) - 1

/-- Cosine of the current included angle of two initially orthogonal lines
(i ≠ j), equal to the sine of the signed decrease of their right angle.
Both columns must be nonzero for the angle interpretation. -/
def lineAngleCos (F : Tensor 3) (i j : Fin 3) : ℝ :=
  dotProduct (elementDirection (F.col i)) (elementDirection (F.col j))

theorem rivlin_normal_extension (F : Tensor 3) (i : Fin 3) :
    greenStrain F i i = lineExtension F i + (lineExtension F i)^2 / 2 := by
  have h : elementLength (F.col i)^2 = rightCauchyGreen F i i := by
    rw [elementLength_sq]
    rfl
  simp only [greenStrain, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply_eq,
    smul_eq_mul, lineExtension, ← h]
  ring

theorem rivlin_mixed_angle (F : Tensor 3) {i j : Fin 3} (hij : i ≠ j)
    (hi : elementLength (F.col i) ≠ 0) (hj : elementLength (F.col j) ≠ 0) :
    2 * greenStrain F i j =
      (1 + lineExtension F i) * (1 + lineExtension F j) * lineAngleCos F i j := by
  have h : dotProduct (F.col i) (F.col j) = rightCauchyGreen F i j := rfl
  rw [lineAngleCos, elementDirection, elementDirection, smul_dotProduct, dotProduct_smul, h]
  simp only [greenStrain, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply_ne hij,
    smul_eq_mul, lineExtension, add_sub_cancel, sub_zero]
  field_simp


theorem rivlin_extension_recovery (F : Tensor 3) (i : Fin 3) :
    lineExtension F i = Real.sqrt (1 + 2 * greenStrain F i i) - 1 := by
  rw [rivlin_normal_extension, lineExtension]
  have h (a : ℝ) : 1 + 2 * (a - 1 + (a - 1)^2 / 2) = a^2 := by ring
  rw [h, elementLength, Real.sqrt_sq (Real.sqrt_nonneg _)]


/-- Invariants of C = 1 + 2E as functions of those of Green strain E. -/
def strainToC (v : Vector 3) : Vector 3 :=
  ![3 + 2 * v 0, 3 + 4 * v 0 + 4 * v 1, 1 + 2 * v 0 + 4 * v 1 + 8 * v 2]

/-- Inverse conversion, using the tensorial off-diagonal strain components. -/
def cToStrain (v : Vector 3) : Vector 3 :=
  ![(v 0 - 3) / 2, (v 1 - 2 * v 0 + 3) / 4, (v 2 - v 1 + v 0 - 1) / 8]

theorem rivlin_strain_invariants (F : Tensor 3) :
    principalInvariants (greenStrain F) = cToStrain (principalInvariants (rightCauchyGreen F)) := by
  ext i
  fin_cases i <;>
    simp [principalInvariants, greenStrain, cToStrain, invariant₁, invariant₂, invariant₃,
      Matrix.trace, Matrix.mul_apply, Fin.sum_univ_three, Matrix.det_fin_three] <;> ring

theorem rivlin_C_invariants (F : Tensor 3) :
    principalInvariants (rightCauchyGreen F) = strainToC (principalInvariants (greenStrain F)) := by
  rw [rivlin_strain_invariants]
  ext i
  fin_cases i <;> simp [strainToC, cToStrain] <;> ring

theorem rivlin_strain_constraint (F : Tensor 3) (hj : jacobian F = 1) :
    let E := greenStrain F
    invariant₁ E + 2 * invariant₂ E + 4 * invariant₃ E = 0 := by
  have h := congrFun (rivlin_C_invariants F) 2
  simp [principalInvariants, strainToC, invariant₃_rightCauchyGreen, hj] at h
  dsimp only
  linear_combination -h / 2

end LeanSolid.ContinuumMechanics.Hyperelasticity
