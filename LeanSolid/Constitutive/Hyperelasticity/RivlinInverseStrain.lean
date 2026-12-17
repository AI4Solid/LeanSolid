module

public import LeanSolid.Constitutive.Hyperelasticity.RivlinStrain
public import LeanSolid.ContinuumMechanics.Polar
public import LeanSolid.ContinuumMechanics.Area
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-! Rivlin (1948), Part IV, pp. 381–383, equations (2.7)–(2.17).
The spatial displacement gradient is taken in current coordinates.
Off-diagonal coefficients in the paper are twice tensor entries. -/

@[expose] public section
noncomputable section
namespace LeanSolid.ContinuumMechanics.Hyperelasticity
open LeanSolid.Math
open scoped Matrix

theorem rivlin_inverse_metric (F : Tensor 3) :
    (leftCauchyGreen F)⁻¹ = rightCauchyGreen F⁻¹ := by
  rw [leftCauchyGreen, Matrix.mul_inv_rev, rightCauchyGreen, Matrix.transpose_nonsing_inv]

theorem rivlin_almansi_displacement (F G : Tensor 3) (hg : F⁻¹ = 1 - G) :
    almansiStrain F = symPart G - (1 / 2 : ℝ) • (G.transpose * G) := by
  rw [almansiStrain, rivlin_inverse_metric, hg, rightCauchyGreen, Matrix.transpose_sub,
    Matrix.transpose_one, Matrix.sub_mul, one_mul, Matrix.mul_sub, mul_one, symPart]
  module

theorem rivlin_almansi_length (F : Tensor 3) {d : Vector 3} (hd : elementLength d ≠ 0) :
    let n := elementDirection d
    (1 - (elementLength (F⁻¹ *ᵥ d) / elementLength d)^2) / 2 =
      dotProduct n (almansiStrain F *ᵥ n) := by
  dsimp only
  rw [rivlin_length_ratio, almansiStrain, rivlin_inverse_metric, Matrix.smul_mulVec,
    Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_smul, dotProduct_sub,
    elementDirection_unit hd, smul_eq_mul]
  ring

theorem rivlin_inverse_cofactor (F : Tensor 3) (hj : jacobian F ≠ 0) :
    (leftCauchyGreen F)⁻¹ =
      (jacobian F ^ 2)⁻¹ • (F.adjugate.transpose * F.adjugate) := by
  have h := cofactor_eq_jacobian_smul_invTranspose F hj
  have ha := congrArg Matrix.transpose h
  rw [Matrix.transpose_transpose, Matrix.transpose_smul, Matrix.transpose_transpose] at ha
  rw [rivlin_inverse_metric, rightCauchyGreen, h, ha, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul (jacobian F) (jacobian F), ← pow_two, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ hj), one_smul]

theorem rivlin_spatial_minors (F : Tensor 3) (hj : jacobian F ≠ 0) :
    1 - (2 : ℝ) • almansiStrain F = (jacobian F ^ 2)⁻¹ • (leftCauchyGreen F).adjugate := by
  rw [almansiStrain, smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul,
    sub_sub_cancel, rivlin_inverse_cofactor F hj, leftCauchyGreen,
    Matrix.adjugate_mul_distrib, Matrix.adjugate_transpose]

theorem rivlin_spatial_minors_inverse (F : Tensor 3) (hj : jacobian F ≠ 0) :
    leftCauchyGreen F = jacobian F ^ 2 • (1 - (2 : ℝ) • almansiStrain F).adjugate := by
  let B := leftCauchyGreen F
  have hd : B.det = jacobian F ^ 2 := by
    rw [show B = F * F.transpose by rfl, Matrix.det_mul, Matrix.det_transpose, pow_two]
    rfl
  have hu : IsUnit B.det := isUnit_iff_ne_zero.mpr (hd ▸ pow_ne_zero 2 hj)
  rw [almansiStrain, smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul,
    sub_sub_cancel, ← hd]
  change B = B.det • B⁻¹.adjugate
  have he : B⁻¹.adjugate = B⁻¹.det • B := by
    calc
      _ = (B * B⁻¹) * B⁻¹.adjugate := by rw [Matrix.mul_nonsing_inv B hu, one_mul]
      _ = _ := by rw [Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.mul_smul, mul_one]
  rw [he, smul_smul, mul_comm, Matrix.det_nonsing_inv_mul_det _ hu, one_smul]


theorem rivlin_trace_adjugate (A : Tensor 3) : A.adjugate.trace = invariant₂ A := by
  simp [Matrix.adjugate_fin_three, Matrix.trace, invariant₂, Matrix.mul_apply,
    Fin.sum_univ_three]
  ring

/-- Equation (3.7) for any invertible three-dimensional matrix. -/
theorem rivlin_reciprocal_invariants (A : Tensor 3) (ha : A.det ≠ 0) :
    principalInvariants A⁻¹ =
      ![invariant₂ A / invariant₃ A, invariant₁ A / invariant₃ A, 1 / invariant₃ A] := by
  have hu : IsUnit A.det := isUnit_iff_ne_zero.mpr ha
  have hd : A⁻¹.det = 1 / A.det :=
    (eq_div_iff ha).mpr (Matrix.det_nonsing_inv_mul_det A hu)
  have he : A⁻¹.adjugate = A⁻¹.det • A := by
    calc
      _ = (A * A⁻¹) * A⁻¹.adjugate := by rw [Matrix.mul_nonsing_inv A hu, one_mul]
      _ = _ := by rw [Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.mul_smul, mul_one]
  have hf : A.adjugate = A.det • A⁻¹ := by
    calc
      _ = (A⁻¹ * A) * A.adjugate := by rw [Matrix.nonsing_inv_mul A hu, one_mul]
      _ = _ := by rw [Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.mul_smul, mul_one]
  unfold principalInvariants invariant₁ invariant₃
  rw [← rivlin_trace_adjugate, ← rivlin_trace_adjugate, he, hf, Matrix.trace_smul,
    Matrix.trace_smul, hd, smul_eq_mul, smul_eq_mul]
  congr 1
  · field_simp
  · congr 1
    ring

theorem rivlin_left_right_invariants (F : Tensor 3) :
    principalInvariants (leftCauchyGreen F) = principalInvariants (rightCauchyGreen F) := by
  have h : (F * F.transpose * (F * F.transpose)).trace =
      (F.transpose * F * (F.transpose * F)).trace := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm F]
    simp only [Matrix.mul_assoc]
  simp only [principalInvariants, invariant₁, invariant₂, invariant₃, leftCauchyGreen,
    rightCauchyGreen, Matrix.trace_mul_comm F F.transpose, h, Matrix.det_mul,
    Matrix.det_transpose]

end LeanSolid.ContinuumMechanics.Hyperelasticity
