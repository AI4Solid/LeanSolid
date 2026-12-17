module

public import LeanSolid.Constitutive.Hyperelasticity.RivlinStress
import Mathlib.Tactic.Ring

/-! Rivlin (1948), Part IV. Spatial form of the invariant stress law for
compressible and constrained isotropic materials in Cartesian coordinates. -/

@[expose] public section
noncomputable section
namespace LeanSolid.ContinuumMechanics.Hyperelasticity
open LeanSolid.Math
open scoped Matrix

theorem rivlin_cofactor_push (F : Tensor 3) :
    F * (rightCauchyGreen F).adjugate.transpose * F.transpose =
      jacobian F ^ 2 • (1 : Tensor 3) := by
  rw [Matrix.adjugate_transpose, rightCauchyGreen_transpose, rightCauchyGreen,
    Matrix.adjugate_mul_distrib, ← Matrix.mul_assoc, Matrix.mul_adjugate,
    Matrix.smul_mul, one_mul, Matrix.smul_mul, Matrix.adjugate_mul, Matrix.det_transpose,
    smul_smul, pow_two]
  rfl

/-- Push the material second Piola law to Kirchhoff stress. The polynomial
acts on the current space. The invariant derivatives are ordered I₁, I₂, I₃. -/
theorem rivlin_kirchhoff (F : Tensor 3) (w : Vector 3) :
    let B := leftCauchyGreen F
    F * invariantSecondPiola (rightCauchyGreen F) w * F.transpose =
      (2 : ℝ) • (w 0 • B + w 1 • (B.trace • B - B * B) +
        w 2 • (jacobian F ^ 2 • (1 : Tensor 3))) := by
  dsimp only
  unfold invariantSecondPiola invariantGradient
  rw [rightCauchyGreen_transpose]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_sub, Matrix.sub_mul, mul_one, rivlin_cofactor_push]
  unfold leftCauchyGreen rightCauchyGreen
  rw [Matrix.trace_mul_comm F.transpose F]
  simp only [Matrix.mul_assoc]

/-- The energy is measured per reference volume. Set p = 0 for compressible
materials. At J = 1 the isotropic w₃ term may be absorbed into the multiplier. -/
theorem rivlin_spatial_law {F : Tensor 3} {W : Vector 3 → ℝ}
    (hw : DifferentiableAt ℝ W (principalInvariants (rightCauchyGreen F)))
    (hj : jacobian F ≠ 0) (p : ℝ) :
    let B := leftCauchyGreen F
    let w := fun i => partialDeriv W i (principalInvariants (rightCauchyGreen F))
    rivlinStress W p F =
      (jacobian F)⁻¹ • ((2 : ℝ) • (w 0 • B + w 1 • (B.trace • B - B * B) +
        w 2 • (jacobian F ^ 2 • (1 : Tensor 3)))) - p • (1 : Tensor 3) := by
  dsimp only
  rw [rivlinStress, rivlin_invariant_piola hw, cauchyFromPiola_pressure _ _ _ hj,
    cauchyFromPiola, rivlin_kirchhoff]

end LeanSolid.ContinuumMechanics.Hyperelasticity
