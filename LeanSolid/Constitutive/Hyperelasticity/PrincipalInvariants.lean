module

public import LeanSolid.ContinuumMechanics.Invariants
public import LeanSolid.ContinuumMechanics.Polar
public import LeanSolid.ContinuumMechanics.Area
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module
import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.FinCases

/-!
Three-dimensional invariant identities, principal frames and spectra shared by
Rivlin (1948), Part IV, §§2–3 and Ericksen (1955). Extracted from LeanSolid's
RivlinInverseStrain and RivlinAxes. The original names and hypotheses are retained.
-/

@[expose] public section
noncomputable section
namespace LeanSolid.ContinuumMechanics.Hyperelasticity
open LeanSolid.Math
open scoped Matrix

theorem rivlin_inverse_metric (F : Tensor 3) :
    (leftCauchyGreen F)⁻¹ = rightCauchyGreen F⁻¹ := by
  rw [leftCauchyGreen, Matrix.mul_inv_rev, rightCauchyGreen, Matrix.transpose_nonsing_inv]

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

/-- An orthonormal principal frame need not be unique for repeated stretches. -/
theorem rivlin_principal_frame (F : Tensor 3) (hj : jacobian F ≠ 0) :
    ∃ Q : Tensor 3, Q.transpose * Q = 1 ∧
      rightCauchyGreen F = conjugate Q (Matrix.diagonal (fun i => principalStretch F i ^ 2)) := by
  have h := (rightCauchyGreen_posDef F hj).isHermitian
  refine ⟨h.eigenvectorUnitary, ?_, ?_⟩
  · simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
      using h.eigenvectorUnitary.property.1
  · have hs := h.spectral_theorem
    have he : (fun i => principalStretch F i ^ 2) = h.eigenvalues := by
      funext i
      exact Real.sq_sqrt ((rightCauchyGreen_posDef F hj).eigenvalues_pos i).le
    rw [he]
    simpa [conjugate, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
      Function.comp_def] using hs

theorem rivlin_diagonal_invariants (b : Vector 3) :
    principalInvariants (Matrix.diagonal b) =
      ![b 0 + b 1 + b 2, b 1 * b 2 + b 2 * b 0 + b 0 * b 1, b 0 * b 1 * b 2] := by
  ext i
  fin_cases i <;> simp [principalInvariants, invariant₁, invariant₂, invariant₃,
    Matrix.trace, Matrix.diagonal_mul_diagonal, Matrix.det_diagonal, Fin.sum_univ_three,
    Fin.prod_univ_three]
  ring

open Polynomial

/-- The unordered squared principal stretches, reconstructed from invariant
data as real roots with multiplicities. Arbitrary nonphysical inputs need
not give three roots. -/
def rivlinSpectrum (v : Vector 3) : Multiset ℝ :=
  (X^3 - C (v 0) * X^2 + C (v 1) * X - C (v 2)).roots

theorem rivlin_spectrum_diagonal (b : Vector 3) :
    rivlinSpectrum (principalInvariants (Matrix.diagonal b)) =
      ({b 0, b 1, b 2} : Multiset ℝ) := by
  rw [rivlin_diagonal_invariants]
  let s : Multiset ℝ := {b 0, b 1, b 2}
  have he : (s.map (fun t => X - C t)).prod =
      X^3 - C (b 0 + b 1 + b 2) * X^2 + C (b 1 * b 2 + b 2 * b 0 + b 0 * b 1) * X -
        C (b 0 * b 1 * b 2) := by
    simp [s, map_add, map_mul]
    ring
  have h := roots_multiset_prod_X_sub_C s
  rw [he] at h
  exact h

end LeanSolid.ContinuumMechanics.Hyperelasticity
