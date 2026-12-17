module

public import LeanSolid.Constitutive.Hyperelasticity.RivlinInverseStrain
import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Rivlin (1948), Part IV, §3. An orthonormal principal frame exists
even when repeated principal stretches allow several choices of axes. -/

@[expose] public section
noncomputable section
namespace LeanSolid.ContinuumMechanics.Hyperelasticity
open LeanSolid.Math
open scoped Matrix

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

theorem rivlin_stretch_invariants (F : Tensor 3) (hj : jacobian F ≠ 0) :
    let b := fun i => principalStretch F i ^ 2
    principalInvariants (rightCauchyGreen F) =
      ![b 0 + b 1 + b 2, b 1 * b 2 + b 2 * b 0 + b 0 * b 1, b 0 * b 1 * b 2] := by
  obtain ⟨Q, ho, he⟩ := rivlin_principal_frame F hj
  rw [he, principalInvariants_conjugate Q _ ho, rivlin_diagonal_invariants]


/-- Secular determinant in terms of principal invariants, in the sign
convention det(A - t I) of (3.3) and (3.5). -/
theorem rivlin_secular (A : Tensor 3) (t : ℝ) :
    (A - t • (1 : Tensor 3)).det =
      invariant₃ A - t * invariant₂ A + t^2 * invariant₁ A - t^3 := by
  simp [Matrix.det_fin_three, invariant₁, invariant₂, invariant₃,
    Matrix.trace, Matrix.mul_apply, Fin.sum_univ_three]
  ring

theorem rivlin_secular_diagonal {A : Tensor 3} {b : Vector 3}
    (he : principalInvariants A = principalInvariants (Matrix.diagonal b)) (t : ℝ) :
    (A - t • (1 : Tensor 3)).det = ∏ i, (b i - t) := by
  have h1 : invariant₁ A = invariant₁ (Matrix.diagonal b) := congrFun he 0
  have h2 : invariant₂ A = invariant₂ (Matrix.diagonal b) := congrFun he 1
  have h3 : invariant₃ A = invariant₃ (Matrix.diagonal b) := congrFun he 2
  rw [rivlin_secular, h1, h2, h3, ← rivlin_secular]
  have hd : Matrix.diagonal b - t • (1 : Tensor 3) =
      Matrix.diagonal (fun i => b i - t) := by
    ext i j
    by_cases h : i = j <;> simp [h]
  rw [hd, Matrix.det_diagonal]

theorem rivlin_principal_roots (F : Tensor 3) (hj : jacobian F ≠ 0) (t : ℝ) :
    ((rightCauchyGreen F - t • (1 : Tensor 3)).det = 0 ↔
      ∃ i, principalStretch F i ^ 2 = t) ∧
    ((leftCauchyGreen F - t • (1 : Tensor 3)).det = 0 ↔
      ∃ i, principalStretch F i ^ 2 = t) := by
  obtain ⟨Q, ho, he⟩ := rivlin_principal_frame F hj
  have hc := congrArg principalInvariants he
  rw [principalInvariants_conjugate _ _ ho] at hc
  rw [rivlin_secular_diagonal hc, rivlin_secular_diagonal
    ((rivlin_left_right_invariants F).trans hc)]
  simp [Finset.prod_eq_zero_iff, sub_eq_zero]


/-- The transported principal directions, normalized by their stretches,
are orthonormal. The column order is inherited from the reference frame. -/
theorem rivlin_paired_axes (F : Tensor 3) (hj : jacobian F ≠ 0) :
    ∃ Q U : Tensor 3, Q.transpose * Q = 1 ∧ U.transpose * U = 1 ∧
      F * Q = U * Matrix.diagonal (principalStretch F) ∧
      F⁻¹ * U = Q * Matrix.diagonal (fun i => (principalStretch F i)⁻¹) := by
  obtain ⟨Q, ho, he⟩ := rivlin_principal_frame F hj
  let d := principalStretch F
  let D := Matrix.diagonal (fun i => (d i)⁻¹)
  have hn (i : Fin 3) : d i ≠ 0 := (principalStretch_pos F hj i).ne'
  have hD : D * Matrix.diagonal d = 1 := by
    unfold D
    rw [Matrix.diagonal_mul_diagonal]
    simp [hn]
  have hm : (F * Q).transpose * (F * Q) = Matrix.diagonal (fun i => d i ^ 2) := by
    rw [Matrix.transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc Q.transpose,
      ← rightCauchyGreen, he, conjugate, Matrix.mul_assoc Q.transpose, Matrix.mul_assoc _ Q.transpose Q, ho, mul_one,
      ← Matrix.mul_assoc, ho, one_mul]
  refine ⟨Q, F * Q * D, ho, ?_, ?_, ?_⟩
  · rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (F * Q).transpose,
      hm]
    unfold D
    rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    simp [pow_two, hn]
  · rw [Matrix.mul_assoc, hD, mul_one]
  · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul F (isUnit_iff_ne_zero.mpr hj), one_mul]


/-- Equation (3.1) for F and (3.2) for its inverse when the paired
frames are interchanged. The input vector lists principal coordinates. -/
theorem rivlin_principal_length {F Q U : Tensor 3} {d : Vector 3}
    (hu : U.transpose * U = 1) (hf : F * Q = U * Matrix.diagonal d) (v : Vector 3) :
    elementLength (F *ᵥ (Q *ᵥ v)) ^ 2 = ∑ i, d i ^ 2 * v i ^ 2 := by
  rw [elementLength_sq, Matrix.mulVec_mulVec, hf, ← Matrix.mulVec_mulVec]
  let w := Matrix.diagonal d *ᵥ v
  rw [Matrix.dotProduct_mulVec (U *ᵥ w) U, ← Matrix.mulVec_transpose,
    Matrix.mulVec_mulVec, hu, Matrix.one_mulVec]
  unfold w dotProduct
  apply Finset.sum_congr rfl
  intro i _
  simp [Matrix.mulVec_diagonal]
  ring



theorem rivlin_inverse_roots (F : Tensor 3) (hj : jacobian F ≠ 0) (t : ℝ) :
    ((leftCauchyGreen F)⁻¹ - t • (1 : Tensor 3)).det = 0 ↔
      ∃ i, (principalStretch F i ^ 2)⁻¹ = t := by
  let b := fun i => principalStretch F i ^ 2
  have he : principalInvariants (leftCauchyGreen F) = principalInvariants (Matrix.diagonal b) := by
    rw [rivlin_left_right_invariants, rivlin_stretch_invariants F hj, rivlin_diagonal_invariants]
  have hdet : (leftCauchyGreen F).det ≠ 0 := by
    rw [leftCauchyGreen, Matrix.det_mul, Matrix.det_transpose]
    exact mul_ne_zero hj hj
  have hd : (Matrix.diagonal b).det ≠ 0 := by
    have h3 : (leftCauchyGreen F).det = (Matrix.diagonal b).det := congrFun he 2
    rwa [← h3]
  have hh : principalInvariants (leftCauchyGreen F)⁻¹ =
      principalInvariants (Matrix.diagonal b)⁻¹ := by
    rw [rivlin_reciprocal_invariants _ hdet, rivlin_reciprocal_invariants _ hd]
    have h1 : invariant₁ (leftCauchyGreen F) = invariant₁ (Matrix.diagonal b) := congrFun he 0
    have h2 : invariant₂ (leftCauchyGreen F) = invariant₂ (Matrix.diagonal b) := congrFun he 1
    have h3 : invariant₃ (leftCauchyGreen F) = invariant₃ (Matrix.diagonal b) := congrFun he 2
    rw [h1, h2, h3]
  have hi : (Matrix.diagonal b)⁻¹ = Matrix.diagonal (fun i => (b i)⁻¹) := by
    apply Matrix.inv_eq_right_inv
    have hn (i : Fin 3) : b i ≠ 0 := pow_ne_zero 2 (principalStretch_pos F hj i).ne'
    rw [Matrix.diagonal_mul_diagonal]
    simp [hn]
  rw [hi] at hh
  rw [rivlin_secular_diagonal hh]
  simp [Finset.prod_eq_zero_iff, sub_eq_zero, b]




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

/-- Equation (4.1). An energy law depending on the unordered squared
stretches factors through the invariants, including repeated roots.
This representation alone makes no differentiability claim. -/
theorem rivlin_symmetric_energy (E : Multiset ℝ → ℝ) :
    ∃ W : Vector 3 → ℝ, ∀ F : Tensor 3, jacobian F ≠ 0 →
      W (principalInvariants (rightCauchyGreen F)) =
        E {principalStretch F 0 ^ 2, principalStretch F 1 ^ 2, principalStretch F 2 ^ 2} := by
  refine ⟨E ∘ rivlinSpectrum, fun F hj => ?_⟩
  obtain ⟨Q, ho, he⟩ := rivlin_principal_frame F hj
  rw [he, principalInvariants_conjugate Q _ ho, Function.comp_apply, rivlin_spectrum_diagonal]

end LeanSolid.ContinuumMechanics.Hyperelasticity
