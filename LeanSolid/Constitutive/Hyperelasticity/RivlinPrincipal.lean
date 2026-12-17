module

public import LeanSolid.Constitutive.Hyperelasticity.RivlinMotion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

/-! Principal loading experiments for the invariant energy law in Rivlin (1948),
Part IV. Spatial principal stresses use current area. The deductions concern
pointwise identification and do not assume a parametric material model. -/

@[expose] public section
noncomputable section
namespace LeanSolid.ContinuumMechanics.Hyperelasticity
open LeanSolid.Math
open scoped Matrix

/-- Diagonal entries of the left Cauchy–Green tensor in principal axes are
the squared principal stretches. The material axes need not be principal. -/
theorem rivlin_principal_stress {F : Tensor 3} {W : Vector 3 → ℝ} {b : Vector 3}
    (hw : DifferentiableAt ℝ W (principalInvariants (rightCauchyGreen F)))
    (hj : jacobian F ≠ 0) (hb : leftCauchyGreen F = Matrix.diagonal b) (p : ℝ) (i : Fin 3) :
    let w := fun j => partialDeriv W j (principalInvariants (rightCauchyGreen F))
    let J := jacobian F
    let σ := rivlinStress W p F
    J * (σ i i + p) / 2 =
      b i * (w 0 + (b 0 + b 1 + b 2 - b i) * w 1) + J^2 * w 2 := by
  dsimp only
  rw [rivlin_spatial_law hw hj, hb]
  simp [Matrix.trace, Fin.sum_univ_three, Matrix.diagonal_mul_diagonal]
  field_simp

/-- Half the difference of Kirchhoff principal stresses divided by the
difference of the squared stretches, for a distinct pair. -/
def principalSlope (J : ℝ) (σ : Tensor 3) (b : Vector 3) (i j : Fin 3) : ℝ :=
  J * (σ i i - σ j j) / (2 * (b i - b j))

theorem rivlin_principal_slope {F : Tensor 3} {W : Vector 3 → ℝ} {b : Vector 3}
    (hw : DifferentiableAt ℝ W (principalInvariants (rightCauchyGreen F)))
    (hj : jacobian F ≠ 0) (hb : leftCauchyGreen F = Matrix.diagonal b) (p : ℝ)
    (i j : Fin 3) (hne : b i ≠ b j) :
    let w := fun l => partialDeriv W l (principalInvariants (rightCauchyGreen F))
    principalSlope (jacobian F) (rivlinStress W p F) b i j =
      w 0 + (b 0 + b 1 + b 2 - b i - b j) * w 1 := by
  dsimp only
  have hi := rivlin_principal_stress hw hj hb p i
  have hj' := rivlin_principal_stress hw hj hb p j
  dsimp only at hi hj'
  unfold principalSlope
  apply (div_eq_iff (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) (sub_ne_zero.mpr hne))).mpr
  linear_combination 2 * hi - 2 * hj'



/-- Three distinct squared stretches allow recovery of the first two invariant
derivatives from principal stress differences. The constraint multiplier cancels. -/
theorem rivlin_principal_identification {F : Tensor 3} {W : Vector 3 → ℝ} {b : Vector 3}
    (hw : DifferentiableAt ℝ W (principalInvariants (rightCauchyGreen F)))
    (hj : jacobian F ≠ 0) (hb : leftCauchyGreen F = Matrix.diagonal b) (p : ℝ)
    (h01 : b 0 ≠ b 1) (h02 : b 0 ≠ b 2) (h21 : b 2 ≠ b 1) :
    let w := fun l => partialDeriv W l (principalInvariants (rightCauchyGreen F))
    let m := principalSlope (jacobian F) (rivlinStress W p F) b
    let second := (m 0 1 - m 0 2) / (b 2 - b 1)
    w 1 = second ∧ w 0 = m 0 1 - b 2 * second := by
  dsimp only
  rw [rivlin_principal_slope hw hj hb p 0 1 h01, rivlin_principal_slope hw hj hb p 0 2 h02]
  have hd := sub_ne_zero.mpr h21
  constructor <;> field_simp <;> ring

/-- With known pressure (in particular zero for compressible response), one
absolute principal stress then determines the third invariant derivative. -/
theorem rivlin_third_identification {F : Tensor 3} {W : Vector 3 → ℝ} {b : Vector 3}
    (hw : DifferentiableAt ℝ W (principalInvariants (rightCauchyGreen F)))
    (hj : jacobian F ≠ 0) (hb : leftCauchyGreen F = Matrix.diagonal b) (p : ℝ) :
    let w := fun l => partialDeriv W l (principalInvariants (rightCauchyGreen F))
    let J := jacobian F
    let σ := rivlinStress W p F
    w 2 = (J * (σ 0 0 + p) / 2 - b 0 * (w 0 + (b 1 + b 2) * w 1)) / J^2 := by
  dsimp only
  rw [rivlin_principal_stress hw hj hb p 0]
  apply (eq_div_iff (pow_ne_zero 2 hj)).mpr
  ring


/-- At unit volume the third derivative is not independently observable.
Two ambient extensions with equal tangential derivatives give identical
Cauchy stress after a pressure adjustment. -/
theorem rivlin_extension_independence {F : Tensor 3} {W V : Vector 3 → ℝ}
    (hw : DifferentiableAt ℝ W (principalInvariants (rightCauchyGreen F)))
    (hv : DifferentiableAt ℝ V (principalInvariants (rightCauchyGreen F)))
    (hj : jacobian F = 1)
    (h0 : partialDeriv W 0 (principalInvariants (rightCauchyGreen F)) =
      partialDeriv V 0 (principalInvariants (rightCauchyGreen F)))
    (h1 : partialDeriv W 1 (principalInvariants (rightCauchyGreen F)) =
      partialDeriv V 1 (principalInvariants (rightCauchyGreen F))) (p : ℝ) :
    let I := principalInvariants (rightCauchyGreen F)
    rivlinStress W p F = rivlinStress V (p + 2 * (partialDeriv V 2 I - partialDeriv W 2 I)) F := by
  have hn : jacobian F ≠ 0 := by rw [hj]; exact one_ne_zero
  dsimp only
  rw [rivlin_spatial_law hw hn, rivlin_spatial_law hv hn, hj]
  ext i j
  simp only [h0, h1, inv_one, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  ring


/-- Equations (6.4)–(6.5). The third principal direction is traction-free.
No division by stretch differences is required, so equal stretches are allowed. -/
theorem rivlin_biaxial {F : Tensor 3} {W : Vector 3 → ℝ} {b : Vector 3}
    (hw : DifferentiableAt ℝ W (principalInvariants (rightCauchyGreen F)))
    (hj : jacobian F ≠ 0) (hb : leftCauchyGreen F = Matrix.diagonal b) (p : ℝ)
    (hz : rivlinStress W p F 2 2 = 0) :
    let w := fun l => partialDeriv W l (principalInvariants (rightCauchyGreen F))
    let J := jacobian F
    let σ := rivlinStress W p F
    b 2 = J^2 / (b 0 * b 1) ∧
    σ 0 0 = 2 / J * (b 0 - b 2) * (w 0 + b 1 * w 1) ∧
    σ 1 1 = 2 / J * (b 1 - b 2) * (w 0 + b 0 * w 1) := by
  have hd := congrArg Matrix.det hb
  simp [leftCauchyGreen, Matrix.det_diagonal, Fin.prod_univ_three] at hd
  have hv : b 0 * b 1 * b 2 = jacobian F ^ 2 := by
    rw [← hd, pow_two]
    rfl
  have hp : b 0 * b 1 ≠ 0 :=
    left_ne_zero_of_mul (hv.symm ▸ pow_ne_zero 2 hj : b 0 * b 1 * b 2 ≠ 0)
  have h0 := rivlin_principal_stress hw hj hb p 0
  have h1 := rivlin_principal_stress hw hj hb p 1
  have h2 := rivlin_principal_stress hw hj hb p 2
  dsimp only at h0 h1 h2 ⊢
  rw [hz] at h2
  refine ⟨(eq_div_iff hp).mpr ((mul_comm _ _).trans hv), ?_, ?_⟩
  · field_simp
    linear_combination 2 * h0 - 2 * h2
  · field_simp
    linear_combination 2 * h1 - 2 * h2

/-- Section 7. A shear test alone gives the sum of two partials at nonzero shear. -/
theorem rivlin_linear_shear_iff {W : Vector 3 → ℝ} {γ : ℝ} (hg : γ ≠ 0)
    (hw : DifferentiableAt ℝ W ![3 + γ^2, 3 + γ^2, 1]) (p m : ℝ) :
    rivlinStress W p (simpleShearGradient γ) 0 1 = m * γ ↔
      shearPartials W γ 0 + shearPartials W γ 1 = m / 2 := by
  rw [← rivlin_shear_invariants γ] at hw
  rw [rivlinStress, rivlin_general_cauchy hw]
  change 2 * _ * γ = m * γ ↔ _
  rw [mul_left_inj' hg, eq_div_iff (by norm_num : (2 : ℝ) ≠ 0), mul_comm (2 : ℝ)]


/-- Stress from the two-parameter energy in a shear test with zero normal
stress on the shear plane. Components are Cartesian and per current area. -/
def shearTestStress (a b γ : ℝ) : Tensor 3 :=
  cauchyFromPiola (simpleShearGradient γ) (firstPiolaStress
    (constrainedEnergy (fun F => mooneyRivlinEnergy a b (rightCauchyGreen F))
      (2 * (a + 2 * b))) (simpleShearGradient γ))

/-- A concrete non-identifiability witness for §7. Even the entire shear
curve agrees for these two energies, but a transverse measurement separates them. -/
theorem rivlin_shear_test_ambiguity (a b : ℝ) (hne : a ≠ b) :
    (∀ γ, shearTestStress a b γ 0 1 = shearTestStress b a γ 0 1) ∧
    shearTestStress a b 1 2 2 ≠ shearTestStress b a 1 2 2 := by
  constructor
  · intro γ
    unfold shearTestStress
    rw [rivlin_simpleShear_cauchyStress, rivlin_simpleShear_cauchyStress]
    simp [add_comm]
  · unfold shearTestStress
    rw [rivlin_simpleShear_cauchyStress, rivlin_simpleShear_cauchyStress]
    simp [Ne.symm hne]

end LeanSolid.ContinuumMechanics.Hyperelasticity
