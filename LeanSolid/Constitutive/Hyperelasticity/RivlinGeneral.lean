module

public import LeanSolid.Constitutive.Hyperelasticity.RivlinShear
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Rivlin (1948), Part IV. General invariant energies per reference volume.
The pressure multiplier is zero in the compressible application. For incompressible
materials the third derivative of an ambient extension shifts the pressure. -/

@[expose] public section

open LeanSolid.Math
open scoped Matrix
namespace LeanSolid.ContinuumMechanics.Hyperelasticity

theorem rivlin_invariant_piola {W : Vector 3 → ℝ} {F : Tensor 3}
    (hW : DifferentiableAt ℝ W (principalInvariants (rightCauchyGreen F))) (p : ℝ) :
    firstPiolaStress (constrainedEnergy (fun A => invariantEnergy W (rightCauchyGreen A)) p) F =
      F * invariantSecondPiola (rightCauchyGreen F)
        (fun i => partialDeriv W i (principalInvariants (rightCauchyGreen F))) -
        p • F.adjugate.transpose :=
  (hasEnergyGradient_constrainedEnergy
    (hasEnergyGradient_rightCauchyGreen (hasEnergyGradient_invariantEnergy hW)
      (invariantGradient_transpose _ _ (rightCauchyGreen_transpose F))) p).eq_energyGradient

theorem rivlin_shear_components (γ p : ℝ) (w : Vector 3) :
    let F := simpleShearGradient γ
    let d := 2 * (w 0 + 2 * w 1 + w 2) - p
    let τ := 2 * (w 0 + w 1) * γ
    F * invariantSecondPiola (rightCauchyGreen F) w - p • F.adjugate.transpose =
      !![d, τ, 0; (p - 2 * (w 1 + w 2)) * γ, d, 0; 0, 0, d + 2 * w 1 * γ^2] := by
  dsimp only
  have hC : rightCauchyGreen (simpleShearGradient γ) =
      !![1, γ, 0; γ, 1 + γ^2, 0; 0, 0, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [simpleShearGradient, rightCauchyGreen, Matrix.mul_apply, Fin.sum_univ_three, pow_two,
        add_comm]
  have hAdj : (simpleShearGradient γ).adjugate.transpose =
      !![1, 0, 0; -γ, 1, 0; 0, 0, 1] := by
    rw [simpleShearGradient, Matrix.adjugate_fin_three_of]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [hC, hAdj]
  unfold invariantSecondPiola invariantGradient
  rw [Matrix.adjugate_fin_three_of]
  ext i j
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.add_apply,
    Matrix.transpose_apply, smul_eq_mul, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp [simpleShearGradient, Matrix.one_apply] <;> ring

/-- Derivatives with respect to the three invariants at a shear of amount γ. -/
noncomputable def shearPartials (W : Vector 3 → ℝ) (γ : ℝ) : Vector 3 :=
  fun i => partialDeriv W i (principalInvariants (rightCauchyGreen (simpleShearGradient γ)))

/-- Force per reference area on either orientation of each cuboid face.
Set p = 0 for compressible response. -/
theorem rivlin_general_faceTraction {W : Vector 3 → ℝ} {γ : ℝ}
    (hW : DifferentiableAt ℝ W (principalInvariants (rightCauchyGreen (simpleShearGradient γ))))
    (p s : ℝ) (j : Fin 3) :
    let w := shearPartials W γ
    let d := 2 * (w 0 + 2 * w 1 + w 2) - p
    let τ := 2 * (w 0 + w 1) * γ
    let P := firstPiolaStress (constrainedEnergy (fun A => invariantEnergy W
      (rightCauchyGreen A)) p) (simpleShearGradient γ)
    nominalTraction P (s • Pi.single j 1) =
      s • (!![d, τ, 0; (p - 2 * (w 1 + w 2)) * γ, d, 0; 0, 0, d + 2 * w 1 * γ^2]).col j := by
  dsimp only
  rw [rivlin_invariant_piola hW, rivlin_shear_components, nominalTraction,
    Matrix.mulVec_smul, Matrix.mulVec_single_one]
  rfl

theorem rivlin_general_cauchy {W : Vector 3 → ℝ} {γ : ℝ}
    (hW : DifferentiableAt ℝ W (principalInvariants (rightCauchyGreen (simpleShearGradient γ))))
    (p : ℝ) :
    let w := shearPartials W γ
    let d := 2 * (w 0 + 2 * w 1 + w 2) - p
    let τ := 2 * (w 0 + w 1) * γ
    let F := simpleShearGradient γ
    cauchyFromPiola F (firstPiolaStress (constrainedEnergy (fun A => invariantEnergy W
      (rightCauchyGreen A)) p) F) =
      !![d + τ * γ, τ, 0; τ, d, 0; 0, 0, d + 2 * w 1 * γ^2] := by
  dsimp only
  rw [rivlin_invariant_piola hW, rivlin_shear_components, cauchyFromPiola,
    jacobian_simpleShearGradient, inv_one, one_smul]
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp [shearPartials, simpleShearGradient]

  ring

/-- The first normal stress difference is independent of the pressure. -/
theorem rivlin_general_normal_difference {W : Vector 3 → ℝ} {γ : ℝ}
    (hW : DifferentiableAt ℝ W (principalInvariants (rightCauchyGreen (simpleShearGradient γ))))
    (p : ℝ) :
    let F := simpleShearGradient γ
    let σ := cauchyFromPiola F (firstPiolaStress (constrainedEnergy (fun A => invariantEnergy W
      (rightCauchyGreen A)) p) F)
    σ 0 0 - σ 1 1 = γ * σ 0 1 := by
  dsimp only
  rw [rivlin_general_cauchy hW]
  simp [mul_comm]

/-- The compressible energy has no Lagrange multiplier. -/
theorem rivlin_compressible_faceTraction {W : Vector 3 → ℝ} {γ : ℝ}
    (hW : DifferentiableAt ℝ W (principalInvariants (rightCauchyGreen (simpleShearGradient γ))))
    (s : ℝ) (j : Fin 3) :
    let w := shearPartials W γ
    let d := 2 * (w 0 + 2 * w 1 + w 2)
    let τ := 2 * (w 0 + w 1) * γ
    let P := firstPiolaStress (fun A => invariantEnergy W
      (rightCauchyGreen A)) (simpleShearGradient γ)
    nominalTraction P (s • Pi.single j 1) =
      s • (!![d, τ, 0; -(2 * (w 1 + w 2)) * γ, d, 0; 0, 0, d + 2 * w 1 * γ^2]).col j := by
  have he : constrainedEnergy (fun A => invariantEnergy W (rightCauchyGreen A)) 0 =
      (fun A => invariantEnergy W (rightCauchyGreen A)) := by
    funext A
    simp [constrainedEnergy]
  simpa only [he, sub_zero, zero_sub] using rivlin_general_faceTraction hW 0 s j

theorem rivlin_shear_invariants (γ : ℝ) :
    principalInvariants (rightCauchyGreen (simpleShearGradient γ)) =
      ![3 + γ^2, 3 + γ^2, 1] := by
  unfold principalInvariants
  rw [invariant₃_rightCauchyGreen, jacobian_simpleShearGradient]
  simp [invariant₁, invariant₂, rightCauchyGreen, simpleShearGradient, Matrix.trace,
    Matrix.mul_apply, Fin.sum_univ_three]
  constructor <;> ring

/-- Choose the constraint multiplier to make the normal traction on the shear plane zero.
Only the tangential derivatives of the energy on I₃ = 1 survive. -/
theorem rivlin_incompressible_cauchy {W : Vector 3 → ℝ} {γ : ℝ}
    (hW : DifferentiableAt ℝ W (principalInvariants (rightCauchyGreen (simpleShearGradient γ)))) :
    let w := shearPartials W γ
    let p := 2 * (w 0 + 2 * w 1 + w 2)
    let τ := 2 * (w 0 + w 1) * γ
    let F := simpleShearGradient γ
    cauchyFromPiola F (firstPiolaStress (constrainedEnergy (fun A => invariantEnergy W
      (rightCauchyGreen A)) p) F) =
      !![τ * γ, τ, 0; τ, 0, 0; 0, 0, 2 * w 1 * γ^2] := by
  dsimp only
  rw [rivlin_general_cauchy hW]
  simp

end LeanSolid.ContinuumMechanics.Hyperelasticity
