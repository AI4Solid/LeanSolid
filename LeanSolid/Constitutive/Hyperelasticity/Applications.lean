module

public import LeanSolid.Constitutive.Hyperelasticity.Incompressible
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

namespace LeanSolid.ContinuumMechanics.Hyperelasticity

open LeanSolid.Math

noncomputable section

/-- The in-plane nominal/cauchy solution with zero transverse traction is obtained
by subtracting the third unconstrained principal Cauchy stress as pressure. -/
theorem biaxial_mooneyRivlin (c₁ c₂ x y z p : ℝ) (hJ : x * y * z = 1) :
    let F : Tensor 3 := Matrix.diagonal ![x, y, z]
    let σ := cauchyFromPiola F (firstPiolaStress
      (constrainedEnergy (fun A => mooneyRivlinEnergy c₁ c₂ (rightCauchyGreen A)) p) F)
    (σ 2 2 = 0 ↔ p = 2 * (c₁ + c₂ * (x ^ 2 + y ^ 2)) * z ^ 2) ∧
      (σ 2 2 = 0 → σ 0 0 = 2 * (c₁ + c₂ * y ^ 2) * (x ^ 2 - z ^ 2) ∧
        σ 1 1 = 2 * (c₁ + c₂ * x ^ 2) * (y ^ 2 - z ^ 2)) := by
  dsimp only
  have hd : jacobian (Matrix.diagonal (![x, y, z] : Vector 3)) = 1 := by
    simpa [jacobian, Matrix.det_diagonal, Fin.prod_univ_succ, mul_assoc] using hJ
  rw [mooneyRivlin_cauchy _ _ _ _ hd]
  have hb : leftCauchyGreen (Matrix.diagonal (![x, y, z] : Vector 3)) =
      Matrix.diagonal ![x ^ 2, y ^ 2, z ^ 2] := by
    rw [leftCauchyGreen, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    fin_cases i <;> simp [pow_two]
  rw [hb]
  simp [Matrix.trace_diagonal, Fin.sum_univ_succ, Matrix.diagonal_mul_diagonal, smul_eq_mul]
  constructor
  · constructor <;> intro h <;> linear_combination (norm := ring) -h
  · intro h
    constructor <;> linear_combination h

/-- Thin spherical membrane pressure from the equibiaxial Mooney–Rivlin stress,
isochoric thickness, and the spherical membrane force balance. -/
theorem mooneyRivlin_balloon_pressure (c₁ c₂ H R stretch : ℝ)
    (hR : R ≠ 0) (hs : stretch ≠ 0) :
    let hoop := 2 * (c₁ + c₂ * stretch ^ 2) * (stretch ^ 2 - 1 / stretch ^ 4)
    let thickness := H / stretch ^ 2
    let radius := R * stretch
    2 * hoop * thickness / radius =
      (4 * H / R) * (1 / stretch - 1 / stretch ^ 7) * (c₁ + c₂ * stretch ^ 2) := by
  dsimp only
  field_simp
  ring

end

end LeanSolid.ContinuumMechanics.Hyperelasticity
