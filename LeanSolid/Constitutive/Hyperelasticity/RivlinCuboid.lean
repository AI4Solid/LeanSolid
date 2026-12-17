module

public import LeanSolid.Constitutive.Hyperelasticity.RivlinMotion
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Real.Sqrt

/-! Rivlin (1948), Part IV. Homogeneous shear of a cuboid, including
the change of area on its oblique faces. -/

@[expose] public section
noncomputable section
namespace LeanSolid.ContinuumMechanics.Hyperelasticity
open LeanSolid.Math
open scoped Matrix

/-- Simple shear placement in fixed Cartesian bases. γ is dimensionless. -/
def cuboidShear (γ : ℝ) (X : Vector 3) : Vector 3 :=
  ![X 0 + γ * X 1, X 1, X 2]

theorem cuboidShear_gradient (γ : ℝ) (X : Vector 3) :
    deformationGradient (cuboidShear γ) X = simpleShearGradient γ := by
  have h0 := hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 3) X
  have h1 := hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 3) X
  have h2 := hasFDerivAt_apply (𝕜 := ℝ) (2 : Fin 3) X
  have hx := h0.add (h1.const_mul γ)
  change HasFDerivAt (fun Y : Vector 3 => Y 0 + γ * Y 1) _ X at hx
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [deformationGradient, partialDeriv, cuboidShear, simpleShearGradient,
      hx.fderiv, h1.fderiv, h2.fderiv]

theorem cuboid_equilibrium {Ω : Set (Vector 3)} (ho : IsOpen Ω)
    (W : Vector 3 → ℝ) (p γ : ℝ) :
    IsReferenceEquilibriumOn Ω
      (fun X => rivlinNominal W p (deformationGradient (cuboidShear γ) X)) (fun _ => 0) := by
  simp only [cuboidShear_gradient]
  exact constant_referenceEquilibrium ho _

/-- Current oriented area per unit reference area on the positive j-th face. -/
def cuboidArea (γ : ℝ) (j : Fin 3) : Vector 3 :=
  ![(![1, -γ, 0] : Vector 3), ![0, 1, 0], ![0, 0, 1]] j

/-- Current area divided by reference area on the j-th pair of faces. -/
def cuboidStretch (γ : ℝ) (j : Fin 3) : ℝ :=
  if j = 0 then Real.sqrt (1 + γ^2) else 1

theorem cuboidArea_cofactor (γ : ℝ) (j : Fin 3) :
    (simpleShearGradient γ).adjugate.transpose *ᵥ Pi.single j 1 = cuboidArea γ j := by
  rw [simpleShearGradient, Matrix.adjugate_fin_three_of, Matrix.mulVec_single_one]
  ext i
  fin_cases i <;> fin_cases j <;> simp [cuboidArea]

theorem cuboidStretch_pos (γ : ℝ) (j : Fin 3) : 0 < cuboidStretch γ j := by
  unfold cuboidStretch
  split <;> positivity

theorem cuboid_normal_unit (γ : ℝ) (j : Fin 3) :
    let n := (cuboidStretch γ j)⁻¹ • cuboidArea γ j
    dotProduct n n = 1 := by
  have h : dotProduct (cuboidArea γ j) (cuboidArea γ j) = cuboidStretch γ j ^ 2 := by
    fin_cases j <;> simp [cuboidArea, cuboidStretch, dotProduct, Fin.sum_univ_three,
      Real.sq_sqrt (show 0 ≤ 1 + γ^2 by positivity)]
    ring
  dsimp only
  rw [smul_dotProduct, dotProduct_smul, h, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    ← pow_two, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ (cuboidStretch_pos γ j).ne')]


/-- Current traction on each of the six faces, with sign e = ±1.
The first pair has area ratio √(1 + γ²), the others have unit ratio. -/
theorem cuboid_current_traction {W : Vector 3 → ℝ} {γ : ℝ}
    (hw : DifferentiableAt ℝ W ![3 + γ^2, 3 + γ^2, 1]) (p e : ℝ) (j : Fin 3) :
    let w := shearPartials W γ
    let d := 2 * (w 0 + 2 * w 1 + w 2) - p
    let τ := 2 * (w 0 + w 1) * γ
    let n := (cuboidStretch γ j)⁻¹ • cuboidArea γ j
    spatialTraction (rivlinStress W p (simpleShearGradient γ)) (e • n) =
      e • ((cuboidStretch γ j)⁻¹ •
        (!![d, τ, 0; (p - 2 * (w 1 + w 2)) * γ, d, 0; 0, 0, d + 2 * w 1 * γ^2]).col j) := by
  rw [← rivlin_shear_invariants γ] at hw
  have hj : jacobian (simpleShearGradient γ) ≠ 0 := by rw [jacobian_simpleShearGradient]; exact one_ne_zero
  have he : rivlinStress W p (simpleShearGradient γ) =
      rivlinPolynomial W p (simpleShearGradient γ) := rivlin_spatial_law hw hj p
  have hn := rivlin_general_faceTraction hw p 1 j
  simp only [one_smul] at hn
  dsimp only
  rw [spatialTraction, Matrix.mulVec_smul, Matrix.mulVec_smul, he,
    ← cuboidArea_cofactor, ← nominalTraction_firstPiola, ← rivlin_nominal_pullback hw hj]
  exact congrArg (fun v : Vector 3 => e • ((cuboidStretch γ j)⁻¹ • v)) hn

end LeanSolid.ContinuumMechanics.Hyperelasticity
