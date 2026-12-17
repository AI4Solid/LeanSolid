module

public import LeanSolid.Constitutive.Hyperelasticity.RivlinCuboid
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Rivlin (1948), Part IV, §12. The free-z-face solution and the
alternative with purely tangential traction on the oblique faces. -/

@[expose] public section
noncomputable section
namespace LeanSolid.ContinuumMechanics.Hyperelasticity
open LeanSolid.Math
open scoped Matrix

/-- Library multiplier making the two z faces traction-free. The third
partial accounts for the chosen extension off the constraint. -/
def freeZPressure (w : Vector 3) (K : ℝ) : ℝ :=
  2 * (w 0 + (2 + K^2) * w 1 + w 2)

/-- Equations (12.4), (12.9)–(12.11). Columns are nominal face loads. -/
theorem rivlin_free_z {W : Vector 3 → ℝ} {K : ℝ}
    (hw : DifferentiableAt ℝ W (principalInvariants (rightCauchyGreen (simpleShearGradient K)))) :
    let w := shearPartials W K
    let p := freeZPressure w K
    let F := simpleShearGradient K
    let τ := 2 * K * (w 0 + w 1)
    rivlinStress W p F =
      !![2 * K^2 * w 0, τ, 0; τ, -2 * K^2 * w 1, 0; 0, 0, 0] ∧
    rivlinNominal W p F =
      !![-2 * K^2 * w 1, τ, 0; τ + 2 * K^3 * w 1, -2 * K^2 * w 1, 0; 0, 0, 0] := by
  dsimp only
  rw [rivlinStress, rivlin_general_cauchy hw, rivlinNominal, rivlin_invariant_piola hw,
    rivlin_shear_components]
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [freeZPressure, shearPartials] <;> ring

/-- Signed current tangential and normal tractions on the positive oblique
face, in directions (K,1,0) and (1,-K,0) after normalization. -/
def obliqueLoads (K : ℝ) (P : Tensor 3) : ℝ × ℝ :=
  let n := cuboidStretch K 0
  let t := n⁻¹ • (![K, 1, 0] : Vector 3)
  let m := n⁻¹ • cuboidArea K 0
  let f := n⁻¹ • nominalTraction P (Pi.single 0 1)
  (dotProduct t f, dotProduct m f)

theorem obliqueLoads_eval (K : ℝ) (P : Tensor 3) :
    obliqueLoads K P =
      ((K * P 0 0 + P 1 0) / (1 + K^2), (P 0 0 - K * P 1 0) / (1 + K^2)) := by
  have h : cuboidStretch K 0 ^ 2 = 1 + K^2 := by
    simp [cuboidStretch, Real.sq_sqrt (show 0 ≤ 1 + K^2 by positivity)]
  unfold obliqueLoads
  simp only [nominalTraction, Matrix.mulVec_single_one, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, ← mul_assoc, ← pow_two, inv_pow, h]
  simp [cuboidArea, dotProduct, Fin.sum_univ_three, Matrix.col, div_eq_mul_inv]
  constructor <;> ring


/-- Positive isotropic stress increment cancelling the oblique normal load
when the bracket is positive. The formula allows either sign. -/
def obliqueShift (w : Vector 3) (K : ℝ) : ℝ :=
  2 * K^2 * (w 0 + (2 + K^2) * w 1) / (1 + K^2)

theorem rivlin_oblique_free_z {W : Vector 3 → ℝ} {K : ℝ}
    (hw : DifferentiableAt ℝ W (principalInvariants (rightCauchyGreen (simpleShearGradient K)))) :
    let w := shearPartials W K
    let P := rivlinNominal W (freeZPressure w K) (simpleShearGradient K)
    obliqueLoads K P = (2 * K * (w 0 + w 1) / (1 + K^2), -obliqueShift w K) := by
  dsimp only
  rw [(rivlin_free_z hw).2, obliqueLoads_eval]
  simp [obliqueShift]
  constructor <;> ring

/-- Equations (12.15)–(12.17). The first column is resolved per current
area. The area ratios of the other two faces are one. -/
theorem rivlin_oblique_alternative {W : Vector 3 → ℝ} {K : ℝ}
    (hw : DifferentiableAt ℝ W (principalInvariants (rightCauchyGreen (simpleShearGradient K)))) :
    let w := shearPartials W K
    let p := freeZPressure w K - obliqueShift w K
    let P := rivlinNominal W p (simpleShearGradient K)
    let τ := 2 * K * (w 0 + w 1)
    obliqueLoads K P = (τ / (1 + K^2), 0) ∧
    P.col 1 = ![τ, K * τ / (1 + K^2), 0] ∧
    P.col 2 = ![0, 0, obliqueShift w K] := by
  dsimp only
  rw [obliqueLoads_eval, rivlinNominal, rivlin_invariant_piola hw, rivlin_shear_components]
  have hn : 1 + K^2 ≠ 0 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · apply Prod.ext <;> simp [hn, freeZPressure, obliqueShift, shearPartials] <;> field_simp <;> ring
  · ext i
    fin_cases i <;> simp [Matrix.col, freeZPressure, obliqueShift, shearPartials] <;>
      field_simp; ring
  · ext i
    fin_cases i <;> simp [Matrix.col, freeZPressure, obliqueShift, shearPartials]; ring

/-- Normal loads on the oblique and shear faces differ by a fixed amount
independent of hydrostatic pressure. Thus both cannot vanish when Kτ ≠ 0. -/
theorem rivlin_normal_load_difference {W : Vector 3 → ℝ} {K : ℝ}
    (hw : DifferentiableAt ℝ W (principalInvariants (rightCauchyGreen (simpleShearGradient K))))
    (p : ℝ) :
    let P := rivlinNominal W p (simpleShearGradient K)
    P 1 1 - (obliqueLoads K P).2 = K * P 0 1 / (1 + K^2) := by
  dsimp only
  rw [obliqueLoads_eval, rivlinNominal, rivlin_invariant_piola hw, rivlin_shear_components]
  have hn : 1 + K^2 ≠ 0 := by positivity
  simp
  field_simp
  ring

end LeanSolid.ContinuumMechanics.Hyperelasticity
