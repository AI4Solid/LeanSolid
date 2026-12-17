module

public import LeanSolid.Constitutive.Hyperelasticity.RivlinGeneral
public import LeanSolid.ContinuumMechanics.Cylindrical.Frame
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! Rivlin (1948), Part IV. Simple torsion in Cartesian coordinates, with
local components ordered circumferential, axial, radial to match simple shear. -/

@[expose] public section
noncomputable section
namespace LeanSolid.ContinuumMechanics.Hyperelasticity
open LeanSolid.Math Cylindrical Real
open scoped Matrix

/-- Placement in fixed Cartesian coordinates for twist k (radians per reference length).
The axis is the third coordinate line. -/
def twistPlacement (k : ℝ) (X : Vector 3) : Vector 3 :=
  ![X 0 * cos (k * X 2) - X 1 * sin (k * X 2),
    X 0 * sin (k * X 2) + X 1 * cos (k * X 2), X 2]

theorem twist_position (k r a z : ℝ) :
    twistPlacement k (position r a z) = position r (a + k * z) z := by
  ext i
  fin_cases i <;> simp [twistPlacement, position, cos_add, sin_add] <;> ring

theorem twist_gradient (k : ℝ) (X : Vector 3) :
    let b := k * X 2
    let x := twistPlacement k X
    deformationGradient (twistPlacement k) X =
      !![cos b, -sin b, -k * x 1; sin b, cos b, k * x 0; 0, 0, 1] := by
  have h0 := hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 3) X
  have h1 := hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 3) X
  have h2 := hasFDerivAt_apply (𝕜 := ℝ) (2 : Fin 3) X
  have hb := h2.const_mul k
  have hx := (h0.mul hb.cos).sub (h1.mul hb.sin)
  have hy := (h0.mul hb.sin).add (h1.mul hb.cos)
  change HasFDerivAt (fun Y : Vector 3 => Y 0 * cos (k * Y 2) - Y 1 * sin (k * Y 2)) _ X at hx
  change HasFDerivAt (fun Y : Vector 3 => Y 0 * sin (k * Y 2) + Y 1 * cos (k * Y 2)) _ X at hy
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [deformationGradient, partialDeriv, twistPlacement, hx.fderiv, hy.fderiv,
      h2.fderiv] <;> ring

/-- Columns are the local circumferential, axial and radial unit vectors
expressed in the fixed Cartesian basis at angle a. -/
def twistFrame (a : ℝ) : Tensor 3 :=
  !![-sin a, 0, cos a; cos a, 0, sin a; 0, 1, 0]

theorem twistFrame_orthogonal (a : ℝ) :
    (twistFrame a).transpose * twistFrame a = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [twistFrame, Matrix.mul_apply, Fin.sum_univ_three] <;>
      nlinarith [sin_sq_add_cos_sq a]

theorem twist_local_shear (k r a z : ℝ) :
    deformationGradient (twistPlacement k) (position r a z) * twistFrame a =
      twistFrame (a + k * z) * simpleShearGradient (k * r) := by
  rw [twist_gradient]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, twistFrame, simpleShearGradient,
      twistPlacement, position, cos_add, sin_add] <;> ring


/-- Volume preservation holds on the axis as well as off it. -/
theorem twist_jacobian (k : ℝ) (X : Vector 3) :
    jacobian (deformationGradient (twistPlacement k) X) = 1 := by
  rw [twist_gradient]
  simp [jacobian, Matrix.det_fin_three]
  nlinarith [sin_sq_add_cos_sq (k * X 2)]

theorem twistFrame_det (a : ℝ) : (twistFrame a).det = 1 := by
  simp [twistFrame, Matrix.det_fin_three]
  nlinarith [sin_sq_add_cos_sq a]

/-- Spatial rows belong to the rotated section. Material columns belong to
the original section. Both frames are right-handed. -/
theorem twist_local_gradient (k r a z : ℝ) :
    (twistFrame (a + k * z)).transpose *
      deformationGradient (twistPlacement k) (position r a z) * twistFrame a =
      simpleShearGradient (k * r) := by
  rw [Matrix.mul_assoc, twist_local_shear, ← Matrix.mul_assoc, twistFrame_orthogonal,
    Matrix.one_mul]

theorem twist_local_C (k r a z : ℝ) :
    (twistFrame a).transpose *
      rightCauchyGreen (deformationGradient (twistPlacement k) (position r a z)) *
        twistFrame a = rightCauchyGreen (simpleShearGradient (k * r)) := by
  unfold rightCauchyGreen
  rw [← Matrix.mul_assoc, ← Matrix.transpose_mul, Matrix.mul_assoc,
    twist_local_shear, Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc
      (twistFrame (a + k * z)).transpose, twistFrame_orthogonal, Matrix.one_mul]

theorem twist_invariants (k r a z : ℝ) :
    principalInvariants (rightCauchyGreen
      (deformationGradient (twistPlacement k) (position r a z))) =
        ![3 + (k * r)^2, 3 + (k * r)^2, 1] := by
  have h : (twistFrame a).transpose.transpose * (twistFrame a).transpose = 1 := by
    rw [Matrix.transpose_transpose]
    exact mul_eq_one_comm.mp (twistFrame_orthogonal a)
  rw [← principalInvariants_conjugate _ _ h, conjugate, Matrix.transpose_transpose,
    twist_local_C, rivlin_shear_invariants]

/-- The inverse placement untwists each section at its unchanged height. -/
theorem twist_inverse (k : ℝ) (X : Vector 3) :
    twistPlacement (-k) (twistPlacement k X) = X := by
  ext i
  fin_cases i <;> simp [twistPlacement, neg_mul]
  · linear_combination X 0 * sin_sq_add_cos_sq (k * X 2)
  · linear_combination X 1 * sin_sq_add_cos_sq (k * X 2)

end LeanSolid.ContinuumMechanics.Hyperelasticity
