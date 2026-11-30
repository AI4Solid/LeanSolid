module

public import LeanSolid.Math.Definitions
public import Mathlib.Algebra.Quaternion
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! # Representations of spatial rotations

Matrices act on column vectors in a right-handed Cartesian basis. Unit quaternions
give the same matrix for `q` and `-q`. Euler angles use the ZYX yaw–pitch–roll
convention, with angles in radians and the rightmost matrix acting first.
-/

@[expose] public section

noncomputable section

namespace LeanSolid.RigidBody

open LeanSolid.Math Matrix

/-- A proper rotation preserves the Cartesian inner product and orientation. -/
def IsRotationMatrix (R : Tensor 3) : Prop :=
  R.transpose * R = 1 ∧ R.det = 1

namespace IsRotationMatrix

theorem mul {R S : Tensor 3} (hR : IsRotationMatrix R) (hS : IsRotationMatrix S) :
    IsRotationMatrix (R * S) := by
  refine ⟨?_, by rw [det_mul, hR.2, hS.2, mul_one]⟩
  calc
    (R * S).transpose * (R * S) = S.transpose * ((R.transpose * R) * S) := by
      simp only [transpose_mul, Matrix.mul_assoc]
    _ = 1 := by rw [hR.1, one_mul, hS.1]

end IsRotationMatrix

/-- Real quaternions with squared norm one. -/
abbrev UnitQuaternion := {q : Quaternion ℝ // Quaternion.normSq q = 1}

/-- Matrix of the action on imaginary quaternions by `v ↦ q v q̄`.
For general `q`, this includes a scale factor. -/
def quaternionMatrix (q : Quaternion ℝ) : Tensor 3 :=
  let w := q.re
  let x := q.imI
  let y := q.imJ
  let z := q.imK
  !![w^2 + x^2 - y^2 - z^2, 2*(x*y - w*z), 2*(x*z + w*y);
     2*(x*y + w*z), w^2 - x^2 + y^2 - z^2, 2*(y*z - w*x);
     2*(x*z - w*y), 2*(y*z + w*x), w^2 - x^2 - y^2 + z^2]

theorem quaternionMatrix_neg (q : Quaternion ℝ) :
    quaternionMatrix (-q) = quaternionMatrix q := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [quaternionMatrix]

theorem quaternionMatrix_mul (p q : Quaternion ℝ) :
    quaternionMatrix (p * q) = quaternionMatrix p * quaternionMatrix q := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [quaternionMatrix, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

theorem quaternionMatrix_isRotation (q : UnitQuaternion) :
    IsRotationMatrix (quaternionMatrix q.val) := by
  have quaternionMatrix_gram (q : Quaternion ℝ) :
      (quaternionMatrix q).transpose * quaternionMatrix q =
        Quaternion.normSq q ^ 2 • (1 : Tensor 3) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [quaternionMatrix, Matrix.mul_apply, Fin.sum_univ_three, Quaternion.normSq_def'] <;> ring
  have quaternionMatrix_det (q : Quaternion ℝ) :
      (quaternionMatrix q).det = Quaternion.normSq q ^ 3 := by
    rw [det_fin_three]
    simp [quaternionMatrix, Quaternion.normSq_def']
    ring
  constructor
  · rw [quaternionMatrix_gram, q.property, one_pow, one_smul]
  · rw [quaternionMatrix_det, q.property, one_pow]

/-- Intrinsic ZYX Euler angles, also called yaw, pitch, and roll. -/
structure EulerAngles where
  yaw : ℝ
  pitch : ℝ
  roll : ℝ

namespace EulerAngles

/-- Quaternion for the ZYX rotation. Each axis quaternion uses a half angle. -/
def quaternion (angles : EulerAngles) : UnitQuaternion := by
  let z := angles.yaw / 2
  let y := angles.pitch / 2
  let x := angles.roll / 2
  refine ⟨(⟨Real.cos z, 0, 0, Real.sin z⟩ : Quaternion ℝ) *
    ⟨Real.cos y, 0, Real.sin y, 0⟩ * ⟨Real.cos x, Real.sin x, 0, 0⟩, ?_⟩
  rw [map_mul, map_mul]
  simp only [Quaternion.normSq_def', zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero, zero_add,
    add_comm (Real.cos _ ^ 2), Real.sin_sq_add_cos_sq, one_mul]

/-- Euler rotation matrix, the product `Rz(yaw) * Ry(pitch) * Rx(roll)`. -/
def matrix (angles : EulerAngles) : Tensor 3 :=
  let z := angles.yaw
  let y := angles.pitch
  let x := angles.roll
  !![Real.cos z, -Real.sin z, 0; Real.sin z, Real.cos z, 0; 0, 0, 1] *
  !![Real.cos y, 0, Real.sin y; 0, 1, 0; -Real.sin y, 0, Real.cos y] *
  !![1, 0, 0; 0, Real.cos x, -Real.sin x; 0, Real.sin x, Real.cos x]

private theorem halfAngle {a : ℝ} :
    Real.cos (a / 2)^2 - Real.sin (a / 2)^2 = Real.cos a ∧
    2 * (Real.cos (a / 2) * Real.sin (a / 2)) = Real.sin a ∧
    Real.cos (a / 2)^2 + Real.sin (a / 2)^2 = 1 := by
  have h : a / 2 + a / 2 = a := by ring
  refine ⟨?_, ?_, ?_⟩
  · conv_rhs => rw [← h, Real.cos_add]
    ring
  · conv_rhs => rw [← h, Real.sin_add]
    ring
  · rw [add_comm, Real.sin_sq_add_cos_sq]

/-- The half-angle quaternion and the full-angle matrices describe the same rotation. -/
theorem quaternionMatrix_eq (angles : EulerAngles) :
    quaternionMatrix angles.quaternion.val = angles.matrix := by
  unfold quaternion matrix
  dsimp only
  rw [quaternionMatrix_mul, quaternionMatrix_mul]
  congr 1
  · congr 1
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [quaternionMatrix, halfAngle.1, halfAngle.2.1, halfAngle.2.2]
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [quaternionMatrix, halfAngle.1, halfAngle.2.1, halfAngle.2.2]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [quaternionMatrix, halfAngle.1, halfAngle.2.1, halfAngle.2.2]

theorem matrix_isRotation (angles : EulerAngles) : IsRotationMatrix angles.matrix := by
  rw [← angles.quaternionMatrix_eq]
  exact quaternionMatrix_isRotation angles.quaternion

end EulerAngles

end LeanSolid.RigidBody
