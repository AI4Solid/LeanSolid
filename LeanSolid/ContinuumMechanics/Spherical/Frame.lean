module

public import LeanSolid.Math.Definitions
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Spherical coordinates and their orthonormal frame

Directions are ordered radial, polar, azimuthal. The polar angle is measured
from the positive Cartesian z axis. The chart is regular for positive radius
and polar angle strictly between zero and pi.
-/

@[expose] public section

namespace LeanSolid.ContinuumMechanics.Spherical

open LeanSolid.Math
open scoped RealInnerProductSpace

/-- Unit radial vector in Cartesian coordinates. -/
noncomputable def radial (theta phi : ℝ) : LeanSolid.Math.Vector 3 :=
  ![Real.sin theta * Real.cos phi, Real.sin theta * Real.sin phi, Real.cos theta]

/-- Unit direction of increasing polar angle. -/
noncomputable def polar (theta phi : ℝ) : LeanSolid.Math.Vector 3 :=
  ![Real.cos theta * Real.cos phi, Real.cos theta * Real.sin phi, -Real.sin theta]

/-- Unit direction of increasing azimuth. -/
noncomputable def azimuthal (phi : ℝ) : LeanSolid.Math.Vector 3 :=
  ![-Real.sin phi, Real.cos phi, 0]

/-- Cartesian position in the spherical parametrization. -/
noncomputable def position (r theta phi : ℝ) : LeanSolid.Math.Vector 3 :=
  r • radial theta phi

/-- Cartesian components of the three spherical frame directions. -/
noncomputable def frame (theta phi : ℝ) : Fin 3 → LeanSolid.Math.Vector 3 :=
  ![radial theta phi, polar theta phi, azimuthal phi]

theorem frame_orthonormal (theta phi : ℝ) :
    Orthonormal ℝ (fun i => WithLp.toLp 2 (frame theta phi i) : Fin 3 → EuclideanSpace ℝ (Fin 3)) := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [PiLp.inner_apply]
  have ht := Real.sin_sq_add_cos_sq theta
  have hp := Real.sin_sq_add_cos_sq phi
  fin_cases i <;> fin_cases j <;>
    simp [frame, radial, polar, azimuthal, Fin.sum_univ_succ]
  all_goals first
    | linear_combination Real.sin theta ^ 2 * hp + ht
    | linear_combination Real.cos theta ^ 2 * hp + ht
    | linear_combination Real.sin theta * Real.cos theta * hp
    | linear_combination hp
    | ring

/-- Spherical orthonormal basis of the ambient spatial Euclidean space. -/
noncomputable def basis (theta phi : ℝ) :
    OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) :=
  OrthonormalBasis.mk (frame_orthonormal theta phi)
    ((frame_orthonormal theta phi).linearIndependent.span_eq_top_of_card_eq_finrank (by simp)).ge

@[simp] theorem basis_components (theta phi : ℝ) (i : Fin 3) :
    WithLp.ofLp (basis theta phi i) = frame theta phi i := by
  rw [basis, OrthonormalBasis.coe_mk]

theorem hasDerivAt_radial_polar (theta phi : ℝ) :
    HasDerivAt (fun t => radial t phi) (polar theta phi) theta := by
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · exact (Real.hasDerivAt_sin theta).mul_const (Real.cos phi)
  · exact (Real.hasDerivAt_sin theta).mul_const (Real.sin phi)
  · exact Real.hasDerivAt_cos theta

theorem hasDerivAt_radial_azimuth (theta phi : ℝ) :
    HasDerivAt (radial theta) (Real.sin theta • azimuthal phi) phi := by
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · exact (Real.hasDerivAt_cos phi).const_mul (Real.sin theta)
  · exact (Real.hasDerivAt_sin phi).const_mul (Real.sin theta)
  · simpa [radial, azimuthal] using hasDerivAt_const phi (Real.cos theta)

theorem hasDerivAt_position_radius (r theta phi : ℝ) :
    HasDerivAt (fun t => position t theta phi) (radial theta phi) r := by
  simpa [position] using (hasDerivAt_id r).smul_const (radial theta phi)

theorem hasDerivAt_position_polar (r theta phi : ℝ) :
    HasDerivAt (fun t => position r t phi) (r • polar theta phi) theta :=
  (hasDerivAt_radial_polar theta phi).const_smul r

theorem hasDerivAt_position_azimuth (r theta phi : ℝ) :
    HasDerivAt (fun t => position r theta t) ((r * Real.sin theta) • azimuthal phi) phi := by
  change HasDerivAt (fun t => r • radial theta t) _ _
  rw [← smul_smul]
  exact (hasDerivAt_radial_azimuth theta phi).const_smul r

/-- Dot products of spherical frame directions in Cartesian components. -/
theorem frame_dot (theta phi : ℝ) (i j : Fin 3) :
    dotProduct (frame theta phi i) (frame theta phi j) = if i = j then 1 else 0 := by
  have h := orthonormal_iff_ite.mp (frame_orthonormal theta phi) i j
  simpa [PiLp.inner_apply, dotProduct, mul_comm] using h

/-- The columns are the spherical unit vectors expressed in Cartesian coordinates. -/
noncomputable def frameMatrix (theta phi : ℝ) : Tensor 3 :=
  Matrix.of fun i j => frame theta phi j i

/-- The ordered radial, polar and azimuthal basis has positive orientation. -/
theorem det_frameMatrix (theta phi : ℝ) : (frameMatrix theta phi).det = 1 := by
  calc
    _ = (Real.sin theta ^ 2 + Real.cos theta ^ 2) *
        (Real.sin phi ^ 2 + Real.cos phi ^ 2) := by
      simp [Matrix.det_fin_three, frameMatrix, frame, radial, polar, azimuthal,
        -Real.sin_sq_add_cos_sq]
      ring
    _ = 1 := by rw [Real.sin_sq_add_cos_sq, Real.sin_sq_add_cos_sq, mul_one]

/-- Determinant of the matrix of spherical coordinate tangents, ordered by
radius, polar angle and azimuth. -/
theorem det_coordinateTangents (r theta phi : ℝ) :
    (Matrix.of fun (i j : Fin 3) => (![1, r, r * Real.sin theta] : Vector 3) j *
      frameMatrix theta phi i j).det = r ^ 2 * Real.sin theta := by
  rw [Matrix.det_mul_row, det_frameMatrix]
  simp [Fin.prod_univ_three]
  ring

end LeanSolid.ContinuumMechanics.Spherical
