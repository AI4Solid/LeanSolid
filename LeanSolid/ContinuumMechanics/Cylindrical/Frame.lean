module

public import LeanSolid.Math.BasedComponents
public import LeanSolid.Math.Definitions
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! # Cylindrical coordinates and the moving orthonormal basis

The parametrization and the basis use the order radial, circumferential, axial.
The angle is a local coordinate away from the axis. Its coordinate tangent has
length `r` for `0 < r`.
-/

@[expose] public section

namespace LeanSolid.ContinuumMechanics.Cylindrical

open LeanSolid.Math
open scoped RealInnerProductSpace Topology
open Filter

/-- Cartesian components of the point parametrized by radius, angle, and height. -/
noncomputable def position (r theta z : ℝ) : LeanSolid.Math.Vector 3 :=
  ![r * Real.cos theta, r * Real.sin theta, z]

/-- Unit radial direction in the fixed Cartesian basis. -/
noncomputable def radial (theta : ℝ) : LeanSolid.Math.Vector 3 :=
  ![Real.cos theta, Real.sin theta, 0]

/-- Unit circumferential direction in the fixed Cartesian basis. -/
noncomputable def circumferential (theta : ℝ) : LeanSolid.Math.Vector 3 :=
  ![-Real.sin theta, Real.cos theta, 0]

/-- Unit axial direction in the fixed Cartesian basis. -/
noncomputable def axial : LeanSolid.Math.Vector 3 := ![0, 0, 1]

/-- The three physical unit directions, represented as Euclidean vectors. -/
noncomputable def directions (theta : ℝ) (i : Fin 3) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (![radial theta, circumferential theta, axial] i)

theorem directions_orthonormal (theta : ℝ) : Orthonormal ℝ (directions theta) := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [PiLp.inner_apply]
  fin_cases i <;> fin_cases j <;>
    simp [directions, radial, circumferential, axial, Fin.sum_univ_succ, pow_two] <;>
      nlinarith [Real.sin_sq_add_cos_sq theta]

/-- The cylindrical orthonormal basis at a specified angle. Its angles describe
points off the axis when it is used as a spatial frame. -/
noncomputable def basis (theta : ℝ) : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) :=
  OrthonormalBasis.mk (directions_orthonormal theta)
    ((directions_orthonormal theta).linearIndependent.span_eq_top_of_card_eq_finrank (by simp)).ge

@[simp] theorem basis_apply (theta : ℝ) (i : Fin 3) :
    basis theta i = directions theta i :=
  congrFun (OrthonormalBasis.coe_mk _ _) i

/-- The radial unit vector rotates into the circumferential unit vector. -/
theorem hasDerivAt_radial (theta : ℝ) (i : Fin 3) :
    HasDerivAt (fun t => radial t i) (circumferential theta i) theta := by
  fin_cases i
  · exact Real.hasDerivAt_cos theta
  · exact Real.hasDerivAt_sin theta
  · simpa [radial, circumferential] using (hasDerivAt_const theta (0 : ℝ))

/-- The circumferential unit vector rotates into the negative radial direction. -/
theorem hasDerivAt_circumferential (theta : ℝ) (i : Fin 3) :
    HasDerivAt (fun t => circumferential t i) (-radial theta i) theta := by
  fin_cases i
  · exact (Real.hasDerivAt_sin theta).neg
  · exact Real.hasDerivAt_cos theta
  · simpa [radial, circumferential] using (hasDerivAt_const theta (0 : ℝ))

/-- The angular coordinate tangent is radius times the physical unit direction. -/
theorem hasDerivAt_position_angle (r theta z : ℝ) (i : Fin 3) :
    HasDerivAt (fun t => position r t z i) (r * circumferential theta i) theta := by
  fin_cases i
  · exact (Real.hasDerivAt_cos theta).const_mul r
  · exact (Real.hasDerivAt_sin theta).const_mul r
  · simpa [position, circumferential] using (hasDerivAt_const theta z)

theorem hasDerivAt_position_radius (r theta z : ℝ) :
    HasDerivAt (fun s => position s theta z) (radial theta) r := by
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · simpa [position, radial] using (hasDerivAt_id r).mul_const (Real.cos theta)
  · simpa [position, radial] using (hasDerivAt_id r).mul_const (Real.sin theta)
  · simpa [position, radial] using (hasDerivAt_const r z)

theorem hasDerivAt_position_height (r theta z : ℝ) :
    HasDerivAt (position r theta) axial z := by
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · exact hasDerivAt_const z (r * Real.cos theta)
  · exact hasDerivAt_const z (r * Real.sin theta)
  · exact hasDerivAt_id z

/-- Resolve a Cartesian unit vector into the cylindrical unit directions at an angle. -/
theorem cartesianUnit_eq (theta : ℝ) (j : Fin 3) :
    (Pi.single j (1 : ℝ) : LeanSolid.Math.Vector 3) =
      radial theta j • radial theta + circumferential theta j • circumferential theta +
        axial j • axial := by
  funext k
  fin_cases j <;> fin_cases k <;>
    simp [radial, circumferential, axial] <;>
    nlinarith [Real.sin_sq_add_cos_sq theta]

end LeanSolid.ContinuumMechanics.Cylindrical
