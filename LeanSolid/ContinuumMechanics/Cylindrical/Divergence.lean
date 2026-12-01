module

public import LeanSolid.ContinuumMechanics.Cylindrical.Frame
public import LeanSolid.Math.Calculus.FrameDivergence
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FinCases

/-! # Cartesian tensor divergence along cylindrical coordinate curves -/

@[expose] public section

namespace LeanSolid.ContinuumMechanics.Cylindrical

open LeanSolid.Math
open scoped RealInnerProductSpace Topology
open Filter

/-- Cartesian divergence resolved along the three cylindrical unit directions.
This evaluates derivatives of the Cartesian stress, so the angular term still
includes the change in the stress basis. -/
theorem tensorDivergence_eq_directional (A : LeanSolid.Math.Vector 3 → Tensor 3)
    (x : LeanSolid.Math.Vector 3) (theta : ℝ) (i : Fin 3) :
    tensorDivergence A x i =
      (∑ j, fderiv ℝ (fun y => A y i j) x (radial theta) * radial theta j) +
      (∑ j, fderiv ℝ (fun y => A y i j) x (circumferential theta) * circumferential theta j) +
      (∑ j, fderiv ℝ (fun y => A y i j) x axial * axial j) := by
  let e : Fin 3 → LeanSolid.Math.Vector 3 := ![radial theta, circumferential theta, axial]
  have he (j : Fin 3) : Pi.single j (1 : ℝ) = ∑ l, e l j • e l := by
    simpa [e, Fin.sum_univ_succ, add_assoc] using cartesianUnit_eq theta j
  simpa [e, Fin.sum_univ_succ, add_assoc] using tensorDivergence_eq_frame A x e he i

/-- At nonzero radius, the Cartesian divergence can be evaluated by derivatives
along the three coordinate curves. The angular derivative is divided by radius. -/
theorem tensorDivergence_eq_chart (A : LeanSolid.Math.Vector 3 → Tensor 3)
    (r theta z : ℝ) (hr : r ≠ 0) (i : Fin 3)
    (hA : ∀ j, DifferentiableAt ℝ (fun x => A x i j) (position r theta z)) :
    tensorDivergence A (position r theta z) i =
      (∑ j, deriv (fun s => A (position s theta z) i j) r * radial theta j) +
      (∑ j, (deriv (fun t => A (position r t z) i j) theta / r) * circumferential theta j) +
      (∑ j, deriv (fun s => A (position r theta s) i j) z * axial j) := by
  let e : Fin 3 → LeanSolid.Math.Vector 3 := ![radial theta, circumferential theta, axial]
  let curve : Fin 3 → ℝ → LeanSolid.Math.Vector 3 :=
    ![fun s => position s theta z, fun t => position r t z, position r theta]
  let param : Fin 3 → ℝ := ![r, theta, z]
  let scale : Fin 3 → ℝ := ![1, r, 1]
  have he (j : Fin 3) : Pi.single j (1 : ℝ) = ∑ l, e l j • e l := by
    simpa [e, Fin.sum_univ_succ, add_assoc] using cartesianUnit_eq theta j
  have hpoint (l : Fin 3) : curve l (param l) = position r theta z := by
    fin_cases l <;> rfl
  have hscale (l : Fin 3) : scale l ≠ 0 := by
    fin_cases l <;> simp [scale, hr]
  have hcurve (l : Fin 3) : HasDerivAt (curve l) (scale l • e l) (param l) := by
    fin_cases l
    · simpa [curve, scale, e, param] using hasDerivAt_position_radius r theta z
    · exact hasDerivAt_pi.mpr fun j => hasDerivAt_position_angle r theta z j
    · simpa [curve, scale, e, param] using hasDerivAt_position_height r theta z
  simpa [curve, scale, e, param, Fin.sum_univ_succ, add_assoc] using
    tensorDivergence_eq_frame_curves A (position r theta z) e he i
      curve param scale hpoint hscale hcurve hA

end LeanSolid.ContinuumMechanics.Cylindrical
