module

public import LeanSolid.ContinuumMechanics.Spherical.Frame
public import LeanSolid.Math.Calculus.FrameDivergence
public import LeanSolid.Math.Calculus.MovingFrameDivergence
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Spherical chart formulas for Cartesian tensor divergence -/

@[expose] public section

namespace LeanSolid.ContinuumMechanics.Spherical

open LeanSolid.Math Filter
open scoped RealInnerProductSpace Topology

/-- Cartesian divergence evaluated along the radial, polar and azimuthal curves
at a regular point of the spherical chart. -/
theorem tensorDivergence_eq_chart (A : LeanSolid.Math.Vector 3 → Tensor 3)
    (r theta phi : ℝ) (hr : r ≠ 0) (hs : Real.sin theta ≠ 0) (i : Fin 3)
    (hA : ∀ j, DifferentiableAt ℝ (fun x => A x i j) (position r theta phi)) :
    tensorDivergence A (position r theta phi) i =
      (∑ j, deriv (fun t => A (position t theta phi) i j) r * radial theta phi j) +
      (∑ j, deriv (fun t => A (position r t phi) i j) theta / r * polar theta phi j) +
      (∑ j, deriv (fun t => A (position r theta t) i j) phi /
        (r * Real.sin theta) * azimuthal phi j) := by
  let curve : Fin 3 → ℝ → LeanSolid.Math.Vector 3 :=
    ![fun t => position t theta phi, fun t => position r t phi, fun t => position r theta t]
  let par : Fin 3 → ℝ := ![r, theta, phi]
  let scale : Fin 3 → ℝ := ![1, r, r * Real.sin theta]
  have he (j : Fin 3) : Pi.single j (1 : ℝ) = ∑ l, frame theta phi l j • frame theta phi l := by
    simpa only [basis_components] using cartesianUnit_eq_sum_orthonormalBasis (basis theta phi) j
  have hp (l : Fin 3) : curve l (par l) = position r theta phi := by fin_cases l <;> rfl
  have hscale (l : Fin 3) : scale l ≠ 0 := by fin_cases l <;> simp [scale, hr, hs]
  have hc (l : Fin 3) : HasDerivAt (curve l) (scale l • frame theta phi l) (par l) := by
    fin_cases l
    · simpa [curve, par, scale, frame] using hasDerivAt_position_radius r theta phi
    · exact hasDerivAt_position_polar r theta phi
    · exact hasDerivAt_position_azimuth r theta phi
  simpa [curve, par, scale, frame, Fin.sum_univ_succ, add_assoc] using
    tensorDivergence_eq_frame_curves A _ (frame theta phi) he i curve par scale hp hscale hc hA

/-- The spherical frame rate per unit polar angle, in spherical components. -/
def polarFrameRate : Tensor 3 := !![0, -1, 0; 1, 0, 0; 0, 0, 0]

/-- The spherical frame rate per unit azimuth, in spherical components. -/
noncomputable def azimuthFrameRate (theta : ℝ) : Tensor 3 :=
  !![0, 0, -Real.sin theta; 0, 0, -Real.cos theta;
    Real.sin theta, Real.cos theta, 0]

private theorem frameMatrix_orthogonal (theta phi : ℝ) :
    (frameMatrix theta phi).transpose * frameMatrix theta phi = 1 := by
  ext i j
  simpa [frameMatrix, Matrix.mul_apply, Function.swap, dotProduct, Matrix.one_apply]
    using frame_dot theta phi i j

private theorem hasTensorDerivAt_frameMatrix_polar (theta phi : ℝ) :
    HasTensorDerivAt (fun t => frameMatrix t phi)
      (frameMatrix theta phi * polarFrameRate) theta := by
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [frameMatrix, frame, radial, polar, azimuthal, polarFrameRate, Matrix.mul_apply,
      Fin.sum_univ_succ]
  all_goals first
    | simpa only [neg_mul] using (Real.hasDerivAt_cos theta).mul_const (Real.cos phi)
    | simpa only [neg_mul] using (Real.hasDerivAt_cos theta).mul_const (Real.sin phi)
    | exact (Real.hasDerivAt_sin theta).mul_const (Real.cos phi)
    | exact (Real.hasDerivAt_sin theta).mul_const (Real.sin phi)
    | exact (Real.hasDerivAt_sin theta).neg
    | exact Real.hasDerivAt_cos theta
    | apply hasDerivAt_const

private theorem hasTensorDerivAt_frameMatrix_azimuth (theta phi : ℝ) :
    HasTensorDerivAt (frameMatrix theta)
      (frameMatrix theta phi * azimuthFrameRate theta) phi := by
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [frameMatrix, frame, radial, polar, azimuthal, azimuthFrameRate, Matrix.mul_apply,
      Fin.sum_univ_succ]
  all_goals try first
    | simpa only [mul_neg, mul_comm] using (Real.hasDerivAt_cos phi).const_mul (Real.sin theta)
    | simpa only [mul_neg, mul_comm] using (Real.hasDerivAt_cos phi).const_mul (Real.cos theta)
    | simpa only [mul_comm] using (Real.hasDerivAt_sin phi).const_mul (Real.sin theta)
    | simpa only [mul_comm] using (Real.hasDerivAt_sin phi).const_mul (Real.cos theta)
    | apply hasDerivAt_const
  · convert (Real.hasDerivAt_sin phi).neg using 1
    linear_combination -Real.cos phi * Real.sin_sq_add_cos_sq theta
  · convert Real.hasDerivAt_cos phi using 1
    linear_combination -Real.sin phi * Real.sin_sq_add_cos_sq theta
  · convert hasDerivAt_const phi (0 : ℝ) using 1
    ring

/-- Divergence in spherical orthonormal components for an arbitrary Cartesian
tensor field. The component derivatives are taken along the three chart curves.
The angular terms include the frame rate acting on both tensor indices. -/
theorem tensorDivergence_spherical_components (A : LeanSolid.Math.Vector 3 → Tensor 3)
    (S : ℝ → ℝ → ℝ → Tensor 3) (r theta phi : ℝ)
    (hr : r ≠ 0) (hs : Real.sin theta ≠ 0)
    (dR dTheta dPhi : Tensor 3)
    (hA : ∀ i j, DifferentiableAt ℝ (fun x => A x i j) (position r theta phi))
    (hR : HasTensorDerivAt (fun t => S t theta phi) dR r)
    (hTheta : HasTensorDerivAt (fun t => S r t phi) dTheta theta)
    (hPhi : HasTensorDerivAt (S r theta) dPhi phi)
    (hRep : ∀ a t p, A (position a t p) =
      frameMatrix t p * S a t p * (frameMatrix t p).transpose) :
    (frameMatrix theta phi).transpose.mulVec (tensorDivergence A (position r theta phi)) =
      dR.mulVec (Pi.single 0 1) +
      r⁻¹ • (polarFrameRate * S r theta phi + dTheta +
        S r theta phi * polarFrameRate.transpose).mulVec (Pi.single 1 1) +
      (r * Real.sin theta)⁻¹ • (azimuthFrameRate theta * S r theta phi + dPhi +
        S r theta phi * (azimuthFrameRate theta).transpose).mulVec (Pi.single 2 1) := by
  let Q₀ := frameMatrix theta phi
  let curve : Fin 3 → ℝ → LeanSolid.Math.Vector 3 :=
    ![fun t => position t theta phi, fun t => position r t phi, fun t => position r theta t]
  let param : Fin 3 → ℝ := ![r, theta, phi]
  let scale : Fin 3 → ℝ := ![1, r, r * Real.sin theta]
  let Q : Fin 3 → ℝ → Tensor 3 := ![fun _ => Q₀, fun t => frameMatrix t phi, frameMatrix theta]
  let C : Fin 3 → ℝ → Tensor 3 := ![fun t => S t theta phi, fun t => S r t phi, S r theta]
  let dQ : Fin 3 → Tensor 3 := ![0, Q₀ * polarFrameRate, Q₀ * azimuthFrameRate theta]
  let dS : Fin 3 → Tensor 3 := ![dR, dTheta, dPhi]
  have he (j : Fin 3) : Pi.single j (1 : ℝ) = ∑ l, frame theta phi l j • frame theta phi l := by
    simpa only [basis_components] using cartesianUnit_eq_sum_orthonormalBasis (basis theta phi) j
  have hp (l : Fin 3) : curve l (param l) = position r theta phi := by fin_cases l <;> rfl
  have hscale (l : Fin 3) : scale l ≠ 0 := by fin_cases l <;> simp [scale, hr, hs]
  have hc (l : Fin 3) : HasDerivAt (curve l) (scale l • frame theta phi l) (param l) := by
    fin_cases l
    · simpa [curve, param, scale, frame] using hasDerivAt_position_radius r theta phi
    · exact hasDerivAt_position_polar r theta phi
    · exact hasDerivAt_position_azimuth r theta phi
  have hQ (l : Fin 3) : HasTensorDerivAt (Q l) (dQ l) (param l) := by
    fin_cases l
    · exact hasTensorDerivAt_const Q₀ r
    · exact hasTensorDerivAt_frameMatrix_polar theta phi
    · exact hasTensorDerivAt_frameMatrix_azimuth theta phi
  have hS (l : Fin 3) : HasTensorDerivAt (C l) (dS l) (param l) := by
    fin_cases l
    · exact hR
    · exact hTheta
    · exact hPhi
  have hrep (l : Fin 3) : (fun t => A (curve l t)) =ᶠ[𝓝 (param l)]
      (fun t => Q l t * C l t * (Q l t).transpose) := by
    apply Filter.Eventually.of_forall
    intro t
    fin_cases l
    · exact hRep t theta phi
    · exact hRep r t phi
    · exact hRep r theta t
  have hbase (l : Fin 3) : Q l (param l) = Q₀ := by fin_cases l <;> rfl
  have hOrth : Q₀.transpose * Q₀ = 1 := frameMatrix_orthogonal theta phi
  have hcol (l : Fin 3) : frame theta phi l = Q₀.mulVec (Pi.single l 1) := by
    funext i
    simp [Q₀, frameMatrix, Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite]
  have h := movingFrame_divergence_components A _ Q₀ _ he curve param scale Q C dQ dS
    hp hscale hc hA hQ hS hrep hbase hOrth hcol
  have hK (l : Fin 3) : Q₀.transpose * dQ l =
      (![0, polarFrameRate, azimuthFrameRate theta] : Fin 3 → Tensor 3) l := by
    fin_cases l <;> simp [dQ, ← Matrix.mul_assoc, hOrth]
  simpa [scale, C, param, dS, hK, Fin.sum_univ_succ, add_assoc] using h

end LeanSolid.ContinuumMechanics.Spherical
