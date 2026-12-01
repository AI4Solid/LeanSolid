module

public import LeanSolid.Math.Calculus.FrameDivergence
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import LeanSolid.Math.Calculus.MovingFrameDivergence
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Spherical coordinates and their moving orthonormal frame

The directions are ordered radial, polar, azimuthal. The polar angle is measured
from the positive Cartesian z axis. The chart is regular for positive radius
and polar angle strictly between zero and pi.
-/

@[expose] public section

namespace LeanSolid.ContinuumMechanics.Spherical

open LeanSolid.Math
open scoped RealInnerProductSpace Topology
open Filter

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

/-- Cartesian stress reconstructed from radial and common tangential components. -/
noncomputable def sphericalStress (rr tangential theta phi : ℝ) : Tensor 3 :=
  tangential • 1 + (rr - tangential) • Matrix.vecMulVec (radial theta phi) (radial theta phi)

private theorem frame_dot (theta phi : ℝ) (i j : Fin 3) :
    dotProduct (frame theta phi i) (frame theta phi j) = if i = j then 1 else 0 := by
  have h := orthonormal_iff_ite.mp (frame_orthonormal theta phi) i j
  simpa [PiLp.inner_apply, dotProduct, mul_comm] using h

/-- The columns are the spherical unit vectors expressed in Cartesian coordinates. -/
noncomputable def frameMatrix (theta phi : ℝ) : Tensor 3 :=
  Matrix.of fun i j => frame theta phi j i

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

private theorem angleStress_apply_deriv (rr tangential s t : ℝ)
    (e : ℝ → LeanSolid.Math.Vector 3) (w : LeanSolid.Math.Vector 3)
    (he : HasDerivAt e (s • w) t) (hOrth : dotProduct (e t) w = 0)
    (hUnit : dotProduct w w = 1) (i : Fin 3) :
    HasDerivAt (fun a => tangential * w i + (rr - tangential) * (e a i * dotProduct (e a) w))
      ((rr - tangential) * e t i * s) t := by
  -- Only the radial column varies in the anisotropic correction. The isotropic
  -- term is already in Cartesian coordinates and has zero angular derivative.
  let col (v : LeanSolid.Math.Vector 3) : Tensor 3 := Matrix.of fun i j =>
    if j = 0 then v i else 0
  have hcol : HasTensorDerivAt (fun a => col (e a)) (col (s • w)) t := by
    intro i j
    by_cases hj : j = 0
    · simpa [col, hj] using hasDerivAt_pi.mp he i
    · simpa [col, hj] using hasDerivAt_const t (0 : ℝ)
  have hOuter (u v : LeanSolid.Math.Vector 3) :
      col u * (col v).transpose = Matrix.vecMulVec u v := by
    ext i j
    simp [col, Matrix.mul_apply, Function.swap, Matrix.vecMulVec_apply]
  have hProd : HasTensorDerivAt (fun a => Matrix.vecMulVec (e a) (e a))
      (Matrix.vecMulVec (s • w) (e t) + Matrix.vecMulVec (e t) (s • w)) t := by
    simpa only [Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, add_zero, hOuter] using
      hcol.frameConjugation (hasTensorDerivAt_const 1 t)
  have h := HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
    (hProd i j).mul_const (w j)
  have hdot : dotProduct (s • w) w = s := by
    simp [dotProduct, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum,
      show (∑ j, w j * w j) = 1 from hUnit]
  have hContract : HasDerivAt (fun a => e a i * dotProduct (e a) w)
      (e t i * s) t := by
    have h' : HasDerivAt (fun a => (Matrix.vecMulVec (e a) (e a)).mulVec w i)
        (e t i * s) t := by
      change HasDerivAt _ _ _ at h
      have hsum := h
      change HasDerivAt (fun a => (Matrix.vecMulVec (e a) (e a)).mulVec w i)
        (((Matrix.vecMulVec (s • w) (e t) + Matrix.vecMulVec (e t) (s • w)).mulVec w) i)
        t at hsum
      simpa only [Matrix.add_mulVec, Matrix.vecMulVec_mulVec, hOrth, hdot, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, op_smul_eq_mul, mul_zero, zero_add] using hsum
    simpa [Matrix.vecMulVec_mulVec, smul_eq_mul, mul_comm] using h'
  simpa [mul_assoc] using
    (hasDerivAt_const t (tangential * w i)).fun_add (hContract.const_mul (rr - tangential))

private theorem deriv_mulVec (T : ℝ → Tensor 3) (v : LeanSolid.Math.Vector 3)
    (t : ℝ) (i : Fin 3) (h : ∀ j, DifferentiableAt ℝ (fun a => T a i j) t) :
    deriv (fun a => (T a).mulVec v i) t = ∑ j, deriv (fun a => T a i j) t * v j :=
  (HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
    (h j).hasDerivAt.mul_const (v j)).deriv

/-- The divergence of a spherically symmetric stress in the regular part of the
spherical chart. Each of the two tangential directions contributes one curvature term. -/
theorem tensorDivergence_spherical (A : LeanSolid.Math.Vector 3 → Tensor 3)
    (rr tangential : ℝ → ℝ) (r theta phi : ℝ) (hr : r ≠ 0)
    (hs : Real.sin theta ≠ 0) (i : Fin 3)
    (hA : ∀ j, DifferentiableAt ℝ (fun x => A x i j) (position r theta phi))
    (hForm : ∀ᶠ a in 𝓝 r, ∀ t p, A (position a t p) = sphericalStress (rr a) (tangential a) t p)
    (hrr : DifferentiableAt ℝ rr r) :
    tensorDivergence A (position r theta phi) i =
      (deriv rr r + 2 * (rr r - tangential r) / r) * radial theta phi i := by
  have herr : dotProduct (radial theta phi) (radial theta phi) = 1 := by
    simpa [frame] using frame_dot theta phi 0 0
  have dRad : deriv (fun a => (A (position a theta phi)).mulVec (radial theta phi) i) r =
      deriv rr r * radial theta phi i := by
    apply ((hrr.hasDerivAt.mul_const (radial theta phi i)).congr_of_eventuallyEq ?_).deriv
    filter_upwards [hForm] with a ha
    rw [ha theta phi]
    simp [sphericalStress, Matrix.add_mulVec, Matrix.smul_mulVec,
      Matrix.vecMulVec_mulVec, herr, smul_eq_mul]
    ring
  have action (a t p : ℝ) (w : LeanSolid.Math.Vector 3) :
      (sphericalStress (rr a) (tangential a) t p).mulVec w i =
        tangential a * w i + (rr a - tangential a) * (radial t p i * dotProduct (radial t p) w) := by
    simp [sphericalStress, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec,
      smul_eq_mul, mul_comm]
  have dPolar : deriv (fun a => (A (position r a phi)).mulVec (polar theta phi) i) theta =
      (rr r - tangential r) * radial theta phi i := by
    have hOrth : dotProduct (radial theta phi) (polar theta phi) = 0 := by
      simpa [frame] using frame_dot theta phi 0 1
    have hUnit : dotProduct (polar theta phi) (polar theta phi) = 1 := by
      simpa [frame] using frame_dot theta phi 1 1
    have h := angleStress_apply_deriv (rr r) (tangential r) 1 theta (fun t => radial t phi)
      (polar theta phi) (by simpa using hasDerivAt_radial_polar theta phi) hOrth hUnit i
    have h' := h.congr_of_eventuallyEq (f₁ := fun a => (A (position r a phi)).mulVec (polar theta phi) i)
      (Filter.Eventually.of_forall fun a =>
        (congrArg (fun T : Tensor 3 => T.mulVec (polar theta phi) i)
          (hForm.self_of_nhds a phi)).trans (action r a phi _))
    simpa using h'.deriv
  have dAz : deriv (fun a => (A (position r theta a)).mulVec (azimuthal phi) i) phi =
      (rr r - tangential r) * radial theta phi i * Real.sin theta := by
    have hOrth : dotProduct (radial theta phi) (azimuthal phi) = 0 := by
      simpa [frame] using frame_dot theta phi 0 2
    have hUnit : dotProduct (azimuthal phi) (azimuthal phi) = 1 := by
      simpa [frame] using frame_dot theta phi 2 2
    have h := angleStress_apply_deriv (rr r) (tangential r) (Real.sin theta) phi
      (radial theta) (azimuthal phi) (hasDerivAt_radial_azimuth theta phi) hOrth hUnit i
    exact (h.congr_of_eventuallyEq (f₁ := fun a => (A (position r theta a)).mulVec (azimuthal phi) i)
      (Filter.Eventually.of_forall fun a =>
        (congrArg (fun T : Tensor 3 => T.mulVec (azimuthal phi) i)
          (hForm.self_of_nhds theta a)).trans (action r theta a _))).deriv
  rw [tensorDivergence_eq_chart A r theta phi hr hs i hA]
  simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
  rw [← deriv_mulVec _ _ _ _ (fun j => ((hA j).hasFDerivAt.comp_hasDerivAt r
      (hasDerivAt_position_radius r theta phi)).differentiableAt),
    ← deriv_mulVec _ _ _ _ (fun j => ((hA j).hasFDerivAt.comp_hasDerivAt theta
      (hasDerivAt_position_polar r theta phi)).differentiableAt),
    ← deriv_mulVec _ _ _ _ (fun j => ((hA j).hasFDerivAt.comp_hasDerivAt phi
      (hasDerivAt_position_azimuth r theta phi)).differentiableAt), dRad, dPolar, dAz]
  field_simp
  ring

/-- For a continuously differentiable Cartesian stress, the radial divergence
formula extends to the polar axis at every nonzero radius. -/
theorem tensorDivergence_spherical_closedAngles (A : LeanSolid.Math.Vector 3 → Tensor 3)
    (rr tangential : ℝ → ℝ) (r theta phi : ℝ) (hr : r ≠ 0)
    (hTheta : theta ∈ Set.Icc 0 Real.pi) (i : Fin 3)
    (hA : ∀ j, ContDiff ℝ 1 (fun x => A x i j))
    (hForm : ∀ᶠ a in 𝓝 r, ∀ t p, A (position a t p) = sphericalStress (rr a) (tangential a) t p)
    (hrr : DifferentiableAt ℝ rr r) :
    tensorDivergence A (position r theta phi) i =
      (deriv rr r + 2 * (rr r - tangential r) / r) * radial theta phi i := by
  have hpart (j : Fin 3) : Continuous (partialDeriv (fun x => A x i j) j) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    exact ((hA j).contDiffAt.continuousAt_fderiv (by decide)).clm_apply continuousAt_const
  have hDiv : Continuous (fun x => tensorDivergence A x i) := by
    rw [show (fun x => tensorDivergence A x i) =
      partialDeriv (fun x => A x i 0) 0 +
        (partialDeriv (fun x => A x i 1) 1 + partialDeriv (fun x => A x i 2) 2) by
      funext x
      simp [tensorDivergence, Fin.sum_univ_succ]]
    exact (hpart 0).add ((hpart 1).add (hpart 2))
  have hPos : Continuous (fun t => position r t phi) :=
    continuous_iff_continuousAt.mpr fun t => (hasDerivAt_position_polar r t phi).continuousAt
  have hRad : Continuous (fun t => radial t phi i) := continuous_iff_continuousAt.mpr fun t =>
    (hasDerivAt_pi.mp (hasDerivAt_radial_polar t phi) i).continuousAt
  have hClosed := isClosed_eq (hDiv.comp hPos)
    (continuous_const.mul hRad : Continuous (fun t =>
      (deriv rr r + 2 * (rr r - tangential r) / r) * radial t phi i))
  have hInside : Set.Ioo 0 Real.pi ⊆ {t | tensorDivergence A (position r t phi) i =
      (deriv rr r + 2 * (rr r - tangential r) / r) * radial t phi i} := by
    intro t ht
    exact tensorDivergence_spherical A rr tangential r t phi hr
      (Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2).ne' i
      (fun j => (hA j).differentiable (by decide) _) hForm hrr
  rw [← closure_Ioo Real.pi_ne_zero.symm] at hTheta
  exact closure_minimal hInside hClosed hTheta

end LeanSolid.ContinuumMechanics.Spherical
