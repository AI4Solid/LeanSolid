module

public import LeanSolid.ContinuumMechanics.Spherical.Divergence
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! # Spherically symmetric stress and divergence -/

@[expose] public section

namespace LeanSolid.ContinuumMechanics.Spherical

open LeanSolid.Math Filter
open scoped RealInnerProductSpace Topology

/-- Cartesian stress reconstructed from radial and common tangential components. -/
noncomputable def sphericalStress (rr tangential theta phi : ℝ) : Tensor 3 :=
  tangential • 1 + (rr - tangential) • Matrix.vecMulVec (radial theta phi) (radial theta phi)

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
  rw [← deriv_tensor_mulVec _ _ _ _ (fun j => ((hA j).hasFDerivAt.comp_hasDerivAt r
      (hasDerivAt_position_radius r theta phi)).differentiableAt),
    ← deriv_tensor_mulVec _ _ _ _ (fun j => ((hA j).hasFDerivAt.comp_hasDerivAt theta
      (hasDerivAt_position_polar r theta phi)).differentiableAt),
    ← deriv_tensor_mulVec _ _ _ _ (fun j => ((hA j).hasFDerivAt.comp_hasDerivAt phi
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
