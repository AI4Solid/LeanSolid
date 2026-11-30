module

public import LeanSolid.ContinuumMechanics.Cylindrical
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Axis regularity for cylindrical stress and balance -/

@[expose] public section

namespace LeanSolid.ContinuumMechanics.Cylindrical

open LeanSolid.Math Filter
open scoped Topology

@[simp] theorem position_zero_radius (theta z : ℝ) :
    position 0 theta z = position 0 0 z := by
  simp [position]

private theorem eq_at_zero_of_right (f g : ℝ → ℝ)
    (hf : ContinuousAt f 0) (hg : ContinuousAt g 0)
    (h : f =ᶠ[𝓝[Set.Ioi (0 : ℝ)] 0] g) : f 0 = g 0 :=
  tendsto_nhds_unique (hf.continuousWithinAt.tendsto.congr' h)
    hg.continuousWithinAt.tendsto

/-- Continuity fixes the axis value of an axisymmetric stress from its positive-radius
components. Those components have one-sided limits, supplied here by continuous
representatives at radius zero. -/
theorem axisStress_eq_of_continuous (A : LeanSolid.Math.Vector 3 → Tensor 3)
    (rr hoop zz rz : ℝ → ℝ) (theta z : ℝ)
    (hA : ∀ i j, ContinuousAt (fun x => A x i j) (position 0 0 z))
    (hrr : ContinuousAt rr 0) (hhoop : ContinuousAt hoop 0)
    (hzz : ContinuousAt zz 0) (hrz : ContinuousAt rz 0)
    (hForm : ∀ᶠ r : ℝ in 𝓝[Set.Ioi (0 : ℝ)] 0,
      A (position r theta z) = axisymmetricStress (rr r) (hoop r) (zz r) (rz r) theta) :
    A (position 0 0 z) = axisymmetricStress (rr 0) (hoop 0) (zz 0) (rz 0) theta := by
  ext i j
  have hCart : ContinuousAt (fun r => A (position r theta z) i j) 0 := by
    refine ContinuousAt.comp' (f := fun r : ℝ => position r theta z)
      (g := fun x => A x i j) (x := (0 : ℝ)) ?_
      (hasDerivAt_position_radius 0 theta z).continuousAt
    simpa only [position_zero_radius] using hA i j
  have hCyl : ContinuousAt
      (fun r => axisymmetricStress (rr r) (hoop r) (zz r) (rz r) theta i j) 0 := by
    change ContinuousAt (fun r =>
      rr r * (radial theta i * radial theta j) +
      hoop r * (circumferential theta i * circumferential theta j) +
      zz r * (axial i * axial j) +
      rz r * (radial theta i * axial j + axial i * radial theta j)) 0
    exact (((hrr.mul continuousAt_const).add (hhoop.mul continuousAt_const)).add
      (hzz.mul continuousAt_const)).add (hrz.mul continuousAt_const)
  have h := eq_at_zero_of_right _ _ hCart hCyl (hForm.mono fun r eq =>
    congrArg (fun T : Tensor 3 => T i j) eq)
  simpa only [position_zero_radius] using h

/-- A continuous axisymmetric stress has equal radial and hoop stresses and zero
radial–axial shear on the axis. The axial normal stress is free. -/
theorem axisStress_compatibility (A : LeanSolid.Math.Vector 3 → Tensor 3)
    (rr hoop zz rz : ℝ → ℝ) (z : ℝ)
    (hA : ∀ i j, ContinuousAt (fun x => A x i j) (position 0 0 z))
    (hrr : ContinuousAt rr 0) (hhoop : ContinuousAt hoop 0)
    (hzz : ContinuousAt zz 0) (hrz : ContinuousAt rz 0)
    (hForm : ∀ theta, ∀ᶠ r : ℝ in 𝓝[Set.Ioi (0 : ℝ)] 0,
      A (position r theta z) = axisymmetricStress (rr r) (hoop r) (zz r) (rz r) theta) :
    rr 0 = hoop 0 ∧ rz 0 = 0 := by
  have ha := axisStress_eq_of_continuous A rr hoop zz rz 0 z hA hrr hhoop hzz hrz (hForm 0)
  have hb := axisStress_eq_of_continuous A rr hoop zz rz (Real.pi / 2) z
    hA hrr hhoop hzz hrz (hForm (Real.pi / 2))
  have eq := ha.symm.trans hb
  constructor
  · have h := congrArg (fun T : Tensor 3 => T 0 0) eq
    simpa [axisymmetricStress, radial, circumferential, axial] using h
  · have h := congrArg (fun T : Tensor 3 => T 0 2) eq
    simpa [axisymmetricStress, radial, circumferential, axial] using h

/-- A continuous axisymmetric body force with no circumferential component has
zero radial component on the axis, where only the axial component can remain. -/
theorem axisBodyForce_radial_zero (b : LeanSolid.Math.Vector 3 → LeanSolid.Math.Vector 3)
    (br bz : ℝ → ℝ) (z : ℝ)
    (hb : ContinuousAt (fun x => b x 0) (position 0 0 z))
    (hr : ContinuousAt br 0)
    (hForm : ∀ theta, ∀ᶠ r : ℝ in 𝓝[Set.Ioi (0 : ℝ)] 0,
      b (position r theta z) = br r • radial theta + bz r • axial) : br 0 = 0 := by
  have h (theta : ℝ) : b (position 0 0 z) 0 = br 0 * Real.cos theta := by
    have hRay : ContinuousAt (fun r => b (position r theta z) 0) 0 := by
      refine ContinuousAt.comp' (f := fun r : ℝ => position r theta z)
        (g := fun x => b x 0) (x := (0 : ℝ)) ?_
        (hasDerivAt_position_radius 0 theta z).continuousAt
      simpa only [position_zero_radius] using hb
    have hEq : (fun r => b (position r theta z) 0) =ᶠ[𝓝[Set.Ioi (0 : ℝ)] 0]
        fun r => br r * Real.cos theta := by
      filter_upwards [hForm theta] with r eq
      simpa [radial, axial] using congrFun eq (0 : Fin 3)
    simpa only [position_zero_radius] using
      eq_at_zero_of_right _ (fun r => br r * Real.cos theta) hRay
        (hr.mul continuousAt_const) hEq
  have h0 := h 0
  have hRight := h (Real.pi / 2)
  simpa using h0.symm.trans hRight

/-- Strong equilibrium extends to the axis if the three-dimensional residual is
continuous there and vanishes approaching along a radial ray. -/
theorem axisEquilibrium_of_continuous (A : LeanSolid.Math.Vector 3 → Tensor 3)
    (b : LeanSolid.Math.Vector 3 → LeanSolid.Math.Vector 3) (theta z : ℝ)
    (hcont : ∀ i, ContinuousAt (fun x => (tensorDivergence A x + b x) i) (position 0 0 z))
    (hBal : ∀ᶠ r : ℝ in 𝓝[Set.Ioi (0 : ℝ)] 0,
      tensorDivergence A (position r theta z) + b (position r theta z) = 0) :
    tensorDivergence A (position 0 0 z) + b (position 0 0 z) = 0 := by
  funext i
  have hCart : ContinuousAt (fun r => (tensorDivergence A (position r theta z) +
      b (position r theta z)) i) 0 := by
    refine ContinuousAt.comp' (f := fun r : ℝ => position r theta z)
      (g := fun x => (tensorDivergence A x + b x) i) (x := (0 : ℝ)) ?_
      (hasDerivAt_position_radius 0 theta z).continuousAt
    simpa only [position_zero_radius] using hcont i
  have h := eq_at_zero_of_right _ (fun _ => 0) hCart continuousAt_const
    (hBal.mono fun r eq => congrFun eq i)
  simpa only [position_zero_radius, Pi.zero_apply] using h

/-- A vanishing numerator with a finite radial derivative has a finite quotient
limit at the axis. The value is the radial derivative at zero. -/
theorem axisCurvatureTerm_tendsto {f : ℝ → ℝ} {d : ℝ} (h0 : f 0 = 0)
    (hDeriv : HasDerivAt f d 0) :
    Tendsto (fun r => f r / r) (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 d) := by
  have h := hDeriv.tendsto_slope.mono_left (nhdsGT_le_nhdsNE (0 : ℝ))
  exact h.congr fun r => by rw [slope_def_field, h0, sub_zero, sub_zero]

/-- Both curvature terms have finite axis limits under the stress compatibility
conditions and radial differentiability. -/
theorem axisymmetricCurvatureTerms_tendsto {rr hoop rz : ℝ → ℝ} {drr dHoop dRz : ℝ}
    (hEqual : rr 0 = hoop 0) (hShear : rz 0 = 0)
    (hrr : HasDerivAt rr drr 0) (hHoop : HasDerivAt hoop dHoop 0)
    (hRz : HasDerivAt rz dRz 0) :
    Tendsto (fun r => (rr r - hoop r) / r) (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 (drr - dHoop)) ∧
      Tendsto (fun r => rz r / r) (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 dRz) :=
  ⟨axisCurvatureTerm_tendsto (sub_eq_zero.mpr hEqual) (hrr.sub hHoop),
    axisCurvatureTerm_tendsto hShear hRz⟩

/-- Componentwise continuously differentiable stress and continuous body force
give a continuous Cartesian balance residual at the axis. -/
theorem axisEquilibrium_of_contDiff (A : LeanSolid.Math.Vector 3 → Tensor 3)
    (b : LeanSolid.Math.Vector 3 → LeanSolid.Math.Vector 3) (theta z : ℝ)
    (hA : ∀ i j, ContDiffAt ℝ 1 (fun x => A x i j) (position 0 0 z))
    (hb : ∀ i, ContinuousAt (fun x => b x i) (position 0 0 z))
    (hBal : ∀ᶠ r : ℝ in 𝓝[Set.Ioi (0 : ℝ)] 0,
      tensorDivergence A (position r theta z) + b (position r theta z) = 0) :
    tensorDivergence A (position 0 0 z) + b (position 0 0 z) = 0 := by
  refine axisEquilibrium_of_continuous A b theta z (fun i => ?_) hBal
  change ContinuousAt (fun x => (∑ j, partialDeriv (fun y => A y i j) j x) + b x i) _
  refine ContinuousAt.add ?_ (hb i)
  rw [show (fun x => ∑ j, partialDeriv (fun y => A y i j) j x) =
    fun x => partialDeriv (fun y => A y i 0) 0 x +
      (partialDeriv (fun y => A y i 1) 1 x + partialDeriv (fun y => A y i 2) 2 x) by
    funext x
    simp [Fin.sum_univ_succ]]
  have h (j : Fin 3) : ContinuousAt (partialDeriv (fun y => A y i j) j) (position 0 0 z) :=
    ((hA i j).continuousAt_fderiv (by decide)).clm_apply continuousAt_const
  exact (h 0).add ((h 1).add (h 2))

/-- A Cartesian reconstruction using smooth profiles of squared radius and height.
The difference of radial and hoop stress carries a factor `r²` and radial–axial
shear carries a factor `r`. This form contains no division by the radius. -/
noncomputable def regularAxisStress (hoop difference normal shear : ℝ × ℝ → ℝ)
    (x : LeanSolid.Math.Vector 3) : Tensor 3 :=
  let q := (x 0 ^ 2 + x 1 ^ 2, x 2)
  let v : LeanSolid.Math.Vector 3 := ![x 0, x 1, 0]
  hoop q • (1 - Matrix.vecMulVec axial axial) +
    difference q • Matrix.vecMulVec v v + normal q • Matrix.vecMulVec axial axial +
    shear q • (Matrix.vecMulVec v axial + Matrix.vecMulVec axial v)

/-- Smooth profiles supply a continuously differentiable Cartesian stress even at the axis. -/
theorem regularAxisStress_contDiff (hoop difference normal shear : ℝ × ℝ → ℝ)
    (hh : ContDiff ℝ 1 hoop) (hd : ContDiff ℝ 1 difference)
    (hn : ContDiff ℝ 1 normal) (hs : ContDiff ℝ 1 shear) (i j : Fin 3) :
    ContDiff ℝ 1 (fun x => regularAxisStress hoop difference normal shear x i j) := by
  simp only [regularAxisStress, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;> simp [axial] <;> fun_prop

/-- The regular Cartesian reconstruction agrees with the cylindrical stress along
the parametrization, including at radius zero. -/
theorem regularAxisStress_position (hoop difference normal shear : ℝ × ℝ → ℝ)
    (r theta z : ℝ) :
    regularAxisStress hoop difference normal shear (position r theta z) =
      axisymmetricStress (hoop (r ^ 2, z) + r ^ 2 * difference (r ^ 2, z))
        (hoop (r ^ 2, z)) (normal (r ^ 2, z)) (r * shear (r ^ 2, z)) theta := by
  have hq : (r * Real.cos theta) ^ 2 + (r * Real.sin theta) ^ 2 = r ^ 2 := by
    linear_combination r ^ 2 * Real.sin_sq_add_cos_sq theta
  have hv : (![r * Real.cos theta, r * Real.sin theta, 0] : LeanSolid.Math.Vector 3) =
      r • radial theta := by
    funext i
    fin_cases i <;> simp [radial]
  have hp : (1 : Tensor 3) - Matrix.vecMulVec axial axial =
      Matrix.vecMulVec (radial theta) (radial theta) +
        Matrix.vecMulVec (circumferential theta) (circumferential theta) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [radial, circumferential, axial] <;>
      nlinarith [Real.sin_sq_add_cos_sq theta]
  simp only [regularAxisStress, position, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  rw [hq, hv, hp]
  ext i j
  simp [axisymmetricStress, Matrix.vecMulVec_apply, smul_eq_mul]
  ring

end LeanSolid.ContinuumMechanics.Cylindrical
