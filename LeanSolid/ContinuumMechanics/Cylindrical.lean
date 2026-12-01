module

public import LeanSolid.ContinuumMechanics.Cylindrical.Divergence
public import LeanSolid.ContinuumMechanics.BasedStatics
import LeanSolid.Math.Calculus.MovingFrameDivergence
import Mathlib.Tactic.FinCases
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Ring

/-! # Axisymmetric stress, traction, and equilibrium -/

@[expose] public section

namespace LeanSolid.ContinuumMechanics.Cylindrical

open LeanSolid.Math
open scoped RealInnerProductSpace Topology
open Filter

/-- Cauchy stress components in the cylindrical frame at the given angle. -/
noncomputable def axisymmetricStressBased (rr hoop zz rz theta : ℝ) :
    BasedMatrix (basis theta).toBasis (basis theta).toBasis :=
  ⟨!![rr, 0, rz; 0, hoop, 0; rz, 0, zz]⟩

/-- Cartesian stress of a symmetric axisymmetric state with no circumferential
shear. The inputs are radial, hoop, axial and radial–axial stress components. -/
noncomputable def axisymmetricStress (rr hoop zz rz theta : ℝ) : Tensor 3 :=
  rr • Matrix.vecMulVec (radial theta) (radial theta) +
    hoop • Matrix.vecMulVec (circumferential theta) (circumferential theta) +
    zz • Matrix.vecMulVec axial axial +
    rz • (Matrix.vecMulVec (radial theta) axial + Matrix.vecMulVec axial (radial theta))

/-- The angular derivative of the Cartesian stress at fixed cylindrical stress
components. It includes the rotation of both tensor indices. -/
theorem hasDerivAt_axisymmetricStress_angle (rr hoop zz rz theta : ℝ) (i j : Fin 3) :
    HasDerivAt (fun t => axisymmetricStress rr hoop zz rz t i j)
      ((rr - hoop) * (circumferential theta i * radial theta j +
        radial theta i * circumferential theta j) +
        rz * (circumferential theta i * axial j + axial i * circumferential theta j)) theta := by
  let Q (t : ℝ) : Tensor 3 :=
    Matrix.of fun m l => (![radial t, circumferential t, axial] l) m
  let D : Tensor 3 :=
    Matrix.of fun m l => (![circumferential theta, -radial theta, 0] l) m
  let S := (axisymmetricStressBased rr hoop zz rz theta).components
  have hQ : HasTensorDerivAt Q D theta := by
    intro m l
    fin_cases l
    · exact hasDerivAt_radial theta m
    · exact hasDerivAt_circumferential theta m
    · exact hasDerivAt_const theta (axial m)
  have hRep (t : ℝ) : axisymmetricStress rr hoop zz rz t = Q t * S * (Q t).transpose := by
    ext m l
    simp [axisymmetricStress, Q, S, axisymmetricStressBased, Function.swap, Matrix.mul_apply, Matrix.vecMulVec_apply,
      Fin.sum_univ_succ, smul_eq_mul]
    ring
  have h := hQ.frameConjugation (hasTensorDerivAt_const S theta) i j
  convert h using 1
  · exact funext fun t => congrArg (fun M : Tensor 3 => M i j) (hRep t)
  · simp [Q, D, S, axisymmetricStressBased, Function.swap, Matrix.mul_apply, Fin.sum_univ_succ]
    ring

/-- Contracting the angular stress derivative against the unit circumferential
direction gives the curvature terms before division by the radius. -/
theorem angularStressDerivative_contraction (rr hoop zz rz theta : ℝ) (i : Fin 3) :
    (∑ j, deriv (fun t => axisymmetricStress rr hoop zz rz t i j) theta *
      circumferential theta j) = (rr - hoop) * radial theta i + rz * axial i := by
  simp_rw [(hasDerivAt_axisymmetricStress_angle rr hoop zz rz theta i _).deriv]
  have hrt : (∑ j, radial theta j * circumferential theta j) = 0 := by
    simp [radial, circumferential, Fin.sum_univ_succ]
    ring
  have htt : (∑ j, circumferential theta j * circumferential theta j) = 1 := by
    simpa [circumferential, Fin.sum_univ_succ, pow_two] using Real.sin_sq_add_cos_sq theta
  have hzt : (∑ j, axial j * circumferential theta j) = 0 := by
    simp [axial, circumferential, Fin.sum_univ_succ]
  calc
    _ = (rr - hoop) * (circumferential theta i * (∑ j, radial theta j * circumferential theta j) +
        radial theta i * (∑ j, circumferential theta j * circumferential theta j)) +
        rz * (circumferential theta i * (∑ j, axial j * circumferential theta j) +
          axial i * (∑ j, circumferential theta j * circumferential theta j)) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    _ = _ := by simp [hrt, htt, hzt]

private theorem stress_mul_radial (rr hoop zz rz theta : ℝ) (i : Fin 3) :
    (axisymmetricStress rr hoop zz rz theta).mulVec (radial theta) i =
      rr * radial theta i + rz * axial i := by
  have hrr : dotProduct (radial theta) (radial theta) = 1 := by
    simpa [dotProduct, radial, Fin.sum_univ_succ, pow_two, add_comm] using
      Real.sin_sq_add_cos_sq theta
  have htr : dotProduct (circumferential theta) (radial theta) = 0 := by
    simp [dotProduct, radial, circumferential, Fin.sum_univ_succ]
    ring
  have hzr : dotProduct axial (radial theta) = 0 := by
    simp [dotProduct, axial, radial, Fin.sum_univ_succ]
  simp [axisymmetricStress, Matrix.add_mulVec, Matrix.smul_mulVec,
    Matrix.vecMulVec_mulVec, hrr, htr, hzr, smul_eq_mul]

private theorem stress_mul_axial (rr hoop zz rz theta : ℝ) (i : Fin 3) :
    (axisymmetricStress rr hoop zz rz theta).mulVec axial i =
      rz * radial theta i + zz * axial i := by
  have hrz : dotProduct (radial theta) axial = 0 := by
    simp [dotProduct, axial, radial, Fin.sum_univ_succ]
  have htz : dotProduct (circumferential theta) axial = 0 := by
    simp [dotProduct, axial, circumferential, Fin.sum_univ_succ]
  have hzz : dotProduct axial axial = 1 := by simp [dotProduct, axial, Fin.sum_univ_succ]
  simp [axisymmetricStress, Matrix.add_mulVec, Matrix.smul_mulVec,
    Matrix.vecMulVec_mulVec, hrz, htz, hzz, smul_eq_mul, add_comm]

/-- A meridional normal and its resulting traction use the same cylindrical basis. -/
theorem axisymmetricTractionBased_components (rr hoop zz rz theta nr nz : ℝ) :
    (spatialTractionBased (axisymmetricStressBased rr hoop zz rz theta)
      ⟨![nr, 0, nz]⟩).components = ![rr * nr + rz * nz, 0, rz * nr + zz * nz] := by
  funext i
  fin_cases i <;> simp [spatialTractionBased_components, spatialTraction, axisymmetricStressBased,
    Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

/-- The Cauchy traction on a surface of revolution with a supplied meridional
unit normal has only radial and axial components. -/
theorem axisymmetricTraction (rr hoop zz rz theta nr nz : ℝ) :
    spatialTraction (axisymmetricStress rr hoop zz rz theta)
      (nr • radial theta + nz • axial) =
      (rr * nr + rz * nz) • radial theta + (rz * nr + zz * nz) • axial := by
  let traction := spatialTractionBased (axisymmetricStressBased rr hoop zz rz theta)
    ⟨![nr, 0, nz]⟩
  have hCartesian : spatialTraction (axisymmetricStress rr hoop zz rz theta)
      (nr • radial theta + nz • axial) =
      traction.components 0 • radial theta + traction.components 2 • axial := by
    funext i
    simp only [spatialTraction, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, stress_mul_radial, stress_mul_axial]
    simp [traction, spatialTractionBased_components, spatialTraction, axisymmetricStressBased,
      Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    ring
  rw [hCartesian, show traction.components = _ from
    axisymmetricTractionBased_components rr hoop zz rz theta nr nz]
  rfl

private theorem deriv_mulVec (T : ℝ → Tensor 3) (v : LeanSolid.Math.Vector 3)
    (t : ℝ) (i : Fin 3) (h : ∀ j, DifferentiableAt ℝ (fun s => T s i j) t) :
    deriv (fun s => (T s).mulVec v i) t = ∑ j, deriv (fun s => T s i j) t * v j :=
  (HasDerivAt.fun_sum (u := Finset.univ)
    fun j _ => (h j).hasDerivAt.mul_const (v j)).deriv

/-- The Cartesian divergence of a reconstructed, no-swirl axisymmetric stress.
The differentiability hypotheses refer to the Cartesian field and to the scalar
components along the radius and height curves used by the formula. -/
theorem tensorDivergence_axisymmetric (A : LeanSolid.Math.Vector 3 → Tensor 3)
    (rr hoop zz rz : ℝ → ℝ → ℝ) (r theta z : ℝ) (hr : 0 < r) (i : Fin 3)
    (hA : ∀ j, DifferentiableAt ℝ (fun x => A x i j) (position r theta z))
    (hForm : ∀ᶠ q : ℝ × ℝ in 𝓝 (r, z), ∀ t, A (position q.1 t q.2) =
      axisymmetricStress (rr q.1 q.2) (hoop q.1 q.2) (zz q.1 q.2) (rz q.1 q.2) t)
    (hrr : DifferentiableAt ℝ (fun s => rr s z) r)
    (hrz : DifferentiableAt ℝ (fun s => rz s z) r)
    (hzr : DifferentiableAt ℝ (rz r) z) (hzz : DifferentiableAt ℝ (zz r) z) :
    tensorDivergence A (position r theta z) i =
      (deriv (fun s => rr s z) r + deriv (rz r) z + (rr r z - hoop r z) / r) * radial theta i +
      (deriv (fun s => rz s z) r + deriv (zz r) z + rz r z / r) * axial i := by
  have nearRad : Tendsto (fun s : ℝ => (s, z)) (𝓝 r) (𝓝 (r, z)) :=
    (continuousAt_id.prodMk continuousAt_const).tendsto
  have nearAx : Tendsto (fun s : ℝ => (r, s)) (𝓝 z) (𝓝 (r, z)) :=
    (continuousAt_const.prodMk continuousAt_id).tendsto
  have dr := (hrr.hasDerivAt.mul_const (radial theta i)).add
    (hrz.hasDerivAt.mul_const (axial i))
  have dRad := (dr.congr_of_eventuallyEq (f₁ := fun s => (A (position s theta z)).mulVec
      (radial theta) i) (by
    filter_upwards [nearRad.eventually hForm] with s hs
    exact (congrArg (fun T : Tensor 3 => T.mulVec (radial theta) i) (hs theta)).trans
      (stress_mul_radial _ _ _ _ _ _))).deriv
  have dz := (hzr.hasDerivAt.mul_const (radial theta i)).add
    (hzz.hasDerivAt.mul_const (axial i))
  have dAx := (dz.congr_of_eventuallyEq (f₁ := fun s => (A (position r theta s)).mulVec axial i)
    (by
      filter_upwards [nearAx.eventually hForm] with s hs
      exact (congrArg (fun T : Tensor 3 => T.mulVec axial i) (hs theta)).trans
        (stress_mul_axial _ _ _ _ _ _))).deriv
  have angle (j : Fin 3) :
      deriv (fun t => A (position r t z) i j) theta =
        deriv (fun t => axisymmetricStress (rr r z) (hoop r z) (zz r z) (rz r z) t i j) theta := by
    have eqFun : (fun t => A (position r t z) i j) =
        (fun t => axisymmetricStress (rr r z) (hoop r z) (zz r z) (rz r z) t i j) := by
      funext t
      exact congrArg (fun T : Tensor 3 => T i j) (hForm.self_of_nhds t)
    rw [eqFun]
  rw [tensorDivergence_eq_chart A r theta z hr.ne' i hA,
    ← deriv_mulVec _ _ _ _ (fun j => ((hA j).hasFDerivAt.comp_hasDerivAt r
      (hasDerivAt_position_radius r theta z)).differentiableAt),
    ← deriv_mulVec _ _ _ _ (fun j => ((hA j).hasFDerivAt.comp_hasDerivAt z
      (hasDerivAt_position_height r theta z)).differentiableAt), dRad, dAx]
  simp_rw [angle, div_mul_eq_mul_div]
  rw [← Finset.sum_div, angularStressDerivative_contraction]
  ring

/-- Off the axis, three-dimensional pointwise force balance for the reconstructed
stress and a body force with no circumferential component is equivalent to the
two meridional equations. Each equation retains its cylindrical curvature term. -/
theorem axisymmetric_equilibrium_iff (A : LeanSolid.Math.Vector 3 → Tensor 3)
    (rr hoop zz rz : ℝ → ℝ → ℝ) (r theta z br bz : ℝ) (hr : 0 < r)
    (hA : ∀ i j, DifferentiableAt ℝ (fun x => A x i j) (position r theta z))
    (hForm : ∀ᶠ q : ℝ × ℝ in 𝓝 (r, z), ∀ t, A (position q.1 t q.2) =
      axisymmetricStress (rr q.1 q.2) (hoop q.1 q.2) (zz q.1 q.2) (rz q.1 q.2) t)
    (hrr : DifferentiableAt ℝ (fun s => rr s z) r)
    (hrz : DifferentiableAt ℝ (fun s => rz s z) r)
    (hzr : DifferentiableAt ℝ (rz r) z) (hzz : DifferentiableAt ℝ (zz r) z) :
    tensorDivergence A (position r theta z) +
      (br • radial theta + bz • axial) = 0 ↔
      deriv (fun s => rr s z) r + deriv (rz r) z + (rr r z - hoop r z) / r + br = 0 ∧
      deriv (fun s => rz s z) r + deriv (zz r) z + rz r z / r + bz = 0 := by
  let a := deriv (fun s => rr s z) r + deriv (rz r) z + (rr r z - hoop r z) / r + br
  let d := deriv (fun s => rz s z) r + deriv (zz r) z + rz r z / r + bz
  have hsum (i : Fin 3) : (tensorDivergence A (position r theta z) +
      (br • radial theta + bz • axial)) i = a * radial theta i + d * axial i := by
    change tensorDivergence A (position r theta z) i +
      (br * radial theta i + bz * axial i) = _
    rw [tensorDivergence_axisymmetric A rr hoop zz rz r theta z hr i (hA i)
      hForm hrr hrz hzr hzz]
    dsimp [a, d]
    ring
  change _ ↔ a = 0 ∧ d = 0
  constructor
  · intro h
    have hcomp (i : Fin 3) : a * radial theta i + d * axial i = 0 :=
      (hsum i).symm.trans (congrFun h i)
    have hx : a * Real.cos theta = 0 := by
      simpa [radial, axial] using hcomp 0
    have hy : a * Real.sin theta = 0 := by
      simpa [radial, axial] using hcomp 1
    have hz : d = 0 := by simpa [radial, axial] using hcomp 2
    refine ⟨?_, hz⟩
    by_contra ha
    have hc := (mul_eq_zero.mp hx).resolve_left ha
    have hs := (mul_eq_zero.mp hy).resolve_left ha
    simpa [hc, hs] using Real.sin_sq_add_cos_sq theta
  · rintro ⟨ha, hd⟩
    funext i
    simp [hsum, ha, hd]

end LeanSolid.ContinuumMechanics.Cylindrical
