module

public import LeanSolid.Math.BasedComponents
public import LeanSolid.ContinuumMechanics.SpatialStatics
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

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

/-- Cartesian divergence resolved along the three cylindrical unit directions.
This evaluates derivatives of the Cartesian stress, so the angular term still
includes the change in the stress basis. -/
theorem tensorDivergence_eq_directional (A : LeanSolid.Math.Vector 3 → Tensor 3)
    (x : LeanSolid.Math.Vector 3) (theta : ℝ) (i : Fin 3) :
    tensorDivergence A x i =
      (∑ j, fderiv ℝ (fun y => A y i j) x (radial theta) * radial theta j) +
      (∑ j, fderiv ℝ (fun y => A y i j) x (circumferential theta) * circumferential theta j) +
      (∑ j, fderiv ℝ (fun y => A y i j) x axial * axial j) := by
  simp only [tensorDivergence, partialDeriv, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [cartesianUnit_eq theta j]
  simp [mul_comm]

/-- At nonzero radius, the Cartesian divergence can be evaluated by derivatives
along the three coordinate curves. The angular derivative is divided by radius. -/
theorem tensorDivergence_eq_chart (A : LeanSolid.Math.Vector 3 → Tensor 3)
    (r theta z : ℝ) (hr : r ≠ 0) (i : Fin 3)
    (hA : ∀ j, DifferentiableAt ℝ (fun x => A x i j) (position r theta z)) :
    tensorDivergence A (position r theta z) i =
      (∑ j, deriv (fun s => A (position s theta z) i j) r * radial theta j) +
      (∑ j, (deriv (fun t => A (position r t z) i j) theta / r) * circumferential theta j) +
      (∑ j, deriv (fun s => A (position r theta s) i j) z * axial j) := by
  have hAngle : HasDerivAt (fun t => position r t z) (r • circumferential theta) theta :=
    hasDerivAt_pi.mpr fun j => hasDerivAt_position_angle r theta z j
  have hRad (j : Fin 3) := ((hA j).hasFDerivAt.comp_hasDerivAt r
    (hasDerivAt_position_radius r theta z)).deriv
  have hAx (j : Fin 3) := ((hA j).hasFDerivAt.comp_hasDerivAt z
    (hasDerivAt_position_height r theta z)).deriv
  have hCirc (j : Fin 3) :
      fderiv ℝ (fun x => A x i j) (position r theta z) (circumferential theta) =
        deriv (fun t => A (position r t z) i j) theta / r := by
    have h := ((hA j).hasFDerivAt.comp_hasDerivAt theta hAngle).deriv
    apply (eq_div_iff hr).2
    simpa [Function.comp_def, smul_eq_mul, mul_comm] using h.symm
  rw [tensorDivergence_eq_directional A _ theta i]
  simp_rw [hCirc, ← hRad, ← hAx]
  rfl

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
  have er := hasDerivAt_radial theta
  have et := hasDerivAt_circumferential theta
  have ez (k : Fin 3) := hasDerivAt_const theta (axial k)
  have h := ((((er i).mul (er j)).const_mul rr).add
    (((et i).mul (et j)).const_mul hoop)).add
    (hasDerivAt_const theta (zz * (axial i * axial j))) |>.add
    (((er i).mul (ez j)).add ((ez i).mul (er j)) |>.const_mul rz)
  convert h using 1
  · rfl
  · ring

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

/-- The Cauchy traction on a surface of revolution with a supplied meridional
unit normal has only radial and axial components. -/
theorem axisymmetricTraction (rr hoop zz rz theta nr nz : ℝ) :
    spatialTraction (axisymmetricStress rr hoop zz rz theta)
      (nr • radial theta + nz • axial) =
      (rr * nr + rz * nz) • radial theta + (rz * nr + zz * nz) • axial := by
  funext i
  simp only [spatialTraction, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, stress_mul_radial, stress_mul_axial]
  ring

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
