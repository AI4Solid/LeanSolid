module

public import LeanSolid.LinearElasticity.Kinematics
public import LeanSolid.Constitutive.LinearElasticity.Lame
public import LeanSolid.ContinuumMechanics.CylindricalAxis
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-! # Solid cylinder under uniform lateral pressure

An exact solution of three-dimensional small-strain isotropic elasticity with
zero body force. The side carries inward pressure and both end faces are free
of traction. Boundary conditions are posed facewise, away from the circular
rims where the outward unit normal is not unique.
-/

@[expose] public section

namespace LeanSolid.LinearElasticity.PressurizedCylinder

open LeanSolid.Math LeanSolid.ContinuumMechanics
open Cylindrical

/-- The constant Cartesian Cauchy stress for positive inward pressure `p`. -/
noncomputable def pressureStress (p : ℝ) : Tensor 3 :=
  Matrix.diagonal ![-p, -p, 0]

/-- Affine displacement obtained by applying the three-dimensional isotropic
compliance to the prescribed stress. -/
noncomputable def displacement (lam mu p : ℝ) (x : Vector 3) : Vector 3 :=
  fun i => compliance lam mu (pressureStress p) i i * x i

theorem displacement_contDiff (lam mu p : ℝ) :
    ContDiff ℝ ⊤ (displacement lam mu p) := by
  unfold displacement
  fun_prop

/-- Cartesian displacement components and the axial strain from the Poisson effect. -/
theorem displacement_components (lam mu p : ℝ) (x : Vector 3) :
    displacement lam mu p x =
      let d := 3 * lam + 2 * mu
      ![((-p + 2 * lam * p / d) / (2 * mu)) * x 0,
        ((-p + 2 * lam * p / d) / (2 * mu)) * x 1,
        ((2 * lam * p / d) / (2 * mu)) * x 2] := by
  funext i
  fin_cases i <;> simp [displacement, compliance, pressureStress, Matrix.trace,
    Fin.sum_univ_succ, smul_eq_mul, div_eq_mul_inv] <;> ring_nf <;> simp

theorem strainField_displacement (lam mu p : ℝ) (x : Vector 3) :
    strainField (displacement lam mu p) x = compliance lam mu (pressureStress p) := by
  ext i j
  rw [strainField_apply]
  simp only [displacement, partial_const_mul_at _ ((hasFDerivAt_apply i x).differentiableAt),
    partial_const_mul_at _ ((hasFDerivAt_apply j x).differentiableAt), partial_coord]
  by_cases h : i = j
  · subst j
    simp
    ring
  · simp [h, Ne.symm h, compliance, pressureStress]

theorem stress_displacement (lam mu p : ℝ) (hmu : 0 < mu) (hbulk : 0 < 3 * lam + 2 * mu)
    (x : Vector 3) :
    stress lam mu (strainField (displacement lam mu p) x) = pressureStress p := by
  rw [strainField_displacement]
  exact stress_compliance lam mu _ hmu.ne' (by simpa using hbulk.ne')

private theorem pressureStress_regularAxis (p : ℝ) (x : Vector 3) :
    regularAxisStress (fun _ => -p) (fun _ => 0) (fun _ => 0) (fun _ => 0) x =
      pressureStress p := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [regularAxisStress, pressureStress, axial,
      smul_eq_mul]

/-- The same stress in cylindrical components, including at radius zero. -/
theorem pressureStress_cylindrical (p r theta z : ℝ) :
    pressureStress p = axisymmetricStress (-p) (-p) 0 0 theta := by
  rw [← pressureStress_regularAxis p (position r theta z)]
  simpa using regularAxisStress_position (fun _ => -p) (fun _ => 0)
    (fun _ => 0) (fun _ => 0) r theta z

/-- Balance holds throughout any open cylinder interior and on the axis. -/
theorem pressureStress_equilibrium (p : ℝ) {Ω : Set (Vector 3)} (hΩ : IsOpen Ω) :
    IsEquilibriumOn Ω (fun _ => pressureStress p) (fun _ => 0) := by
  refine ⟨hΩ, fun i j => differentiableOn_const (pressureStress p i j), fun x _ => ?_⟩
  funext i
  simp [tensorDivergence, partial_const]

/-- The cylindrical reduction gives zero divergence on the regular chart. -/
theorem pressureStress_divergence_cylindrical (p r theta z : ℝ) (hr : 0 < r) (i : Fin 3) :
    tensorDivergence (fun _ => pressureStress p) (position r theta z) i = 0 := by
  have h := tensorDivergence_axisymmetric (fun _ => pressureStress p)
    (fun _ _ => -p) (fun _ _ => -p) (fun _ _ => 0) (fun _ _ => 0) r theta z hr i
    (fun _ => differentiableAt_const _) (Filter.Eventually.of_forall fun q t =>
      pressureStress_cylindrical p q.1 t q.2) (differentiableAt_const _)
    (differentiableAt_const _) (differentiableAt_const _) (differentiableAt_const _)
  simpa using h

/-- The lateral outward normal carries the inward pressure traction. -/
theorem side_traction (p theta : ℝ) :
    spatialTraction (pressureStress p) (radial theta) = (-p) • radial theta := by
  rw [pressureStress_cylindrical p 0 theta 0]
  simpa using axisymmetricTraction (-p) (-p) 0 0 theta 1 0

/-- Both plane ends carry zero traction, for either choice of axial normal. -/
theorem end_traction (p sign : ℝ) :
    spatialTraction (pressureStress p) (sign • axial) = 0 := by
  rw [pressureStress_cylindrical p 0 0 0]
  simpa using axisymmetricTraction (-p) (-p) 0 0 0 0 sign

/-- Open cylinder centered on the Cartesian z axis, with ends at zero and height. -/
def interior (radius height : ℝ) : Set (Vector 3) :=
  {x | x 0 ^ 2 + x 1 ^ 2 < radius ^ 2} ∩
    {x | 0 < x 2} ∩ {x | x 2 < height}

theorem isOpen_interior (radius height : ℝ) : IsOpen (interior radius height) := by
  have hRad : Continuous (fun x : Vector 3 => x 0 ^ 2 + x 1 ^ 2) := by fun_prop
  have hZ : Continuous (fun x : Vector 3 => x 2) := continuous_apply 2
  exact ((isOpen_lt hRad continuous_const).inter (isOpen_lt continuous_const hZ)).inter
    (isOpen_lt hZ continuous_const)

/-- The explicit displacement solves the solid cylinder traction problem.
The equations are checked on the open interior and on the parametrized faces.
The boundary equations hold on the entire extensions of those faces. -/
theorem solves (lam mu p radius height : ℝ)
    (hmu : 0 < mu) (hbulk : 0 < 3 * lam + 2 * mu) :
    let σ := fun x => stress lam mu (strainField (displacement lam mu p) x)
    IsEquilibriumOn (interior radius height) σ (fun _ => 0) ∧
      (∀ theta z, spatialTraction (σ (position radius theta z)) (radial theta) =
        (-p) • radial theta) ∧
      (∀ r theta, spatialTraction (σ (position r theta 0)) (-axial) = 0) ∧
      (∀ r theta, spatialTraction (σ (position r theta height)) axial = 0) := by
  dsimp only
  rw [show (fun x => stress lam mu (strainField (displacement lam mu p) x)) =
    (fun _ => pressureStress p) from funext (stress_displacement lam mu p hmu hbulk)]
  simp only [stress_displacement lam mu p hmu hbulk]
  exact ⟨pressureStress_equilibrium p (isOpen_interior radius height),
    fun theta _ => side_traction p theta,
    fun _ _ => by simpa using end_traction p (-1),
    fun _ _ => by simpa using end_traction p 1⟩

end LeanSolid.LinearElasticity.PressurizedCylinder
