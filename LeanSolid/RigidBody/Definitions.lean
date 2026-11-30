module

public import LeanSolid.Math.Definitions
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.CrossProduct

/-! # Three-dimensional rigid body dynamics in inertial Cartesian coordinates -/

@[expose] public section

noncomputable section

namespace LeanSolid.RigidBody

open LeanSolid.Math

/-- Linear momentum of a body of mass `m` with center-of-mass velocity `v`. -/
def linearMomentum (m : ℝ) (v : Vector 3) : Vector 3 := m • v

/-- Moment of a force applied at `point`, taken about `origin`. -/
def torque (origin point force : Vector 3) : Vector 3 :=
  crossProduct (point - origin) force

/-- Angular momentum about the center of mass. Both the inertia tensor and angular
velocity are expressed in the same inertial Cartesian basis. -/
def angularMomentum (inertia : Tensor 3) (ω : Vector 3) : Vector 3 :=
  inertia.mulVec ω

/-- Newton–Euler balance at time `t` for prescribed momentum histories.
`force` is the net external force and `moment` is the net external torque about
the center of mass. The angular momentum history is also about the center of mass. -/
def IsNewtonEulerBalance (p L : ℝ → Vector 3) (t : ℝ) (force moment : Vector 3) : Prop :=
  (∀ i, HasDerivAt (fun s => p s i) (force i) t) ∧
  (∀ i, HasDerivAt (fun s => L s i) (moment i) t)

end LeanSolid.RigidBody
