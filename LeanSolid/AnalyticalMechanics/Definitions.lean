module

public import LeanSolid.Math.Calculus.Definitions
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-! # Finite-dimensional analytical mechanics in real coordinates -/

@[expose] public section

noncomputable section

namespace LeanSolid.AnalyticalMechanics

open LeanSolid.Math

/-- A point particle of constant positive mass. -/
structure Particle where
  mass : ℝ
  mass_pos : 0 < mass

/-- A path in generalized coordinates and its velocity and acceleration. -/
structure Motion (n : ℕ) where
  position : ℝ → Vector n
  velocity : ℝ → Vector n
  acceleration : ℝ → Vector n
  hasVelocity : ∀ t i, HasDerivAt (fun s => position s i) (velocity t i) t
  hasAcceleration : ∀ t i, HasDerivAt (fun s => velocity s i) (acceleration t i) t

/-- Virtual displacement in generalized coordinates, at fixed time. -/
abbrev GeneralizedDisplacement (n : ℕ) := Vector n

/-- Covector components of generalized force, paired with virtual displacement. -/
abbrev GeneralizedForce (n : ℕ) := Fin n → ℝ

/-- Virtual work of generalized forces on a virtual displacement. -/
def virtualWork {n : ℕ} (force : GeneralizedForce n)
    (displacement : GeneralizedDisplacement n) : ℝ :=
  ∑ i, force i * displacement i

/-- Autonomous Lagrangian as a function of position and generalized velocity. -/
abbrev Lagrangian (n : ℕ) := Vector n → Vector n → ℝ

/-- Autonomous Hamiltonian as a function of position and conjugate momentum. -/
abbrev Hamiltonian (n : ℕ) := Vector n → Vector n → ℝ

/-- Coordinate derivative in generalized coordinates, regarded as covector components. -/
def gradient {n : ℕ} (f : Vector n → ℝ) (q : Vector n) : Vector n :=
  coordinateGradient f q

/-- Momentum conjugate to the generalized coordinates. -/
def conjugateMomentum {n : ℕ} (L : Lagrangian n) (q v : Vector n) : Vector n :=
  gradient (L q) v

/-- Newton's equation in inertial Cartesian coordinates. -/
def IsNewton {n : ℕ} (particle : Particle) (motion : Motion n)
    (force : Vector n) (t : ℝ) : Prop :=
  particle.mass • motion.acceleration t = force

/-- Euler–Lagrange equations at time `t`. The force `Q` contains the applied
terms that are external to the Lagrangian. -/
def IsEulerLagrange {n : ℕ} (L : Lagrangian n) (motion : Motion n)
    (Q : GeneralizedForce n) (t : ℝ) : Prop :=
  ∀ i, HasDerivAt (fun s => conjugateMomentum L (motion.position s) (motion.velocity s) i)
    ((gradient (fun q => L q (motion.velocity t)) (motion.position t)) i + Q i) t

/-- Hamilton equations at time `t`, with an applied generalized force `Q`
in the momentum equation. -/
def IsHamilton {n : ℕ} (H : Hamiltonian n) (motion : Motion n)
    (momentum : ℝ → Vector n) (Q : GeneralizedForce n) (t : ℝ) : Prop :=
  motion.velocity t = gradient (H (motion.position t)) (momentum t) ∧
  ∀ i, HasDerivAt (fun s => momentum s i)
    (-(gradient (fun q => H q (momentum t)) (motion.position t)) i + Q i) t

/-- Cartesian kinetic quadratic form, with coefficient `c`. -/
def kineticQuadratic {n : ℕ} (c : ℝ) (v : Vector n) : ℝ :=
  ∑ i, (c / 2) * v i ^ 2

/-- Lagrangian of a particle in an autonomous Cartesian potential. -/
def particleLagrangian {n : ℕ} (particle : Particle) (V : Vector n → ℝ) : Lagrangian n :=
  fun q v => kineticQuadratic particle.mass v - V q

/-- Hamiltonian of the same particle, with kinetic energy expressed in momentum. -/
def particleHamiltonian {n : ℕ} (particle : Particle) (V : Vector n → ℝ) : Hamiltonian n :=
  fun q p => kineticQuadratic particle.mass⁻¹ p + V q

end LeanSolid.AnalyticalMechanics
