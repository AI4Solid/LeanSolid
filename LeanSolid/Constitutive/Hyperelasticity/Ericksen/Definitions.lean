module

public import LeanSolid.Constitutive.Hyperelasticity.Definitions
public import Mathlib.Topology.Connected.Basic

/-! The reference formulation of the compressible Ericksen problem in three dimensions. -/

@[expose] public section

noncomputable section

namespace LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen

open LeanSolid.ContinuumMechanics
open LeanSolid.ContinuumMechanics.Hyperelasticity
open scoped ContDiff

/-- Cartesian coordinates, also used for the ordered triple of invariants. -/
abbrev V := LeanSolid.Math.Vector 3

/-- Real 3 × 3 matrices in the chosen Cartesian bases. -/
abbrev Mat := LeanSolid.Math.Tensor 3

/-- Mathlib's `IsConnected` includes nonemptiness. -/
def IsBody (Ω : Set V) : Prop :=
  IsOpen Ω ∧ IsConnected Ω

/-- Regularity and local preservation of orientation, required only inside Ω. -/
def IsDeformationOn (Ω : Set V) (χ : V → V) : Prop :=
  ContDiffOn ℝ 3 χ Ω ∧ ∀ X ∈ Ω, 0 < jacobian (deformationGradient χ X)

/-- In Ericksen (1955), §2, the metric in the deformed configuration is
`c = (F Fᵀ)⁻¹`. Its principal invariants differ from those of `C = Fᵀ F`. -/
def ericksenInvariants (F : Mat) : V :=
  principalInvariants (leftCauchyGreen F)⁻¹

/-- Change from material to inverse spatial invariants, used only for positive J.
The third coordinate of the input is J². -/
def reciprocalTriple (q : V) : V :=
  ![q 1 / q 2, q 0 / q 2, 1 / q 2]

/-- A smooth invariant law on an open neighborhood of all realizable triples for det F > 0.
Values of the total Lean function outside that neighborhood are unrestricted. -/
def IsSmoothEnergy (W : V → ℝ) : Prop :=
  ∃ U : Set V, IsOpen U ∧
    (∀ F : Mat, 0 < jacobian F → principalInvariants (rightCauchyGreen F) ∈ U) ∧
    ContDiffOn ℝ ∞ W U

/-- Energy per reference volume. The same law W is used at every material point. -/
def storedEnergy (W : V → ℝ) (F : Mat) : ℝ :=
  invariantEnergy W (rightCauchyGreen F)

/-- Differentiate the stored energy with respect to F, then evaluate at F = Dχ(X). -/
def piolaField (W : V → ℝ) (χ : V → V) (X : V) : Mat :=
  firstPiolaStress (storedEnergy W) (deformationGradient χ X)

/-- Strong balance for every smooth law, with zero body force in reference coordinates.
The body and deformation hypotheses are supplied separately in the theorem. -/
def IsUniversalOn (Ω : Set V) (χ : V → V) : Prop :=
  ∀ W : V → ℝ, IsSmoothEnergy W → IsReferenceEquilibriumOn Ω (piolaField W χ) 0

/-- A single orientation-preserving affine map agrees with χ throughout Ω. -/
def IsAffineOn (Ω : Set V) (χ : V → V) : Prop :=
  ∃ (A : Mat) (b : V), 0 < A.det ∧ ∀ X ∈ Ω, χ X = A.mulVec X + b

end LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen
