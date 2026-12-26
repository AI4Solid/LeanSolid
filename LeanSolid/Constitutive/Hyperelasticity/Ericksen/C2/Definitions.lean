module

public import LeanSolid.Constitutive.Hyperelasticity.Ericksen.Spatial.Representation.Finite.Law

/-! # Universality and admissibility for twice continuously differentiable invariant laws -/

@[expose] public section

noncomputable section
namespace LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen

open LeanSolid.Math LeanSolid.ContinuumMechanics
open LeanSolid.ContinuumMechanics.Hyperelasticity
open Spatial.Representation.Finite
open scoped ContDiff Matrix.Norms.Operator Topology Matrix
open Filter

/-- Strong reference equilibrium without body force for every `C²` material law. The law is a
function of the invariants of `C = Fᵀ F`. -/
def IsUniversalC2On (Ω : Set V) (χ : V → V) : Prop :=
  ∀ W : V → ℝ, MaterialLaw 2 W →
    IsReferenceEquilibriumOn Ω (piolaField W χ) 0

namespace Spatial

/-- Admissibility of a spatial metric tested against every `C²` spatial law. It requires a `C²`
positive definite metric, flatness and the paper's equation (2.8). -/
def IsAdmissibleC2On (D : Set V) (c : V → Mat) : Prop :=
  IsMetricOn D c ∧ IsFlatOn D c ∧
    ∀ W : V → ℝ, SpatialLaw 2 W → ∀ x ∈ D, paperResidual W c x = 0

/-- Admissibility of the induced spatial metric on every `C³` inverse chart of χ, with charts
covering Ω. -/
def IsLocallyAdmissibleC2 (Ω : Set V) (χ : V → V) : Prop :=
  HasInverseCover Ω χ ∧
    ∀ U : Set V, U ⊆ Ω → ∀ ψ, IsInverseChart U χ ψ →
      IsAdmissibleC2On (χ '' U) (spatialMetric ψ)

end Spatial

end LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen
