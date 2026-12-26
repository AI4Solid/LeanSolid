module

public import LeanSolid.Constitutive.Hyperelasticity.Ericksen.C2Deformation
public import Mathlib.Analysis.Distribution.TestFunction

/-! Distributional equilibrium for continuous kinematics and locally integrable stress. -/

@[expose] public section

noncomputable section
namespace LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen

open LeanSolid.Math LeanSolid.ContinuumMechanics
open LeanSolid.ContinuumMechanics.Hyperelasticity
open Spatial Spatial.Representation.Finite
open MeasureTheory TopologicalSpace
open scoped ContDiff Distributions Matrix Matrix.Norms.Operator Topology

/-- The distributional row divergence vanishes on every smooth compactly supported test. -/
def IsWeakBalanceOn (D : Set V) (A : V → Mat) : Prop :=
  ∃ ho : IsOpen D, (∀ i j, LocallyIntegrableOn (fun x => A x i j) D volume) ∧
    ∀ v : 𝓓(⟨D, ho⟩, V), ∫ x in D, contract (A x) (deformationGradient v x) = 0

/-- An orientation-preserving placement with one continuous derivative on the domain. -/
def IsDeformationC1On (Ω : Set V) (χ : V → V) : Prop :=
  ContDiffOn ℝ 1 χ Ω ∧ ∀ X ∈ Ω, 0 < jacobian (deformationGradient χ X)

/-- Weak reference equilibrium for every second-order material law. -/
def IsWeakUniversalC2On (Ω : Set V) (χ : V → V) : Prop :=
  ∀ W : V → ℝ, MaterialLaw 2 W → IsWeakBalanceOn Ω (piolaField W χ)

namespace Spatial

/-- An open inverse chart with a continuously differentiable inverse. -/
def IsInverseChartC1 (U : Set V) (χ ψ : V → V) : Prop :=
  IsOpen U ∧ IsOpen (χ '' U) ∧ Set.InvOn ψ χ U (χ '' U) ∧
    ContDiffOn ℝ 1 ψ (χ '' U)

/-- Weak spatial equilibrium for every second-order spatial law. -/
def IsWeakSpatialUniversalC2On (D : Set V) (c : V → Mat) : Prop :=
  ∀ W : V → ℝ, SpatialLaw 2 W → IsWeakBalanceOn D (spatialStress W c)

end Spatial

end LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen
end
