module

public import LeanSolid.Constitutive.Hyperelasticity.Ericksen.C2

/-! # Second-order deformations, inverse charts and first-order metrics -/

@[expose] public section

noncomputable section
namespace LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen

open LeanSolid.Math LeanSolid.ContinuumMechanics
open LeanSolid.ContinuumMechanics.Hyperelasticity
open Spatial.Representation.Finite
open Spatial
open scoped ContDiff Matrix.Norms.Operator Topology Matrix
open Filter

/-- A `C²` placement of Ω whose gradient has positive determinant at each reference point. -/
def IsDeformationC2On (Ω : Set V) (χ : V → V) : Prop :=
  ContDiffOn ℝ 2 χ Ω ∧ ∀ X ∈ Ω, 0 < jacobian (deformationGradient χ X)

namespace Spatial

/-- ψ is a `C²` inverse of χ from the open image `χ '' U` to the open reference set U. -/
def IsInverseChartC2 (U : Set V) (χ ψ : V → V) : Prop :=
  IsOpen U ∧ IsOpen (χ '' U) ∧ Set.InvOn ψ χ U (χ '' U) ∧
    ContDiffOn ℝ 2 ψ (χ '' U)

/-- A positive definite metric on an open spatial set with continuously differentiable components.
-/
def IsMetricC1On (D : Set V) (c : V → Mat) : Prop :=
  IsOpen D ∧ (∀ x ∈ D, (c x).PosDef) ∧
    ∀ i j, ContDiffOn ℝ 1 (fun x => c x i j) D

end Spatial

end LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen
