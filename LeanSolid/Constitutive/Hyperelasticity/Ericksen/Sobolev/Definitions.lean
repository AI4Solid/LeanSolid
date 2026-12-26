module

public import LeanSolid.Constitutive.Hyperelasticity.Ericksen.Weak

/-! Weak gradients, almost-everywhere affine placement, and bi-Lipschitz inverse charts. -/

@[expose] public section

noncomputable section
namespace LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen

open LeanSolid.Math LeanSolid.ContinuumMechanics
open LeanSolid.ContinuumMechanics.Hyperelasticity
open Spatial Spatial.Representation.Finite
open MeasureTheory TopologicalSpace Filter
open scoped ContDiff Distributions Matrix Matrix.Norms.Operator NNReal Topology

/-- The locally integrable field g is the distributional gradient of u on the open set D. The
defining identity integrates against smooth compactly supported tests with Lebesgue volume. -/
def HasWeakScalarGradientOn (D : Set V) (u : V → ℝ) (g : V → V) : Prop :=
  ∃ ho : IsOpen D, LocallyIntegrableOn u D volume ∧
    (∀ j, LocallyIntegrableOn (fun x => g x j) D volume) ∧
    ∀ (j : Fin 3) (φ : 𝓓(⟨D, ho⟩, ℝ)),
      (∫ x in D, u x * partialDeriv φ j x) = -(∫ x in D, g x j * φ x)

/-- The matrix field F is the weak gradient of the placement χ on D. The first index is spatial
and the second is the reference derivative. -/
def HasSobolevGradientOn (D : Set V) (χ : V → V) (F : V → Mat) : Prop :=
  IsOpen D ∧ ∀ i : Fin 3,
    HasWeakScalarGradientOn D (fun x => χ x i) (fun x j => F x i j)

/-- First Piola stress, force per reference area, evaluated on a prescribed gradient field F. -/
def sobolevPiolaField (W : V → ℝ) (F : V → Mat) (X : V) : Mat :=
  firstPiolaStress (storedEnergy W) (F X)

/-- Weak reference balance without body force for every `C²` material law evaluated on the
gradient field F. -/
def IsSobolevWeakUniversalC2On (D : Set V) (F : V → Mat) : Prop :=
  ∀ W : V → ℝ, MaterialLaw 2 W → IsWeakBalanceOn D (sobolevPiolaField W F)

/-- One orientation-preserving affine map agrees with χ almost everywhere on D for Lebesgue
volume. -/
def IsAEAffineOn (D : Set V) (χ : V → V) : Prop :=
  ∃ (A : Mat) (b : V), 0 < jacobian A ∧
    χ =ᵐ[volume.restrict D] fun X => A.mulVec X + b

namespace Spatial

/-- A bijection between the open sets U and `χ '' U`, with χ and its inverse ψ both Lipschitz
there. -/
structure IsBiLipschitzChartOn (U : Set V) (χ ψ : V → V) : Prop where
  source_open : IsOpen U
  image_open : IsOpen (χ '' U)
  invOn : Set.InvOn ψ χ U (χ '' U)
  forward_lipschitz : ∃ L : ℝ≥0, LipschitzOnWith L χ U
  inverse_lipschitz : ∃ L : ℝ≥0, LipschitzOnWith L ψ (χ '' U)

end Spatial

end LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen
end
