module

public import LeanSolid.ContinuumMechanics.EnergyBalance
import LeanSolid.Math.Calculus.Theorems
public import LeanSolid.Noether

/-! # Local Noether current in Cartesian coordinates

The product-rule identity underlying Noether's first theorem for a first-order
gradient energy, with an explicit coordinate generator and field variation.
See equations (9)–(12) of Noether (1918), https://arxiv.org/abs/physics/0503066.
-/

@[expose] public section

open LeanSolid.Math
open scoped Matrix

namespace LeanSolid.ContinuumMechanics

/-- Negative of the variation at fixed Cartesian coordinates under coordinate
generator `ξ` and field generator `η`. The gradient maps a base direction
to the corresponding variation of the field components. -/
noncomputable def negativeFixedCoordinateVariation {n : ℕ}
    (u η ξ : Vector n → Vector n) (x : Vector n) : Vector n :=
  deformationGradient u x *ᵥ ξ x - η x

/-- Cartesian current for a first-order energy density `W` per unit volume.
`P i j` is conjugate to the gradient entry `∂ⱼuᵢ`, `ξ` is the coordinate
generator, and `v` is the negative of the fixed-coordinate field variation.
For a field generator `η`, this sign convention gives `v = Du ξ - η`.
Its normal component is the current per unit Cartesian boundary area. -/
def noetherCurrent {n : ℕ} (W : Vector n → ℝ) (P : Vector n → Tensor n)
    (v ξ : Vector n → Vector n) (x : Vector n) : Vector n :=
  advectiveFlux W ξ x - stressPowerFlux P v x

/-- The divergence of the current is the local variation of the density,
including the coordinate term, minus the pairing with stress divergence. -/
theorem spatialDivergence_noetherCurrent {n : ℕ} (W : Vector n → ℝ)
    (P : Vector n → Tensor n) (v ξ : Vector n → Vector n)
    (hW : Differentiable ℝ W)
    (hP : ∀ i j, Differentiable ℝ (fun x => P x i j))
    (hv : ∀ i, Differentiable ℝ (fun x => v x i))
    (hξ : ∀ i, Differentiable ℝ (fun x => ξ x i)) (x : Vector n) :
    spatialDivergence (noetherCurrent W P v ξ) x =
      (spatialDivergence (advectiveFlux W ξ) x -
        contract (P x) (deformationGradient v x)) - v x ⬝ᵥ tensorDivergence P x :=
  Noether.divergence_current W P v ξ hW hP hv hξ x

/-- Local invariance of the density gives the Noether divergence relation.
In unforced equilibrium the stress divergence vanishes and the current is conserved. -/
theorem noetherCurrent_divergence_of_local_invariance {n : ℕ} (W : Vector n → ℝ)
    (P : Vector n → Tensor n) (v ξ : Vector n → Vector n)
    (hW : Differentiable ℝ W)
    (hP : ∀ i j, Differentiable ℝ (fun x => P x i j))
    (hv : ∀ i, Differentiable ℝ (fun x => v x i))
    (hξ : ∀ i, Differentiable ℝ (fun x => ξ x i)) (x : Vector n)
    (hinv : spatialDivergence (advectiveFlux W ξ) x =
      contract (P x) (deformationGradient v x)) :
    spatialDivergence (noetherCurrent W P v ξ) x = -(v x ⬝ᵥ tensorDivergence P x) := by
  rw [spatialDivergence_noetherCurrent W P v ξ hW hP hv hξ,
    hinv, sub_self, zero_sub]

/-- First-order Cartesian state of the same-dimensional continuum field. -/
noncomputable def firstOrderState {n : ℕ} (u : Vector n → Vector n) (x : Vector n) :
    Vector n × Vector n × (Fin n → Fin n → ℝ) :=
  Math.firstOrderState u x

/-- Field-value derivative of the density in the continuum setting. -/
noncomputable def firstOrderFieldDerivative {n : ℕ}
    (L : Vector n × Vector n × (Fin n → Fin n → ℝ) → ℝ) (u : Vector n → Vector n)
    (x : Vector n) : Vector n :=
  Math.firstOrderFieldDerivative L u x

/-- Gradient derivative of the density in the continuum setting. -/
noncomputable def firstOrderGradientDerivative {n : ℕ}
    (L : Vector n × Vector n × (Fin n → Fin n → ℝ) → ℝ) (u : Vector n → Vector n)
    (x : Vector n) : Fin n → Fin n → ℝ :=
  Math.firstOrderGradientDerivative L u x

/-- Fixed-coordinate first variation specialized to same-dimensional fields. -/
theorem hasDerivAt_firstOrderDensity {n : ℕ}
    (L : Vector n × Vector n × (Fin n → Fin n → ℝ) → ℝ) (u v : Vector n → Vector n)
    (x : Vector n) (hL : DifferentiableAt ℝ L (firstOrderState u x)) :
    HasDerivAt (fun ε : ℝ => L (x, u x + ε • v x,
      deformationGradient u x + ε • deformationGradient v x))
      (v x ⬝ᵥ firstOrderFieldDerivative L u x +
        contract (firstOrderGradientDerivative L u x) (deformationGradient v x)) 0 :=
  Math.hasDerivAt_firstOrderDensity L u v x hL

/-- Local Noether identity for a first-order Cartesian Lagrangian with explicit
coordinate, field-value, and gradient dependence. The vector `v` is the
negative fixed-coordinate variation. The hypothesis is the infinitesimal
invariance equation, including the displacement of the integration domain
through the divergence of `W ξ`. -/
theorem firstOrderNoether_of_local_invariance {n : ℕ}
    (L : Vector n × Vector n × (Fin n → Fin n → ℝ) → ℝ) (u v ξ : Vector n → Vector n)
    (hW : Differentiable ℝ (fun x => L (firstOrderState u x)))
    (hP : ∀ i j, Differentiable ℝ (fun x => firstOrderGradientDerivative L u x i j))
    (hv : ∀ i, Differentiable ℝ (fun x => v x i))
    (hξ : ∀ i, Differentiable ℝ (fun x => ξ x i)) (x : Vector n)
    (hinv : spatialDivergence (advectiveFlux (fun y => L (firstOrderState u y)) ξ) x =
      v x ⬝ᵥ firstOrderFieldDerivative L u x +
        contract (firstOrderGradientDerivative L u x) (deformationGradient v x)) :
    spatialDivergence (noetherCurrent (fun y => L (firstOrderState u y))
      (firstOrderGradientDerivative L u) v ξ) x =
      v x ⬝ᵥ (firstOrderFieldDerivative L u x -
        tensorDivergence (firstOrderGradientDerivative L u) x) :=
  Noether.firstOrderNoether_of_local_invariance L u v ξ hW hP hv hξ x hinv

end LeanSolid.ContinuumMechanics
