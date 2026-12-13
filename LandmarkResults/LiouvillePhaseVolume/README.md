# Liouville's theorem for Hamiltonian mechanics

<!-- metrics-paper: complete -->

**Field:** Hamiltonian mechanics

**Brief description:** A supplied jointly C² local Hamiltonian flow preserves phase volume on measurable regions where its time map is injective.

**Primary reference.** Joseph Liouville, *Note sur la Théorie de la Variation des constantes arbitraires*, Journal de Mathématiques Pures et Appliquées, série 1, tome 3 (1838), pp. 342–349. [Numdam facsimile](https://www.numdam.org/item/JMPA_1838_1_3__342_0/)

## Statement in canonical coordinates

Hamilton's equations define the vector field $X_H=(\partial_p H,-\partial_q H)$ on phase space $(q,p)$. For a twice continuously differentiable Hamiltonian, the diagonal derivatives cancel in pairs, so $\operatorname{div}X_H=0$. The Liouville determinant equation implies that the spatial Jacobian of a flow starting at the identity has determinant one. Change of variables then gives $\operatorname{vol}(\Phi_t(S))=\operatorname{vol}(S)$ for measurable regions on which the flow map is injective.

| Mathematical quantity | LeanSolid representation |
| --- | --- |
| Canonical phase space | `PhaseSpace n` |
| Hamiltonian vector field | `hamiltonianVectorField H` |
| Canonical divergence | `phaseDivergence X` |
| Spatial derivative of the flow | `fderiv ℝ (flow t) z` |

## Verified implementation

- [`hamiltonianVectorField_eq_gradients`](../../LeanSolid/AnalyticalMechanics/Liouville.lean) identifies the vector field with the gradients used in the Hamilton equations.
- [`phaseDivergence_hamiltonianVectorField`](../../LeanSolid/AnalyticalMechanics/Liouville.lean) proves zero divergence from symmetry of the second Fréchet derivative.
- [`localHamiltonianFlow_volume_image`](../../LeanSolid/AnalyticalMechanics/Liouville.lean) proves preservation of phase-space volume for a supplied smooth local Hamiltonian flow. It differentiates the flow equation with respect to the initial state to get $\dot J = DX_H\,J$, proves the determinant evolution using the linear coefficient of $\det(1+x DX_H)$, and applies change of variables once $\det J=1$.

## Scope

The completed landmark is the phase-volume theorem in finite-dimensional canonical coordinates. The theorem allows a time-dependent Hamiltonian and works on an open connected time interval containing zero and an open domain of initial conditions. It takes the jointly $C^2$ flow and injectivity on the transported measurable region as hypotheses. The measure can be any additive Haar measure on phase space. Constructing the local flow and proving its smooth dependence on initial conditions are separate ODE results.

```lean
import LeanSolid.AnalyticalMechanics

#print axioms LeanSolid.AnalyticalMechanics.localHamiltonianFlow_volume_image
```
