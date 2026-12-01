# Noether's First Theorem

<!-- metrics-paper: partial -->

**Field:** Analytical mechanics

**Brief description:** Connects invariance of a Lagrangian action to a conserved quantity.

**Primary reference.** Emmy Noether, *Invariante Variationsprobleme*, Nachrichten von der Königlichen Gesellschaft der Wissenschaften zu Göttingen, Mathematisch-physikalische Klasse (1918), pp. 235–257. [German facsimile and transcription](https://de.wikisource.org/wiki/Index:InvarianteVariationsprobleme.djvu) · [English translation by M. A. Tavel](https://arxiv.org/abs/physics/0503066)

## From the classical statement to Lean

For a finite-dimensional Lagrangian $L(q,v)$, let $ξ(t)$ be the generator of a fixed-time variation and let $dξ/dt$ be its velocity variation. If the first variation of $L$ vanishes and the motion satisfies the unforced Euler–Lagrange equations, the charge $J = ∂_v L · ξ$ is constant.

| Mechanical quantity or assumption | LeanSolid representation |
| --- | --- |
| Configuration and velocity | `motion.position`, `motion.velocity` |
| Conjugate momentum | `conjugateMomentum L q v` |
| Generator and its time derivative | `generator`, `rate`, related by `HasDerivAt` |
| Unforced equations | `IsEulerLagrange L motion 0 t` |
| Conserved charge | `noetherCharge L motion generator` |

## Verified implementation

- [`hasDerivAt_noetherCharge`](../../LeanSolid/AnalyticalMechanics/Noether.lean) identifies the charge derivative with the first variation.
- [`noetherCharge_const_of_infinitesimal_invariance`](../../LeanSolid/AnalyticalMechanics/Noether.lean) proves constancy when the first variation vanishes.
- [`noetherCharge_const_of_invariant_lift`](../../LeanSolid/AnalyticalMechanics/Noether.lean) derives the first variation by the chain rule from exact fixed-time invariance. The lifted velocity is the time derivative of the varied position.
- [`noetherCharge_const_of_time_boundary_variation`](../../LeanSolid/AnalyticalMechanics/Noether.lean) allows a time transformation and invariance up to a total time derivative. It proves conservation of $p\cdot ξ-Eτ-B$, where $τ$ generates the time shift and $B$ is the infinitesimal boundary term.
- [`lagrangianEnergy_const`](../../LeanSolid/AnalyticalMechanics/Noether.lean) proves energy conservation for an autonomous Lagrangian, the case of time translation.
- [`cyclic_conjugateMomentum_const`](../../LeanSolid/AnalyticalMechanics/Noether.lean) derives conservation of one component of conjugate momentum from translation invariance in a cyclic coordinate.

## Coverage of the paper

The conservation proof works for finite-dimensional autonomous mechanics. The time-transformation theorem uses a local identity of transformed densities near the identity parameter. It divides the varied trajectory's time derivative by the time Jacobian to obtain the transformed velocity. The formulation supplies compatibility of the mixed derivatives as hypotheses. The explicitly time-dependent Lagrangian and the passage from action-level invariance to a density identity are outside the current implementation.

## Pending

- [ ] Formalize the converse of Noether's first theorem. Specify the class of symmetries and conserved quantities before stating the correspondence.
- [ ] Formalize Noether's second theorem. Specify the arbitrary-function symmetries, their derivative orders, and the resulting identities among Euler–Lagrange expressions.

```lean
import LeanSolid.AnalyticalMechanics

#print axioms LeanSolid.AnalyticalMechanics.noetherCharge_const_of_invariant_lift
#print axioms LeanSolid.AnalyticalMechanics.noetherCharge_const_of_time_boundary_variation
#print axioms LeanSolid.AnalyticalMechanics.lagrangianEnergy_const
```
