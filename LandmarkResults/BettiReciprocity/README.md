# Betti's Reciprocal Theorem

<!-- metrics-paper: complete -->

**Field:** Elastostatics

**Brief description:** On a bounded Lipschitz body, local stress balance and material symmetry imply equal work by two loads on each other's displacements.

## Historical statement and scope

Enrico Betti, *Teoria della elasticità*, *Il Nuovo Cimento*, series 2, vols. 7–10 (1872–1873). In the [collected edition, vol. II (1913), §VI, pp. 321–323](https://www.mm.bme.hu/~kossa/books/Betti%20-%201913%20-%20Opere%20Matematiche%20Vol%202.pdf#page=333), Betti sets the body forces to zero and uses the quadratic elastic potential. Equation (35) on p. 322 and the statement continuing on p. 323 give the surface work identity for a homogeneous elastic solid.

$$
\int_{\partial\Omega} t_1\cdot u_2\,dS =
\int_{\partial\Omega} t_2\cdot u_1\,dS.
$$

**Complete** covers the reciprocal theorem for two equilibrated states, including a derivation from local Cauchy balance under the geometric hypotheses below. The rest of the memoir (pp. 291–378), including consequences following (35), is outside this entry.

## From material symmetry to reciprocal work

1. [Kinematics and constitutive law](../../LeanSolid/Elastostatics/Betti.lean). On a bounded body in any finite dimension, the library's [H¹ graph](../../LeanSolid/Elastostatics/Sobolev/DomainGraph.lean) is the closure of smooth displacement–gradient pairs. Choose a common linear subspace of admissible states and tests. Use the whole space for free surface loading. `strainOn_apply` gives the symmetric gradient. With ordered pairs $p=(i,j)$ and $q=(k,l)$, `stress` computes $\sigma_p=\sum_q C_{pq}\varepsilon_q$. Each coefficient is an essentially bounded field. Constant coefficients give the homogeneous case.
2. `internal_apply` expands the internal work into component integrals. `internal_comm` exchanges the two index pairs using $C_{ijkl}=C_{klij}$ almost everywhere. This allows anisotropy and spatial variation. No isotropic law, coercivity, Korn estimate or solution uniqueness is needed.
3. [External virtual work](../../LeanSolid/Elastostatics/VirtualWork.lean). `work D b` pairs a square-integrable force with the output of a continuous displacement map. `load D T b t` adds the corresponding work of traction on the trace. `work_eq` expands each pairing into a finite sum of scalar integrals. The same API accepts other symmetric forms through `reciprocal`.
4. [Weak equilibrium](../../LeanSolid/Elastostatics/Definitions.lean) means $a(u_i,w)=F_i(w)$ for every admissible test. [Testing with the other solution](../../LeanSolid/Elastostatics/Corollaries.lean) gives $F_1(u_2)=a(u_1,u_2)=a(u_2,u_1)=F_2(u_1)$.

## Which theorem to use

All names below are relative to `LeanSolid.Elastostatics`.

- `Sobolev.Domain.betti_frontier` gives (35) with actual smooth displacement values integrated on `frontier Ω`. Supply surface measure and a `BoundaryTrace` that agrees with restriction on smooth fields. The proof uses that agreement to remove the trace from both integrals.
- `Sobolev.Domain.betti_surface` gives the trace version for weak states. `Sobolev.Domain.betti_anisotropic` adds body forces. Its conclusion, with the boundary measure taken on the loaded part, is

$$
\int_\Omega b_1\cdot u_2\,dx+\int_{\Gamma_t} t_1\cdot T u_2\,dS
=\int_\Omega b_2\cdot u_1\,dx+\int_{\Gamma_t} t_2\cdot T u_1\,dS.
$$

The latter two theorems allow a supplied continuous map into a measured L² space. Its interpretation as the physical trace belongs to the model. Both states must themselves be valid tests. Arbitrary nonzero prescribed displacements can require extra reaction work.

- [`Rectangle.betti_rectangle`](../../LeanSolid/Elastostatics/BettiRectangle.lean) constructs both weak states for arbitrary L² body forces and top tractions on a bottom-clamped planar rectangle with free sides, $\mu>0$ and $\lambda\ge 0$. It uses the constructed top trace and the [rectangle existence theorem](../../LeanSolid/Elastostatics/Sobolev/RectangleAveraging.lean). The general theorems do not depend on this example.

## From local equilibrium to the work identity

[StrongEquilibrium.lean](../../LeanSolid/Elastostatics/StrongEquilibrium.lean) supplies an independent entry point. All theorem names below are in `LeanSolid.Elastostatics.Sobolev.Domain`.

- `BoundaryLayers` specifies geometry only. Compactly supported smooth cutoffs converge to the body indicator in integral pairings with continuous functions. Their negative derivatives converge in the same sense to the components of the oriented boundary measure $n\,dS$. The boundary measure is finite and the normal components are measurable and bounded by one. These are substantive geometric hypotheses.
- `BoundaryLayers.gauss` applies whole-space integration by parts to each cutoff and uses uniqueness of limits. `BoundaryLayers.green` applies the resulting identity to a product.
- `CauchyState` requires a symmetric stress with globally $C^1$ components, $\operatorname{div}\sigma+b=0$ almost everywhere in the body and $\sigma n=t$ almost everywhere on the loaded part $\Gamma$. `RepresentsStress` identifies this stress with the constitutive $L^2$ field $C\varepsilon(u)$. Neither definition contains virtual work.
- `CauchyState.row` integrates each row against a scalar test that vanishes off $\Gamma$ on the boundary. Stress symmetry replaces the displacement gradient by its symmetric part. `CauchyState.test` gives smooth virtual work. `CauchyState.weak` extends it by density to `IsWeakSolution`. `betti_from_cauchy` applies the anisotropic theorem to both derived equations.
- `betti_classical` proves (35) directly for smooth displacement representatives with zero body forces and full surface loading. It needs neither an $H^1$ trace operator nor a test density hypothesis. It uses the same geometric approximation and local equilibrium laws.

## Separate analysis obligations

The original boundary-layer route requires a geometric approximation. The [separate adapter](../../Adapters/PDEAtlas/LipschitzBetti.lean) constructs the geometry and continuous trace from a bounded open body with local Lipschitz graph boundary. It proves `betti_surface_smooth` for (35), `betti_body_surface` with body forces, and `betti_supported` on the actual trace kernel. The mechanical hypotheses include two classical stress equilibria, traction conditions, constitutive identification and major symmetry. No rectangular geometry is imposed.

The adapter uses graph area with a proved overlap identity. In ambient dimension m + 1, [ChartArea](../../Adapters/PDEAtlas/ChartArea.lean) proves that the exact surface measure used by the Lipschitz Betti theorems equals normalized Euclidean m-dimensional Hausdorff measure restricted to the frontier. The supported proof derives full-boundary work using reactions and then eliminates the reaction work by zero trace.

There is also a [proof by density](../../Adapters/PDEAtlas/MixedBetti.lean) for a closed displacement part $D \subseteq \partial\Omega$ with traction prescribed on the remaining boundary. Assume that for all sufficiently small $t>0$, the volume inside the body within distance $t$ of both parts is at most $Ct^2$. Under this geometric condition [FiniteStrips](../../Adapters/PDEAtlas/FiniteStrips.lean) proves that smooth fields with zero trace on $D$ are dense in the kernel of the restricted trace. The theorem `betti_mixed_by_density` uses that result to extend smooth virtual work to all supported tests. The density statement does not cover arbitrary measurable partitions.

Existence and uniqueness are separate from reciprocity. For the pinned dependencies and verification command see the [integration log](../../docs/BoundaryIntegration.md).

## Verification

Run `lake build` and `lake env lean tests/imports/Betti.lean` for the [core import test](../../tests/imports/Betti.lean). Run `python scripts/check_boundary_adapter.py` for the C¹, Lipschitz and mixed-domain results. Lean 4.36.0 reports only `propext`, `Classical.choice` and `Quot.sound`.
