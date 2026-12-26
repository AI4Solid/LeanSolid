# Ericksen's Theorem on Universal Deformations of Compressible Materials

<!-- metrics-paper: complete -->

**Field:** Hyperelasticity

**Brief description:** Proves that a deformation of a compressible isotropic elastic body can be sustained without body forces for every stored energy only if it is homogeneous.

Lean formalization contributed by [@WhittakerWave](https://github.com/WhittakerWave) ([PR #1](https://github.com/AI4Solid/LeanSolid/pull/1)).

**Primary reference.** J. L. Ericksen, *Deformations Possible in Every Compressible, Isotropic, Perfectly Elastic Material*, *Journal of Mathematics and Physics* 34 (1955), 126–128. [Original paper](https://doi.org/10.1002/sapm1955341126)

**Formalization status.** Complete for the paper's argument under the assumptions below. This covers equations (2.1)–(2.8) and (3.1)–(3.6), the square-root step after (3.6) and the final conclusion. The paper's remarks on experiments and on incompressible or transversely isotropic bodies are background and are not formalized. A copy of the paper was consulted. The PDF is kept outside the repository.

## Main results

**Reference configuration.** Let $\Omega\subset\mathbb R^3$ be a nonempty connected open body and let $\chi$ be a $C^3$ deformation with $\det D\chi>0$. The same $\chi$ satisfies $\operatorname{Div}P_W=0$ for every admissible invariant energy $W$ if and only if $\chi(X)=AX+b$ on $\Omega$ for one constant $A$ with $\det A>0$ and one vector $b$.

```lean
theorem universal_iff_affine {Ω : Set V} {χ : V → V}
    (hΩ : IsBody Ω) (hχ : IsDeformationOn Ω χ) :
    IsUniversalOn Ω χ ↔ IsAffineOn Ω χ
```

[`universal_iff_affine`](../../LeanSolid/Constitutive/Hyperelasticity/Ericksen/Reference.lean)

**Current configuration.** Suppose in addition that $\chi$ has a $C^3$ inverse on its image. If for each $C^2$ energy in the invariants of $c=(FF^{\mathsf T})^{-1}$ some surface traction satisfies virtual work on the deformed body, then $\chi$ is affine. The traction may change with the energy. The proof follows the paper. Virtual work gives $\operatorname{div}\sigma=0$, the induced metric is admissible, the inverse square root of $c$ turns the contracted curvature into a sum of squares, and a constant metric forces an affine deformation. [`affine_of_spatial_surface_tractions_via_inverseMetricSqrt`](../../LeanSolid/Constitutive/Hyperelasticity/Ericksen/Spatial/SurfaceTractionSquareRoot.lean)

All declarations are in the namespace `LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen`.

## Notation

| Quantity | Meaning | Lean |
| --- | --- | --- |
| $F=D\chi$ | Deformation gradient, reference to current components | `deformationGradient χ` |
| $C=F^{\mathsf T}F$ | Material metric. Reference energies use its principal invariants | `rightCauchyGreen F` |
| $c=(FF^{\mathsf T})^{-1}$ | The paper's metric in the current configuration | `spatialMetric ψ` for an inverse chart ψ |
| $W$ | Energy per unit reference volume, the same function at each material point | `V → ℝ` with `MaterialLaw` or `SpatialLaw` |
| $P$ | First Piola stress, force per reference area | `piolaField W χ` |
| $\sigma$ | Cauchy stress, force per current area | `spatialStress W c` |

The two sets of invariants are related by $I(c)=(q_2/q_3,\,q_1/q_3,\,1/q_3)$ with $q=I(C)$ and $q_3=J^2$. [`ericksenInvariants_eq`](../../LeanSolid/Constitutive/Hyperelasticity/Ericksen/Sanity.lean)

## Paper to Lean

Paths are relative to [`LeanSolid/Constitutive/Hyperelasticity/Ericksen`](../../LeanSolid/Constitutive/Hyperelasticity/Ericksen).

| Paper | Lean declarations |
| --- | --- |
| §1, a deformation sustained by surface tractions in every material is homogeneous | `affine_of_spatial_surface_tractions_via_inverseMetricSqrt` in [Spatial/SurfaceTractionSquareRoot](../../LeanSolid/Constitutive/Hyperelasticity/Ericksen/Spatial/SurfaceTractionSquareRoot.lean) |
| §2, squared reference distance of neighboring points | `neighbor_distance_expansion` in [Spatial/NeighborDistance](../../LeanSolid/Constitutive/Hyperelasticity/Ericksen/Spatial/NeighborDistance.lean) |
| (2.2) conservation of mass and the density ratio | `mass_iff_pointwise`, `density_ratio_of_mass` in [Spatial/Mass](../../LeanSolid/Constitutive/Hyperelasticity/Ericksen/Spatial/Mass.lean) |
| (2.1), (2.7) stress and its expansion in the invariants | `paperStress_component`, `paperStress_component_expansion` in [Spatial/Components](../../LeanSolid/Constitutive/Hyperelasticity/Ericksen/Spatial/Components.lean) |
| (2.3) equilibrium in both configurations | `equilibrium_iff` in [Spatial/Balance](../../LeanSolid/Constitutive/Hyperelasticity/Ericksen/Spatial/Balance.lean) |
| (2.4), (2.5) flatness and first-kind symbols | `metric_flat` in [Spatial/Metric](../../LeanSolid/Constitutive/Hyperelasticity/Ericksen/Spatial/Metric.lean), `flat_iff_locally_realizable` in [Spatial/Reconstruction/Development](../../LeanSolid/Constitutive/Hyperelasticity/Ericksen/Spatial/Reconstruction/Development.lean) |
| (2.6) an isotropic energy is a function of three invariants | `isotropic_iff_representation` in [Spatial/Representation/Orbit](../../LeanSolid/Constitutive/Hyperelasticity/Ericksen/Spatial/Representation/Orbit.lean) |
| (2.8) and admissible metrics | `divergence_component_expansion` in [Spatial/Components](../../LeanSolid/Constitutive/Hyperelasticity/Ericksen/Spatial/Components.lean), `universal_iff_locally_admissible` in [Spatial/Universal](../../LeanSolid/Constitutive/Hyperelasticity/Ericksen/Spatial/Universal.lean) |
| (3.1), (3.2) coefficients of the energy derivatives | `paper_coefficients_iff` in [Spatial/Classification/Coefficients](../../LeanSolid/Constitutive/Hyperelasticity/Ericksen/Spatial/Classification/Coefficients.lean) |
| (3.3), (3.4) constant third invariant, zero divergence and trace gradient | `invariant_gradients`, `det_gradient_zero`, `metric_div_zero`, `div_trace_zero` in [Spatial/Classification/FirstOrder](../../LeanSolid/Constitutive/Hyperelasticity/Ericksen/Spatial/Classification/FirstOrder.lean) |
| (3.5), (3.6) traces and contracted curvature | `firstKind_traces_zero`, `contracted_curvature` in [Spatial/Classification/Contraction](../../LeanSolid/Constitutive/Hyperelasticity/Ericksen/Spatial/Classification/Contraction.lean) |
| After (3.6), the square root and the vanishing symbols | `contracted_curvature_eq_neg_sum_sqrt_squares`, `firstKind_zero_via_inverseMetricSqrt` in [Spatial/Classification/SquareRoot](../../LeanSolid/Constitutive/Hyperelasticity/Ericksen/Spatial/Classification/SquareRoot.lean) |
| Conclusion, admissible metrics are constant and correspond to affine maps | `admissible_iff_constant` in [Spatial/Classification/Constant](../../LeanSolid/Constitutive/Hyperelasticity/Ericksen/Spatial/Classification/Constant.lean), `chart_constant_iff_affine` in [Spatial/Homogeneity](../../LeanSolid/Constitutive/Hyperelasticity/Ericksen/Spatial/Homogeneity.lean) |

## Results beyond the paper

- **Two test energies suffice.** In the reference configuration, balance for $W=I_1$ and $W=I_1^2/2$ already implies an affine deformation. [`affine_of_two_tests`](../../LeanSolid/Constitutive/Hyperelasticity/Ericksen/FiniteTests.lean)
- **Lower regularity.** The classification also holds for $C^2$ deformations, for $C^1$ deformations in distributional balance, and for placements with a locally integrable weak gradient of positive determinant, where the affine formula holds almost everywhere. [`universal_c2_iff_affine_of_contDiff2`](../../LeanSolid/Constitutive/Hyperelasticity/Ericksen/C2Deformation/Reference.lean) · [`weak_universal_c2_iff_affine`](../../LeanSolid/Constitutive/Hyperelasticity/Ericksen/Weak/Reference.lean) · [`sobolev_weak_universal_c2_iff_ae_affine`](../../LeanSolid/Constitutive/Hyperelasticity/Ericksen/Sobolev/Reference.lean)
- **Surface tractions in the reference configuration.** On a bounded body with a supplied Gauss formula, affine deformations are exactly those sustained by some traction for each energy. [`surface_traction_universal_c2_iff_affine`](../../LeanSolid/Constitutive/Hyperelasticity/Ericksen/SurfaceTraction.lean)
- **Regularity of the invariant function.** A $C^6$ isotropic energy has a $C^2$ representation in the invariants, and a $C^5$ energy need not have one. [`six_to_two`](../../LeanSolid/Constitutive/Hyperelasticity/Ericksen/Spatial/Representation/Finite/Representation.lean) · [`five_not_two`](../../LeanSolid/Constitutive/Hyperelasticity/Ericksen/Spatial/Representation/Finite/Optimal.lean)
- **Need for the hypotheses.** Examples on a disconnected body and for a reflection show where connectedness and orientation enter. [`Counterexamples`](../../LeanSolid/Constitutive/Hyperelasticity/Ericksen/Counterexamples.lean)

## Scope

- The body is open, connected and nonempty. The paper leaves these conditions implicit. The deformation preserves orientation, and the reference theorem requires no global injectivity.
- Energies are smooth functions of the principal invariants on an open set containing all realizable values, $C^\infty$ in the first theorem and $C^2$ in the second. Smoothness of the energy as a function of the matrix alone does not supply this.
- The current-configuration theorem starts from virtual work with a given surface measure and a given $C^3$ inverse on the whole image. Constructing normals and area measures for general boundaries, and transporting the boundary integral between configurations, are outside this entry.
- Existence for prescribed tractions in a single material, stability, loading paths and dynamics are outside this entry.

The incompressible problem is different and has nonhomogeneous solutions. See the related [community problem](../../CommunityProblems/ericksen-universal-deformations.md).

```lean
import LeanSolid.Constitutive.Hyperelasticity.Ericksen

open LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen

#print axioms universal_iff_affine
#print axioms Spatial.Homogeneity.affine_of_spatial_surface_tractions_via_inverseMetricSqrt
```
