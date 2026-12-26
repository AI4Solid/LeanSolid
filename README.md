<table>
  <tr>
    <td valign="top"><img src="assets/leansolid-gomboc.png" alt="LeanSolid" width="144"></td>
    <td valign="top"><strong>LeanSolid 1.0</strong> is an open-source library for solid mechanics built with Lean 4 and Mathlib. It connects constitutive laws and balance equations to machine-checked proofs. Each theorem states its mathematical assumptions so researchers can see when a result applies and reuse it in new derivations.</td>
  </tr>
</table>

[![LeanSolid project DOI 10.5281/zenodo.25169110](website/assets/leansolid-doi.svg)](https://doi.org/10.5281/zenodo.25169110)

[Website](https://ai4solid.github.io/LeanSolid/) · [Cite LeanSolid](#cite-leansolid) · [Library map](https://ai4solid.github.io/LeanSolid/LibraryMap/) · [Landmark results](LandmarkResults/) · [AI-ready problems](https://ai4solid.github.io/LeanSolid/OpenProblems/AI/) · [Build](#build)

## A first example

Use the [Theorem Explorer](website/TheoremExplorer/) to search names, types and proof references. See the [local preview and reuse guide](docs/TheoremExplorer.md) or download the [machine-readable catalog](website/TheoremExplorer/theorems.json).

Betti's reciprocal theorem connects two load cases on the same elastic body. If the elastic form is symmetric and both displacements satisfy weak equilibrium on a common test space, each load does the same work on the other displacement. Inspect the [proof](LeanSolid/Elastostatics/Corollaries.lean#L29) or check its assumptions in Lean.

```lean
import LeanSolid.Elastostatics.Corollaries

#check LeanSolid.Elastostatics.betti
#print axioms LeanSolid.Elastostatics.betti
```

For a proof starting with local stress balance and prescribed traction, see the [Betti landmark](LandmarkResults/BettiReciprocity/README.md). The [optional boundary adapter](docs/BoundaryIntegration.md) constructs the geometry and trace on bounded open C¹ and Lipschitz graph domains. It also proves density of smooth tests for a closed displacement part under an explicit quadratic bound on the volume near the interface. Run `python scripts/check_boundary_adapter.py` to build and check these modules separately. The metrics below cover the complete LeanSolid library and exclude the optional adapter.

## Project metrics

| Metric | Current | How it is counted |
| :--- | :--- | :--- |
| **Lean Declarations** | **<!-- metric:declarations -->6,506<!-- /metric:declarations -->** | Named declarations with source ranges from library modules loaded by `import LeanSolid`, including definitions, theorems, structures and classes. |
| **Verified Theorems** | **<!-- metric:verified -->4,667 / 4,667<!-- /metric:verified -->** | Verified / total named theorem declarations, including private lemmas, proof fields and proof instances. Lean checks transitive axiom dependencies against `propext`, `Classical.choice` and `Quot.sound`. |
| **[Classical Formalizations](LandmarkResults/)** | **<!-- metric:landmarks -->8<!-- /metric:landmarks -->** | Classical works with results formalized in Lean. <!-- metric:papers -->7 complete · 1 core complete · 0 partial<!-- /metric:papers -->. [Audit scope](AUDIT.md). |
| **[LeanSolid-Assisted Works](https://ai4solid.github.io/LeanSolid/AssistedWorks/)** | **<!-- metric:works -->1<!-- /metric:works -->** | Notes and papers presenting a distinct proof, example or result developed with LeanSolid. Each [registered work](docs/AssistedWorks.csv) counts once. |
| **Lines of Lean** | **<!-- metric:lines -->84,869<!-- /metric:lines -->** | Lines containing code in `LeanSolid.lean` and `LeanSolid/**/*.lean`. |
| **Build Status** | [![Lean CI status](https://github.com/AI4Solid/LeanSolid/actions/workflows/ci.yml/badge.svg?branch=main)](https://github.com/AI4Solid/LeanSolid/actions/workflows/ci.yml) | GitHub Actions runs `lake build` on the default branch. |

After updating the Explorer catalog, run `lake build`, `python scripts/update_metrics.py` and `python scripts/generate_library_guide.py` from the repository root to refresh the totals and library breakdown.

See the [mathematical audit](AUDIT.md) for scope, assumptions, and the distinction between axiom checks and generality. Completion refers to the registered statement under its listed hypotheses. For example, the Liouville result takes a smooth local flow and injectivity on the measured region as inputs.

## Library overview

- `LeanSolid.Constitutive.Uniaxial` defines scalar Hooke's law and quadratic elastic strain energy density. It proves the half-stress-times-strain identity and energy nonnegativity under a nonnegative Young's modulus.
- `LeanSolid.Examples.Uniaxial` proves that stress determines strain uniquely when Young's modulus is strictly positive.
- `LeanSolid.Math` provides Cartesian tensor definitions and algebraic properties.
- `LeanSolid.ContinuumMechanics` provides finite-deformation kinematics and reference-configuration statics. It verifies the deformation-gradient chain rule, stress and traction transformations, and the exact link from Green–Lagrange strain to infinitesimal strain. Its teaching alignment draws on Brown University's **ENGN 2210 · Continuum Mechanics** lecture notes.
- Its rate kinematics provides the material deformation-gradient rate, spatial velocity gradient, rate of deformation, spin, and their transformation under a rotating observer.
- Its hyperelasticity modules provide the principal invariants, energy-derived stress, and checked Saint Venant–Kirchhoff and compressible logarithmic neo-Hookean stress formulas.
- `LeanSolid.LinearElasticity` separates small-strain isotropic elasticity definitions, theorems and corollaries. Its teaching alignment draws on Brown University's **ENGN 2240 · Linear Elasticity** lecture notes.
- Its fourth-order stiffness modules cover the minor and major symmetries, engineering Voigt reduction, orthotropic and cubic forms, and sharp cubic and Lamé energy-positivity conditions.
- `LeanSolid.Elastostatics` proves weak existence and uniqueness under explicit coercivity and verifies that condition for a bounded clamped Sobolev model with μ > 0 and λ + μ ≥ 0.

- For bounded bodies in any positive dimension, `Sobolev.existsUnique_stiffness_clamped` treats a bounded linear map on ambient L² strain fields with a uniform lower bound on symmetric fields. The proof uses the clamped test-graph closure. The coercivity estimate also holds for sets bounded in just one coordinate.
- `Rectangle.existsUnique_bottomTraceZeroRectangle_positive_energy` covers the planar Lamé range μ > 0 and λ + μ > 0 on the bottom-trace kernel, including negative λ.
- `Rectangle.existsUnique_rectangle_stiffness` uses the constructed top trace and bottom-fixed Korn estimate in two dimensions. Both operator results allow anisotropy. Checking a local coefficient tensor against the field bound is a separate step. For general mixed domains, `Sobolev.existsUnique_mixed_of_korn` still requires a continuous trace and Korn estimate.

See the [handoff](HANDOFF.md) for scope and progress and the [changelog](CHANGELOG.md) for recent updates. [ResearchCompanions](https://github.com/AI4Solid/LeanSolid-ResearchCompanions) collects standalone Lean applications accompanying research in theoretical solid mechanics. Each companion has its own verification instructions and is outside the default `import LeanSolid` entry point.

Both courses are part of Brown's solid mechanics teaching and were taught by Huajian Gao. The alignments map selected lecture topics to Lean definitions, theorems, and their assumptions. Contributors can add other teaching materials, check their derivations against existing proofs where the assumptions match, and record missing results for future formalization.

## Importing the library

For classical results and the Lean declarations that prove them, see [LandmarkResults](LandmarkResults/).

For research questions and their source literature, see [Formalization of Open Problems in Solid Mechanics](OpenProblem/).

- `import LeanSolid.Constitutive` for uniaxial laws, the linear elasticity operator, hyperelasticity, thermoelasticity, viscoelasticity, and composites.
- `import LeanSolid.Constitutive.Hyperelasticity` for stored energies, stresses, tangents, and material benchmarks. The `LeanSolid.ContinuumMechanics.Hyperelasticity` entry also includes Biot surface bifurcation.
- `import LeanSolid.Constitutive.Hyperelasticity.Ericksen` for the classification of deformations that every compressible isotropic hyperelastic body can sustain without body forces.
- `import LeanSolid.Constitutive.Hyperelasticity.EnergyModels` for Saint Venant–Kirchhoff and compressible logarithmic neo-Hookean energies and stresses. The original `Hyperelasticity.Models` path preserves its legacy exports.
- `import LeanSolid.Constitutive.LinearElasticity` for stress, compliance, stiffness, and Voigt material symmetry results.
  For isotropic Lamé stress, stiffness, compliance and energy results, use `LeanSolid.Constitutive.LinearElasticity.Lame`.
- `import LeanSolid.ContinuumMechanics` for the deformation gradient, Cauchy–Green tensors, Green–Lagrange strain, Piola stresses, and strong static balance. `LeanSolid.ContinuumMechanics.Cylindrical.Frame` provides the moving cylindrical frame independently of stress. `LeanSolid.ContinuumMechanics.Cylindrical.Divergence` provides chart divergence and `LeanSolid.ContinuumMechanics.Cylindrical.Axisymmetric` adds stress, traction, and off-axis equilibrium. The original `LeanSolid.ContinuumMechanics.Cylindrical` import continues to provide both layers and its previous statics exports. `LeanSolid.ContinuumMechanics.CylindricalAxis` provides axis compatibility and extends balance under Cartesian regularity.
- `import LeanSolid.ContinuumMechanics.Spherical.Frame` for spherical directions, the orthonormal basis, and chart tangents. Use `LeanSolid.ContinuumMechanics.Spherical.Divergence` for tensor divergence in moving spherical components and `LeanSolid.ContinuumMechanics.Spherical` for the spherical stress specialization and the original public exports. `LeanSolid.ContinuumMechanics.SphericalCenter` provides a Cartesian reconstruction regular at the center.
- `import LeanSolid.ContinuumMechanics.SpatialStatics` for Cartesian Cauchy traction, reciprocal traction projections for symmetric stress, and the strong spatial balance definition.
- `import LeanSolid.Math.BasedComponents` for vectors and linear maps represented in specified bases. `LeanSolid.ContinuumMechanics.BasedKinematics` connects these components to Cartesian kinematics. Use `LeanSolid.ContinuumMechanics.BasedSpatialStatics` for current traction and `LeanSolid.ContinuumMechanics.BasedStatics` for nominal traction and Piola stress conversion. `LeanSolid.ContinuumMechanics.PrincipalBases` declares the reference and current principal bases separately.
- `import LeanSolid.LinearElasticity.SmallStrain` for the displacement gradient and infinitesimal strain and its symmetry lemmas.
- `import LeanSolid.LinearElasticity` for small-strain kinematics, constitutive laws, compatibility, and Voigt notation. The [pressurized solid cylinder](LeanSolid/LinearElasticity/PressurizedCylinder.lean) verifies a three-dimensional solution with traction-free ends.
- `import LeanSolid.LinearElasticity.Plane` for plane stress and plane strain reductions of the three-dimensional isotropic law.
- `import LeanSolid.RigidBody` for three-dimensional rigid body dynamics, including linear momentum, torque, angular momentum, and Newton–Euler balance.
- `import LeanSolid.RigidBody.RotatingFrame` for velocity and acceleration transport in a rotating frame with a fixed origin, and Newton's law with Coriolis, centrifugal, and Euler terms.
- `import LeanSolid.AnalyticalMechanics` for point particles, generalized coordinates and forces, Euler–Lagrange and Hamilton equations, and equivalence with Newton's law for a Cartesian particle in a potential.
- `import LeanSolid.RigidBody.Rotation` for proper rotation matrices, unit quaternions, ZYX Euler angles, and verified conversions to rotation matrices.
- `import LeanSolid.Elastostatics` for weak equilibrium, energy principles, Galerkin estimates, and supported boundary-value models.
- `import LeanSolid.Plane` for Airy stress functions and plane Eshelby results.
- `import LeanSolid.AntiPlane` for antiplane elasticity, including wedge, crack, inclusion, and strip solutions.
- `import LeanSolid.Anisotropic` for the Stroh formulation.
- `import LeanSolid` for the full collection of results and examples.
- `import LeanSolid.Core` for shared mathematics and mechanics. See [selective imports](docs/SelectiveImports.md) for the individual domains, eight landmarks and the seven-finger study.

### Find a definition or theorem by concept

Use the module in the middle column after `import`. The last column gives declarations to look up in Lean.

| Question | Module | Definition and representative result |
| --- | --- | --- |
| How does a displacement gradient give infinitesimal strain? | [`LeanSolid.LinearElasticity.SmallStrain`](LeanSolid/LinearElasticity/SmallStrain.lean) | `strainField`, `strainField_apply` |
| How does the deformation gradient give Green–Lagrange strain? | [`LeanSolid.ContinuumMechanics.Theorems`](LeanSolid/ContinuumMechanics/Theorems.lean) | `greenStrain`, `greenStrain_one_add` |
| How do I recover strain from isotropic Lamé stress? | [`LeanSolid.Constitutive.LinearElasticity.Lame`](LeanSolid/Constitutive/LinearElasticity/Lame.lean) | `stress`, `compliance`, `stress_compliance` |
| How do I apply Cauchy stress to a current normal in a specified basis? | [`LeanSolid.ContinuumMechanics.BasedSpatialStatics`](LeanSolid/ContinuumMechanics/BasedSpatialStatics.lean) | `spatialTractionBased`, `spatialTractionBased_components` |
| How do I convert first Piola stress to Cauchy stress in specified bases? | [`LeanSolid.ContinuumMechanics.BasedStatics`](LeanSolid/ContinuumMechanics/BasedStatics.lean) | `cauchyFromPiolaBased`, `cauchyFromPiolaBased_components` |
| Where are strong spatial balance and a worked boundary-value solution? | [`LeanSolid.LinearElasticity.PressurizedCylinder`](LeanSolid/LinearElasticity/PressurizedCylinder.lean) | `IsSpatialEquilibriumOn`, `PressurizedCylinder.solves` |
| Where is weak equilibrium with prescribed displacement? | [`LeanSolid.Elastostatics.Sobolev.Dirichlet.Theorems`](LeanSolid/Elastostatics/Sobolev/Dirichlet/Theorems.lean) | `IsDirichletWeakSolution`, `existsUnique_dirichlet` |
| How does a hyperelastic energy give second Piola stress? | [`LeanSolid.Constitutive.Hyperelasticity.EnergyModels`](LeanSolid/Constitutive/Hyperelasticity/EnergyModels.lean) | `secondPiolaStress`, `saintVenantKirchhoff_secondPiola` |
| How does integrated divergence give outward flux on a Cartesian box? | [`LeanSolid.ContinuumMechanics.BoxFlux`](LeanSolid/ContinuumMechanics/BoxFlux.lean) | `boxBoundaryFlux`, `integral_spatialDivergence_box`, `boxBoundaryFlux_eq_sum_boxFaceFlux` |
| How do boundary fluxes transform or cancel across placed boxes? | [`LeanSolid.ContinuumMechanics.PatchTransport`](LeanSolid/ContinuumMechanics/PatchTransport.lean) | `piolaFaceFlux_cancel_adjacent`, `integral_spatialDivergence_eq_exterior_deformedBoxUnion` |

For smooth fields, `Korn.strain_eq_strainField` connects the component notation used in variational integration by parts to the Cartesian strain field. Dirichlet weak solutions quantify over zero-boundary Sobolev test fields. [Variational strain and integration by parts](LeanSolid/Elastostatics/Sobolev/Variational.lean) · [Weak equilibrium](LeanSolid/Elastostatics/Sobolev/Dirichlet/Definitions.lean)

## Build

Install [Elan](https://github.com/leanprover/elan), then run these commands from the repository root.

```sh
lake exe cache get
lake build
```

For shared mathematics and mechanics only, use `lake build SharedMechanics` and `import LeanSolid.Core`. Build the other target with `lake build Papers`, or choose an individual module such as `lake build LeanSolid.Classical.Ericksen1955`. The original `lake build LeanSolid` and `import LeanSolid` remain available. See [build targets and selective imports](docs/SelectiveImports.md).

The Lean toolchain and Mathlib revision are pinned. The build treats project warnings as errors, including warnings for unfinished proofs.

## Cite LeanSolid

For LeanSolid as a project, use the permanent DOI for all versions, [10.5281/zenodo.25169110](https://doi.org/10.5281/zenodo.25169110).

For reproducible research, cite the exact version you used. For **v1.0.0**, use the following citation.

> Song, S. (2026). *LeanSolid* (Version 1.0.0) [Computer software]. Zenodo. [https://doi.org/10.5281/zenodo.25169111](https://doi.org/10.5281/zenodo.25169111)

[View BibTeX](website/assets/leansolid-1.0.0.bib) · [Citation metadata](CITATION.cff) · [Archived source](https://zenodo.org/records/25169111)

## Roadmap after 1.0

Future work will extend the range of boundary conditions and material models covered by checked derivations.

- **Linear elasticity.** Extend the clamped model to mixed and pure-traction Sobolev boundary-value problems and add checked applications.
- **Fracture.** Formalize energy release and selected Griffith-type derivations.
- **Interfaces.** Specify traction–separation laws and assumptions behind interface conditions.
- **Instability.** Work through energy-based stability and elementary bifurcation examples.

## Related work

Thanks to the [lean-mechanics contributors](https://github.com/raphos-com/lean-mechanics). Their Lean 4 and Mathlib library spans classical, continuum, and discrete mechanics, including constitutive theory, fracture, contact, and stability. LeanSolid starts with small constitutive examples and focuses on expressing assumptions and checking individual derivations, including those developed with AI assistance.

The continuum comparison records the shared results, differences, and source revisions for the imported modules. [Continuum mechanics comparison](docs/CONTINUUM_MECHANICS_UPSTREAM.md)

## Contributing

See the [contribution guide](CONTRIBUTING.md) for conventions on physical definitions, module placement, and verification.

## Maintainer

Created and maintained by Siyuan Song ([@ssong26](https://github.com/ssong26)), a postdoctoral researcher in solid mechanics at Brown University.

Interested in collaborating on formalizing solid mechanics in Lean? Feel free to [open a GitHub issue](https://github.com/ssong26/LeanSolid/issues).

## License

[Apache-2.0](LICENSE).
