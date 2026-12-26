# Contributing to LeanSolid

## Document the physical definition

Give each new public definition a docstring that states its physical meaning and the assumptions needed to interpret it. Describe what the type enforces and what callers or theorems must supply. For field variables, identify the domain, the configuration, and the relevant index conventions. For densities and tractions, state the volume or area measure. For dimensional quantities, record the intended dimensions or nondimensionalization when relevant. Use a consistent system of units within a model and cite sources for empirical constants and material laws.

For example, `cauchyFromPiola F P` converts a reference-point first Piola stress to a current-point Cauchy stress when `det F ≠ 0`. The Lamé stress operator instead applies a particular material law. Its caller identifies the strain and stress measures. In small-strain elasticity they are infinitesimal strain and linearized Cauchy stress. In Saint Venant–Kirchhoff elasticity they are Green–Lagrange strain and second Piola stress. [Stress conversion](LeanSolid/ContinuumMechanics/Statics.lean) · [Lamé operator](LeanSolid/Constitutive/LinearElasticity/Lame/Definitions.lean) · [Saint Venant–Kirchhoff model](LeanSolid/Constitutive/Hyperelasticity/Models.lean)

## Place declarations by their dependencies

| Content | Placement |
| --- | --- |
| Reusable mathematics, such as derivative or tensor identities | Reuse Mathlib first, then use the relevant shared `LeanSolid.Math` module |
| Kinematics, stress conversions, traction, and balance applicable to multiple materials | The relevant mechanics module, with the configuration made explicit |
| Material response laws and consequences of a specific law | The relevant constitutive module |
| Results combining kinematics, a material law, balance, and boundary conditions | The module for that problem or application |

Prefer an existing module with matching scope. Introduce a new module when it gives a coherent result family or lets callers import the dependencies they need. When moving a public implementation, preserve the original declaration names and provide a public re-export at the old import path. Keep generic balance statements parameterized by the stress and body force they use so specific material models can instantiate them.

For example, spatial traction uses Cauchy stress and a spatial normal and gives force per unit current area. Nominal traction uses first Piola stress and a reference normal and gives force per unit reference area. Both are matrix-vector products in Cartesian coordinates. Their different inputs and area conventions warrant separate physical definitions. [Spatial statics](LeanSolid/ContinuumMechanics/SpatialStatics.lean) · [Reference statics](LeanSolid/ContinuumMechanics/Statics.lean)

For a tensor represented by components, document the input and output spaces and their bases. A composition contracts only matching spaces expressed in a common basis. Apply an explicit change of basis when the coordinates differ. In orthonormal bases, transposing the deformation gradient reverses its input and output, so `Fᵀ * F` acts on the reference space and `F * Fᵀ` acts on the current space. Multiplicative plasticity also needs an intermediate space. An interface for that decomposition should make the intermediate input and output match in Lean. [Deformation gradient](LeanSolid/ContinuumMechanics/Definitions.lean)

Use `BasedVector` for coordinates in an actual Mathlib basis and `BasedMatrix` for the coordinates of a linear map in a pair of bases. Model distinct physical spaces with distinct Lean types, even when their dimensions agree. Use `changeOfBasis` or `rebase` to express the same object in another basis. Treat the legacy `Tensor n` as a raw Cartesian component array. When a caller already has basis-indexed components, use `spatialTractionBased`, `nominalTractionBased`, or `cauchyFromPiolaBased` and take raw components only at the Cartesian compatibility boundary. For a metric-dependent operation such as the adjoint, state the metric assumptions that justify its matrix formula. [Component interfaces](LeanSolid/Math/BasedComponents.lean) · [Cauchy–Green bridge](LeanSolid/ContinuumMechanics/BasedKinematics.lean) · [Traction and stress conversion](LeanSolid/ContinuumMechanics/BasedStatics.lean) · [MIT continuum mechanics notes](https://web.mit.edu/abeyaratne/Volumes/RCA_Vol_II.pdf) · [Bower on tensors and change of basis](https://solidmechanics.org/Text/AppendixB/AppendixB.htm)

For an isotropic pressure term such as `-pI`, take the identity on the space on which the stress acts. Its matrix is the unit matrix in any common input and output basis. The incompressible neo-Hookean example proves that rebasing the computed stress agrees with rebasing the left Cauchy–Green tensor before applying the law. [Neo-Hookean basis example](LeanSolid/Constitutive/Hyperelasticity/BasedNeoHookean.lean)

For curvilinear coordinates, reuse the Cartesian balance definition. `tensorDivergence_eq_frame_curves` rewrites the divergence along coordinate curves once their tangents and scale factors are known. Use `movingFrame_divergence_components` to express the result in a moving orthonormal basis. It includes derivatives of the tensor components and of both basis factors in the tensor reconstruction. [Frame divergence](LeanSolid/Math/Calculus/FrameDivergence.lean) · [Moving-frame divergence](LeanSolid/Math/Calculus/MovingFrameDivergence.lean) · [Cylindrical specialization](LeanSolid/ContinuumMechanics/Cylindrical/Divergence.lean) · [Spherical specialization](LeanSolid/ContinuumMechanics/Spherical.lean)

## Register new modules

Record the implementation module and its group in [owners.tsv](scripts/architecture/owners.tsv). Keep import-only Core, Classical and Research views outside that table. Update [the selective inputs](tests/Selective.lean) and the [dependency checks](scripts/architecture/check.py) for new entry families. Regenerate the two library targets with `python scripts/architecture/libraries.py` and include the updated lakefile.toml. See [selective imports](docs/SelectiveImports.md) for the build and compatibility checks.

## Review the change

Keep each change centered on one physical concept or result family. Explain the scope and the principal results in the module documentation. Add a source when the module formalizes a named law, result, or benchmark. State model assumptions explicitly, including regularity, symmetry, invertibility, coercivity, and boundary conditions where they enter. If two quantities share a Lean type, use precise names and docstrings. Consider distinct types when they would prevent a concrete class of errors at a public interface.

Run `lake build LeanSolid`. For a public import change, check representative declarations through the affected entry points. CI runs each file in `tests/imports` separately with `lake lean <file>` so that unrelated imports cannot mask a missing export. Review the Lean statements against their physical interpretation, including sign and configuration conventions and whether the conclusions use the stated hypotheses.

These conventions adapt Physlib's guidance on documentation, module scope, reuse, and review to solid mechanics. [Physlib contributor instructions](https://github.com/leanprover-community/physlib/blob/master/AGENTS.md) · [Physlib review guidelines](https://github.com/leanprover-community/physlib/blob/master/docs/ReviewGuidelines.md) · [Physlib units](https://github.com/leanprover-community/physlib/blob/master/Physlib/Units/Basic.lean)
