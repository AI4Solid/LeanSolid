# Landmark Results

This index connects classical results in solid and rigid-body mechanics to their verified LeanSolid declarations. Each entry gives the historical reference, states the result in modern notation, and links directly to the proof.

| Classical result | Primary reference | LeanSolid declaration |
| --- | --- | --- |
| [Betti's reciprocal theorem](BettiReciprocity/README.md) | Enrico Betti, *Teoria della elasticità* (1872–1873) | [`LeanSolid.Elastostatics.betti`](../LeanSolid/Elastostatics/Corollaries.lean#L24) |
| [Eshelby's ellipsoidal inclusion](EshelbyInclusion/README.md) | J. D. Eshelby, *The determination of the elastic field of an ellipsoidal inclusion, and related problems* (1957) | [`uniformInterior`](../LeanSolid/Elastostatics/Eshelby/RadialInversion.lean), [`angularEshelby_apply_eq_semiaxis`](../LeanSolid/Elastostatics/Eshelby/AngularMoments.lean), [`inhomogeneousInclusion`](../LeanSolid/Elastostatics/Eshelby/EquivalentInclusion.lean) |
| [Rivlin's invariant stress law, shear and torsion](RivlinSimpleShear/README.md) | R. S. Rivlin, *Large elastic deformations of isotropic materials IV* (1948) | [rivlin_motion_iff](../LeanSolid/Constitutive/Hyperelasticity/RivlinMotion.lean), [cuboid_current_traction](../LeanSolid/Constitutive/Hyperelasticity/RivlinCuboid.lean), [twist_spatial_equilibrium](../LeanSolid/Constitutive/Hyperelasticity/RivlinCylinder.lean) |
| [Biot's surface instability of rubber in compression](BiotSurfaceInstability/README.md) | M. A. Biot, *Surface instability of rubber in compression* (1963) | [Loading paths and thresholds](../LeanSolid/ContinuumMechanics/Hyperelasticity/BiotPaths.lean), [Surface response](../LeanSolid/ContinuumMechanics/Hyperelasticity/BiotResponse.lean), [Fourier decomposition and reconstruction](../LeanSolid/ContinuumMechanics/Hyperelasticity/BiotFourier.lean#L133) |
| [The geometry of grasping](GeometryOfGrasping/README.md) | X. Markenscoff, L. Ni, and C. H. Papadimitriou, *The Geometry of Grasping* (1990) | [Seven fingers under the four-contact condition and for polyhedra](../LeanSolid/RigidBody/GraspingSevenResults.lean) and [general bounds](../LeanSolid/RigidBody/GraspingCore.lean) |
| [Noether's first and second theorems](NoetherInvariantVariation/README.md) | Emmy Noether, *Invariante Variationsprobleme* (1918) | [Noether theorems through the Hilbert criterion](../LeanSolid/Noether/Generated.lean) |
| [Liouville's theorem for Hamiltonian mechanics](LiouvillePhaseVolume/README.md) | Joseph Liouville, *Note sur la Théorie de la Variation des constantes arbitraires* (1838) | [Phase-volume preservation for smooth local Hamiltonian flows](../LeanSolid/AnalyticalMechanics/Liouville.lean) |

Each row records a verified classical result. The individual entries state how much of the original publication is covered.

For each new entry, identify the particular result within the paper, map its quantities and assumptions to Lean, and describe the scope of the existing proof. Link to the library declaration as the source of the proof. In the entry README, include a `**Field:**` line, a one-sentence `**Brief description:**` line, and the coverage marker used to generate the website. These entries are documentation and require no additional Lean imports.
