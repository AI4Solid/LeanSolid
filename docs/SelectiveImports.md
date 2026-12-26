# Selective imports

Choose one entry for the work you need. For instance, to use rotations without the grasping development, build the module from the repository root with `lake build LeanSolid.Core.RigidBody` and use the following in a Lean file.

```lean
import LeanSolid.Core.RigidBody

#check LeanSolid.RigidBody.IsRotationMatrix
#check LeanSolid.RigidBody.torque_shift_origin
```

The existing `import LeanSolid` still provides the complete collection of results. These entry points share one Lake package and one copy of each proof. Selecting an import limits which modules Lean loads. A Git checkout still includes the entire source package. Build the selected module explicitly before using a standalone Lean client.

## Shared mathematics and mechanics

Use `LeanSolid.Core` for the shared collection. The following narrower imports omit specialized developments. Existing subject entries retain their original behavior.

| Area | Import |
|---|---|
| Rigid body motion and balance | `LeanSolid.Core.RigidBody` |
| Elastic statics | `LeanSolid.Core.Elastostatics` |
| Plane elasticity | `LeanSolid.Core.Plane` |
| Constitutive models | `LeanSolid.Core.Constitutive` |
| Hyperelastic models | `LeanSolid.Core.Constitutive.Hyperelasticity` |
| Continuum mechanics | `LeanSolid.Core.ContinuumMechanics` |
| Hyperelasticity in continuum mechanics | `LeanSolid.Core.ContinuumMechanics.Hyperelasticity` |

The existing Math, LinearElasticity, AnalyticalMechanics, AntiPlane and Anisotropic entries are already part of Core. The Mollifier module retains its original non-exported status through the aggregate entry.

## Papers and research

See the [landmark register](../LandmarkResults/README.md) for scope, assumptions and attribution. Counts below include transitive LeanSolid implementation dependencies at the introduction of these entries. They exclude the new import wrappers, Mathlib and the Lean runtime. Overlapping counts cannot be added.

| Work | Import | Modules |
|---|---|---:|
| Betti | `LeanSolid.Classical.BettiReciprocity` | 47 |
| Liouville | `LeanSolid.Classical.LiouvillePhaseVolume` | 4 |
| Grasping | `LeanSolid.Classical.Grasping1990` | 94 |
| Eshelby | `LeanSolid.Classical.EshelbyInclusion` | 134 |
| Biot | `LeanSolid.Classical.Biot1963` | 30 |
| Rivlin | `LeanSolid.Classical.Rivlin1948` | 44 |
| Ericksen | `LeanSolid.Classical.Ericksen1955` | 145 |
| Noether | `LeanSolid.Classical.Noether1918` | 61 |
| Seven-finger study | `LeanSolid.Research.Grasping.SevenFingers` | 92 |

Betti and Liouville reuse shared theory. The seven-finger study imports an existing grasping proof. Ericksen uses inverse metric, invariant and spectral results through RivlinInverseStrain and RivlinAxes, which also load RivlinStrain. Reassess these six direct imports before extending this dependency.

## Maintaining the boundary

The [ownership table](../scripts/architecture/owners.tsv) classifies implementation modules independently of authorship. Add one reviewed row per new implementation module. Keep import-only views separate. Core must remain closed under ordinary and public imports. A specialized family may use Core and its own implementation. Any further cross-family use requires a documented justification and a narrow exception in the checker.

The [selective test inventory](../tests/Selective.lean) lists the independent roots. Run the complete build, explicitly build those roots, then check the compiled graph with `lake env python scripts/architecture/check.py`. The graph check reads Lean module metadata, including non-exported imports. Run each file under tests/imports in its own Lean process. The [CI workflow](../.github/workflows/ci.yml) shows the commands. The website library map follows the legacy root. The source line count includes the new entry files, which introduce no declarations.
