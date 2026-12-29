# Automation map

Run commands at the repository root. Read [DeveloperGuide](DeveloperGuide.md) for compiler tests and [Website](Website.md) for deployment boundaries. Treat generated files as outputs. Check the diff after each generator. If an input is missing, diagnose it before publishing.

## What runs when

- Push or pull request → [Lean CI](../.github/workflows/ci.yml). Three read-only generated-data checks run before Lean installation. The build then checks SharedMechanics, compatibility imports, the full library, compiled dependencies and individual clients. Fresh artifact isolation checks are PR-only. The handoff check also runs here.
- Matching pushes to main or manual dispatch → [Pages](../.github/workflows/pages.yml). Checkout with full history, fetch website-blog separately, run the four website generators in the order below, then upload website. Changes made by the runner do not create repository commits. Pages and Lean CI run independently. Check both.
- The workflow path list is authoritative. A push to the blog branch, a README-only edit or editing a script outside that list can leave the deployed page unchanged. Use [Release](Release.md) for a manual refresh.

## Before submitting changes

| Input or change | Producer and outputs | Validation |
| --- | --- | --- |
| Module inventory, views, ownership | [libraries.py](../scripts/architecture/libraries.py) reads [owners.tsv](../scripts/architecture/owners.tsv) and the source tree. Regenerate the end of lakefile.toml before building. | Run with --check. After building, run [check.py](../scripts/architecture/check.py) under lake env. See [Architecture](Architecture.md). |
| Lean definitions, proofs, adapters, pins or indexer | [generate_explorer.py](../scripts/generate_explorer.py) uses [Explorer.lean](../scripts/Explorer.lean) and checked objects to write [theorems.json](../website/TheoremExplorer/theorems.json). | Run with --check. This checks the existing snapshot, not a new extraction. Follow [TheoremExplorer](TheoremExplorer.md) for names and offline checks. |
| Optional boundary adapter | [check_boundary_adapter.py](../scripts/check_boundary_adapter.py) prepares the pinned isolated build for extraction. | Follow [BoundaryIntegration](BoundaryIntegration.md). Pass matching work and atlas paths. |
| Classical proofs, assisted works and totals | [update_metrics.py](../scripts/update_metrics.py) runs [ProjectMetrics.lean](../scripts/ProjectMetrics.lean) and updates marked cells in README and website/guide.html. | Run after building, then with --check. Reconcile the legacy import scope with both targets. |
| Public theorem audit | [check_public.py](../scripts/check_public.py) produces local inventory and axiom diagnostics. [audit_ledger.py](../scripts/audit_ledger.py) reads .lake/after.tsv, source evidence and manual classifications to write docs/AUDIT.csv. | Run the inventory first. Review classifications against [AUDIT.md](../AUDIT.md). Regeneration cannot certify physical adequacy. |
| Catalog usability | [check_explorer_names.py](../scripts/check_explorer_names.py) checks names. [preview_explorer.py](../scripts/preview_explorer.py) writes .lake/TheoremExplorer.html. | Inspect representative private/public entries, imports, declaration links and optional adapter entries. |

For a new module, regenerate membership, build and check imports, rebuild affected adapters, refresh the catalog, then regenerate metrics and website outputs. Do not manually change sourceHash or weaken validation to bypass a stale snapshot. Review and commit the generated changes that CI compares with the repository. Never commit local caches, credentials, raw logs or private notes.

## Pages build order

1. `python3 scripts/generate_library_map.py` reads the module tree and writes [modules.js](../website/LibraryMap/modules.js). Check representative import edges.
2. `python3 scripts/generate_landmark_page.py` reads the [classical register](../LandmarkResults/README.md), linked result metadata and [AssistedWorks.csv](AssistedWorks.csv). Keep one coverage marker per result, unique PDF paths and valid dates. It populates LandmarkResults and AssistedWorks rows and research counts in the guide. The featured items on the homepage remain editorial.
3. `python3 scripts/generate_library_guide.py` reads membership, source line counts, the catalog, landmarks and [selective imports](../tests/Selective.lean). It updates [libraries.js](../website/TheoremExplorer/libraries.js), the guide table and homepage totals. The adapter is excluded. Run with --check before pushing. Keep the selector options synchronized with the imports. Preserve the targets and metric comment pairs.
4. `python3 scripts/generate_package_changelog.py` replaces only the package history block in the homepage. Use --rows for a read-only preview. See [PackageChangelog](PackageChangelog.md).

Run the four generators on a clean disposable checkout for a deployment rehearsal. Compare the diff before choosing which outputs to commit. For a new generator, document its inputs, outputs and trigger here, add its check or workflow step and exercise a changed input. Run `python3 scripts/check_handoff.py`.

## Supporting scripts and trigger changes

[AuditInventory.lean](../scripts/AuditInventory.lean) supplies the inventory for the public checker. Run `lake env lean scripts/AuditPremises.lean` to inspect [premise examples](../scripts/AuditPremises.lean) independently. The [browser test](../scripts/test_explorer.cjs) exercises online and offline catalog behavior after preview generation. See [catalog setup](TheoremExplorer.md) for the browser prerequisite.

The library map follows imports reachable from LeanSolid.lean. Selective views outside that graph can still appear in the guide. When changing the guide script itself, inspect Pages filters explicitly. A change to scripts/generate_library_guide.py alone does not currently trigger Pages. Check both the new trigger and the output if adding one.
