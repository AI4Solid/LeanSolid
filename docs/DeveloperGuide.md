# From a mechanics claim to a reviewed change

Start at the repository root. Check the working tree, current branch and upstream main SHA. Preserve unrelated edits. Branch from the verified base. Use the Lean version in [lean-toolchain](../lean-toolchain) and the Mathlib revision in [lake-manifest.json](../lake-manifest.json). Use elan, Git and Python 3.10+ with UTF-8. Commands here use python3. On Windows use the corresponding Python executable.

For a fresh checkout confirm `lake --version` and run `lake exe cache get` to populate dependency artifacts. Use the existing manifest. Save a known-good build result before debugging a change.

1. Write the physical claim with domains, units, frame, regularity, sign convention and boundary conditions. Find the existing vocabulary via the [catalog](TheoremExplorer.md) or a source search. Read the statement before proof details.
2. Follow [CONTRIBUTING](../CONTRIBUTING.md) and the [module ownership rules](Architecture.md). Keep downstream names and imports stable. Record provenance in the same change. Avoid placeholders, new axioms or weakened statements to make compilation pass.
3. Test the smallest target first. For example run `lake build LeanSolid.RigidBody.GraspingSpin`. Check a concrete public use and any relevant limiting cases. Review the mathematical assumptions independently of compilation.
4. Regenerate affected outputs in [dependency order](Automation.md). A proof-only edit can change the catalog fingerprint. Check the diff for unrelated generated changes.
5. Reproduce [CI](../.github/workflows/ci.yml) from the repository root. Use a clean build directory for the PR-only isolation tests. Run each client independently.

```sh
python3 scripts/check_handoff.py
python3 scripts/architecture/libraries.py --check
python3 scripts/generate_explorer.py --check
python3 scripts/generate_library_guide.py --check
lake build SharedMechanics
lake build LeanSolid
lake build
lake env python3 scripts/architecture/check.py
for f in tests/imports/*.lean; do lake lean "$f" || exit 1; done
for f in LandmarkResults/*/*.lean; do lake env lean "$f" || exit 1; done
```

Use a POSIX shell for the loops. Check the exit status of every step. For the optional adapter use [BoundaryIntegration](BoundaryIntegration.md). Record the exact revision and distinguish local tests, remote CI and any untested clients. Follow [Release](Release.md) for publication.
