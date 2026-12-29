# Diagnosing a failed check

Start with the failing workflow step, exact revision and first actionable error. Keep raw diagnostics local. Record the command, exit code and result of a retry separately.

| Symptom | Check and response |
| --- | --- |
| HTTP 403 downloading elan before compilation | Inspect the requested URL, runner access, service status and rate limits. Retry the same SHA for a suspected transient failure. Avoid changing proofs or toolchain pins to fix network access. |
| Local build differs from CI | Compare lean-toolchain, Lake version, manifest and checkout. Check a clean target with the same dependencies. Keep UTF-8 enabled on Windows. |
| Lean proof suggestion or error | Build the module by name and read its diagnostic. A suggestion is informational. Recheck the statement, downstream exports and catalog after editing. |
| Ownership or closure mismatch | Check owners.tsv, view imports and generated globs. Follow [Architecture](Architecture.md). Test isolation in a fresh build directory. |
| Stale source fingerprint or missing adapter | Check [catalog inputs](TheoremExplorer.md), pinned dependencies, adapter objects and timestamps. Rebuild before extraction. |
| Stale selector, missing table or marker | Compare tests/Selective.lean with website/guide.html and inspect [generator order](Automation.md). Preserve unique comment pairs. |
| Blog or history missing | Verify the second checkout branch, fetch depth, workflow trigger, package paths and deployed SHA. See [PackageChangelog](PackageChangelog.md). |
| Runner runtime warning | Identify the action and any nested action in the log. Inspect its published action.yml, runner and permissions requirements before upgrading. Verify CI and Pages after a targeted update. |

If a result is still uncertain, say what passed and which verification remains outstanding. See [Release](Release.md) for rollback.
