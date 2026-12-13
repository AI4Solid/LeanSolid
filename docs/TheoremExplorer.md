# LeanSolid Theorem Explorer

## Design and delivery plan

1. Extract the catalog after the Lean build. Follow [doc-gen4](https://github.com/leanprover/doc-gen4)'s separation of documentation tooling and library dependencies. Use Lean's environment and source ranges, with the same declaration scope as ProjectMetrics. Keep core and optional imports distinct.
2. Publish a versioned JSON snapshot and stable links per declaration. Use Lean's pretty-printed types, source docstrings, source positions, and transitive axioms. Keep private lemmas visible on request. Never suggest importing a private name.
3. Provide constant lookup inspired by [Loogle](https://loogle.lean-lang.org/) and a problem-oriented entry inspired by [LeanSearch](https://leansearch.net/). Start with local ranked text, bilingual topic aliases and explicit signature/body edges. Typed unification and embedding search remain future options. Separate statement references from proof or definition references. Show reverse edges and paths through clickable references.
4. Test an independent Lake client, representative direct imports, and combined adapter imports. Check for stale source snapshots and enforce the same axiom policy as the library. Keep the [module map](../website/LibraryMap/) as the import graph.
5. Validate the static site and package discovery. Keep generated data reproducible. Do not publish from the generator.

## Registry review

On 2026-12-13 the [public repository](https://github.com/AI4Solid/LeanSolid) showed Apache-2.0, a root lake-manifest.json and zero stars. [Reservoir criteria](https://reservoir.lean-lang.org/inclusion-criteria) require at least two stars and a public non-fork repository with a recognized license and manifest. No indexed entry was confirmed. Recheck after eligibility changes. This does not prevent direct Lake imports.

## Local preview

Run `python scripts/preview_explorer.py` and open `.lake/TheoremExplorer.html` directly. The offline file embeds the data. For the normal site, run `python -m http.server 8000 --bind 127.0.0.1 --directory website` and open [Theorem Explorer](http://127.0.0.1:8000/TheoremExplorer/). No API key, remote search backend or external JavaScript is needed.

- Search `互等定理`, `诺特定理` or `density of smooth functions on Lipschitz domains`. A few short scope notes and bilingual topic aliases supplement the original documentation. Matching uses normalized words and substrings, not Lean unification or vector embeddings.
- Try `type:LeanSolid.Elastostatics.IsWeakSolution` for direct signature references, `proof:LeanSolid.Elastostatics.betti_of_pairwise_symmetry` for direct theorem proof references and `uses:LeanSolid.PDEAtlas.lipschitz_mixed_density` for both types and bodies. These operators take one full name. Use the filters to narrow the results.
- Select a result or follow a dependency to open its API entry. Copy link uses a named fragment. The search parameter `?q=Betti` shares a text query. Private declarations are hidden from ordinary search by default. Their internal names may change.
- The J-integral walkthrough is a separate teaching file. The index links to the demo without attributing its declarations to the installed library.

## Regenerate and check

From the LeanSolid root with the pinned Lean toolchain and Python 3.10+ run

```sh
lake build
python scripts/check_boundary_adapter.py
python scripts/generate_explorer.py
python scripts/generate_explorer.py --check
python scripts/check_explorer_names.py
python scripts/preview_explorer.py
```

An existing isolated build can be reused. Pass `--atlas ../atlasAudit` to both the generator and the name checker when using the custom work directory described in [BoundaryIntegration](BoundaryIntegration.md). Rebuild the adapter first when its sources or transitive dependencies change. The generator never downloads dependencies itself beyond the normal Lake build.

For an optional browser test use Node with Playwright available and run `node scripts/test_explorer.cjs`. It uses headless Edge by default. Set `BROWSER_CHANNEL=chrome` for Chrome. It serves the page from local files via request interception and also tests the offline file.

The CI snapshot check recomputes the source fingerprint and verifies the schema relationships, standard axiom list and representative proof edges. It does not recompile the adapter. The full name checker runs Lean in a combined environment. It does not claim every minimal import was tested individually.

## External client

The [example](../examples/ExplorerClient/UseBetti.lean) is a separate Lake package requiring LeanSolid by path. The checkout must have its dependencies installed. The example shares the package cache with the parent to avoid downloading Mathlib twice.

```sh
cd examples/ExplorerClient
lake update --keep-toolchain
lake env lean UseBetti.lean
```

For another project, point the path dependency at the matching LeanSolid checkout. Match the Lean toolchain and Mathlib revision in the catalog. The core example needs no PDEAtlas build. The optional adapter requires the dedicated build and LEAN_PATH from the integration guide.

## Machine-readable contract

[theorems.json](../website/TheoremExplorer/theorems.json) schema 1 records the Lean toolchain, Mathlib revision, a normalized SHA-256 source fingerprint and an entries array. Each entry carries a fully qualified name, kind, package, module, source path, one-based declaration line, privacy flag, original docstring, pretty-printed Lean type and transitive axioms. `signature` and `body` list constant references to other named catalog entries. A null body indicates no body was exported. An empty list indicates no indexed references. The same name can occur in both lists. Compiler-generated constants without declaration ranges and external libraries are intentionally outside this graph. Proof references are syntactic, not a minimal logical dependency set.

The optional title, keywords and scope fields are editorial discovery aids. A missing docstring stays empty. The Lean declaration controls applicability. Pretty printing can elide proof terms, and GitHub main can differ from a local source snapshot. The fingerprint avoids attributing unpublished changes to an earlier Git commit.

The first local snapshot covers 3,851 core declarations and 175 adapter declarations. Of 4,026 records, 2,949 are theorem declarations and 544 are private across all kinds. Original docstrings are available for 2,648 entries. The separate Lake example applies Betti reciprocity to two weak solutions. General natural-language reasoning and exhaustive hand-written mathematical summaries are outside this initial release.
