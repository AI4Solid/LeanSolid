# Module ownership and imports

The [Lake configuration](../lakefile.toml) defines two default library targets. SharedMechanics provides common definitions and results. Papers adds specialist results and compatibility modules.

- [LeanSolid.lean](../LeanSolid.lean) is the compatibility entry. [Selective imports](SelectiveImports.md) describes narrower public views. Building the compatibility entry alone need not build every view.
- The [owner inventory](../scripts/architecture/owners.tsv) maps implementation modules to groups. Match an existing peer. Core belongs to SharedMechanics. Other groups belong to Papers. Keep dependencies flowing from specialized work to shared theory. Extract common lemmas before importing an unrelated paper.
- The generator handles LeanSolid.Core and its descendants, LeanSolid.Classical.* and LeanSolid.Research.* as import views. Keep implementations outside these views. Update the relevant public import and [client checks](../tests/imports/) when adding an export.
- Edit the inventory and run `python3 scripts/architecture/libraries.py` when adding, moving or retiring modules. Review the generated section of lakefile.toml. If adding a public view, review [closure expectations](../scripts/architecture/check.py), [selective tests](../tests/Selective.lean) and the build selector in [guide.html](../website/guide.html).
- In a fresh checkout run `lake build SharedMechanics` then `python3 scripts/architecture/libraries.py --check --artifacts core` before building Papers. After the full build use `--check --artifacts all` and the compiled import check in [DeveloperGuide](DeveloperGuide.md). Cached artifacts from an earlier full build invalidate the core isolation experiment.
- The [PDEAtlas adapter](../Adapters/PDEAtlas/) has its own build instructions and dependencies. Optional adapter entries in the catalog do not contribute to the homepage project totals.
