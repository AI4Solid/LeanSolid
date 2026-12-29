# Package changelog

The bottom of [the homepage](../website/index.html) contains a collapsed Package changelog. The [blog](https://ai4solid.github.io/LeanSolid/Blog/) contains essays. [CHANGELOG.md](../CHANGELOG.md) is a curated release history. The three have separate sources.

## Data flow

[Pages](../.github/workflows/pages.yml) uses fetch-depth 0. The [generator](../scripts/generate_package_changelog.py) reads Git history at HEAD, excluding merges. Its path list covers LeanSolid/**/*.lean, LeanSolid.lean, lakefile.toml, lakefile.lean, lake-manifest.json and lean-toolchain. Standalone paper files outside those paths, website changes and documentation alone do not appear. A mixed commit can appear. Keep its subject concise, accurate and suitable for the public website.

The generator groups by author date (%as), newest date first. Within each day identical summaries share a row with individual commit links. HTML text is escaped. [Historical overrides](../scripts/package_summaries.json) are pairs of a space-separated list of seven-character commit prefixes and a display summary. Check prefix uniqueness and attribution before grouping. Edit an override to correct wording after publication without rewriting history.

## Preview and acceptance

1. Run `git rev-parse --is-shallow-repository`. For a shallow clone fetch full history from the verified upstream. Uncommitted edits are invisible to git log.
2. Run `python3 scripts/generate_package_changelog.py --rows`. Compare dates and commit links with `git log --no-merges --format="%as %h %s" -- LeanSolid LeanSolid.lean lakefile.toml lakefile.lean lake-manifest.json lean-toolchain`. The generator restricts the directory to Lean files.
3. On a disposable checkout run the generator without --rows twice. The second run should leave the same HTML. Inspect the pair of package-changelog comments, expand the disclosure and test a commit link on desktop and mobile.
4. After a matching push, wait for the intended Pages run. Expand [the deployed list](https://ai4solid.github.io/LeanSolid/#updates). Check for the package commit, not necessarily the deployment SHA. A docs-only commit should leave the list unchanged.

## Recovery

Missing entries usually mean a path mismatch, merge commit, different HEAD, shallow history or missing deployment. Compare PATHS to the main push filters. Keep both in sync when changing package boundaries. Restore exactly one ordered opening and closing marker if replacement fails. If content is stale, compare artifact, workflow SHA and cached page. Follow [Release](Release.md) to redeploy. No bot write access is needed.
