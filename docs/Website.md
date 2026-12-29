
## Package changelog

Pages checks out full history and runs `python3 scripts/generate_package_changelog.py`
before upload. The generated HTML is published directly without a bot commit.
Use a descriptive commit subject for package changes. The list groups non-merge
commits by author date, covering LeanSolid sources, the Lake configuration,
dependency lockfile and toolchain. Website and documentation changes alone
do not create entries. Optional historical wording lives in
`scripts/package_summaries.json`. Use `--rows` for a read-only HTML preview.
