# Publication and recovery

1. Record the intended repository, branch and remote SHA. Review the diff, attribution, tests, public links and data scope. Publish only with authorization. Avoid force pushes. If the upstream moved, reconcile the changes and rerun affected checks.
2. Distinguish a site edit from a package release. The visible label in website/index.html does not set the Lake version, create a tag or issue a DOI. For a release reconcile lakefile.toml, [citation metadata](../CITATION.cff), README, [release notes](../CHANGELOG.md), displayed version and verified archive record. Preserve historical DOI links. Tagging, changing dependencies and archiving are separate decisions.
3. For a combined publication update the authorized website-blog revision first, then main. Record both SHAs. Review the [Pages trigger paths](../.github/workflows/pages.yml). For a blog-only refresh or a missed trigger, dispatch the workflow on main after the blog update.

```sh
gh workflow run pages.yml --ref main -R AI4Solid/LeanSolid
gh run list -R AI4Solid/LeanSolid --branch main
```

Select by workflow and SHA. Use `gh run view RUN_ID -R AI4Solid/LeanSolid --log-failed` for failures. Verify [Lean CI](../.github/workflows/ci.yml) and Pages separately. Inspect the public URL, build guide, catalog, blog article and package history as relevant. A successful upload alone does not verify the deployed files.

For recovery preserve evidence, identify the failing commit, prepare a reviewed revert of that change on the affected branch and run the same checks. Obtain authorization before publishing a rollback. Restore the blog source before rerunning Pages for a blog regression. Other AI4Solid sites deploy independently.
