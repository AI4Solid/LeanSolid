# LeanSolid Developer Log handoff

This is the public website-blog branch of AI4Solid/LeanSolid. It is checked out into website/Blog by [main Pages](https://github.com/AI4Solid/LeanSolid/blob/main/.github/workflows/pages.yml). Keep it separate from the Lean package. Verify the branch and upstream website-blog revision and preserve local work. Keep drafts, private reviews, credentials and local paths outside this published tree.

## Edit an article

1. Start from an existing article with the right genre. Keep a stable lowercase slug and an index.html in that directory. Set the heading, author, date, metadata, canonical URL under /LeanSolid/Blog/ and relative stylesheet links. Preserve established URLs. Distinguish development logs and reflections.
2. Add the dated entry and summary to [index.html](index.html). Check byline and publication date against the article. [blog.css](blog.css) supplies blog overrides. The parent stylesheet is supplied by main. The main homepage featured list is also manual. Update it in a separate main change if needed. Package changelog entries come from package commits only.
3. For a realistic preview, copy the public files into LeanSolid/Blog under a temporary web root with main’s website assets under LeanSolid/assets. Serve the root on loopback. Check both the index and direct article URL, phone layout, navigation, citations and any code or equations. The current registry is /OpenProblems/. Older posts may link to /LeanSolid/OpenProblems/. Check the destination before copying navigation.
4. Publish only when authorized. Push the approved revision to website-blog. A push here alone does not deploy. Dispatch the main workflow or use an approved main change that triggers it.

```sh
gh workflow run pages.yml --ref main -R AI4Solid/LeanSolid
gh run list -R AI4Solid/LeanSolid --workflow pages.yml
```

Record both SHAs, verify the [live index](https://ai4solid.github.io/LeanSolid/Blog/) and the article. If stale inspect the second checkout, path case and deployment status. For rollback prepare a reviewed revert on website-blog before redeploying main. Re-running a prior main SHA still reads the current blog branch. See the [website guide](https://github.com/AI4Solid/LeanSolid/blob/main/docs/Website.md).
