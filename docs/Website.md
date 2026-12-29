# Maintaining the LeanSolid site

[Organisation map and design](https://github.com/AI4Solid/AI4Solid.github.io/blob/main/HANDOFF.md) · [Automation](Automation.md) · [Release](Release.md)

| Public route | Edit here | Deployment |
| --- | --- | --- |
| /LeanSolid/ | [homepage](../website/index.html), inline CSS and [inclusion mesh](../website/assets/inclusion.svg) | [Pages](../.github/workflows/pages.yml) uploads website |
| /LeanSolid/guide.html | [build selector and detailed metrics](../website/guide.html), [selector logic](../website/assets/build.js) | Preserve options, count markers and script IDs |
| /LeanSolid/Blog/ | [website-blog branch](https://github.com/AI4Solid/LeanSolid/tree/website-blog) at its root | Second checkout into website/Blog during main deployment |
| /OpenProblems/ | [registry repository](https://github.com/AI4Solid/OpenProblems) | Independent workflow |
| /, /HarnessSolid/, /contact/ | [organisation repository](https://github.com/AI4Solid/AI4Solid.github.io) | Independent root Pages deployment |

## Editing

The front page is organized by the [four research directions](ResearchDirections.md). Keep the compact scope line, clickable citation DOI, Download and Developer Log sections and collapsed package history. Preserve fragment IDs including research, library, audit, classics, docs and updates. Match the right-column Georgia headings and smaller metadata. The site has its own styles. Changing the organisation stylesheet does not update this page.

The homepage selections, developer log links and displayed version are editorial. Add a new article to the blog index and update featured links here separately. Maintain the [sources register](../website/SourcesIntegrations/index.html) by hand. Generated counts, table rows, catalog and history use the [automation map](Automation.md). Keep project-relative links and case intact.

## Preview and recover

Serve a disposable copy of website under a parent directory named LeanSolid, with the blog branch contents in LeanSolid/Blog and no Git metadata. From its parent run `python3 -m http.server 8000 --bind 127.0.0.1` and visit /LeanSolid/. Test root-relative links against the corresponding site. Check desktop and narrow screens, both build selector snippets, filters, source links, DOI, blog dates, SVG and the package history toggle. Verify the live result after deployment.

For a failed deployment inspect the job and both source revisions. A blog-only change needs a main Pages dispatch. If the regression came from the blog, restore the reviewed article revision first. A main rerun fetches the current blog tip. Follow [Release](Release.md) for recovery.
