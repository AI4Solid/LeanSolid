# LeanSolid contributor instructions

Follow [CONTRIBUTING.md](CONTRIBUTING.md) when adding, reviewing, or moving declarations. Pay particular attention to the configuration, measure, and material assumptions of physical definitions. For component operations, identify each input and output basis and check the contracted indices. Preserve public declaration names and import paths during compatible reorganizations. Validate changes with the build and the affected public entry points.

## Sources & Integrations

Whenever LeanSolid uses a mathematical result, proof argument, or Lean proof from another project, add or update the corresponding entry in [Sources & Integrations](website/SourcesIntegrations/index.html) in the same change. This applies to direct imports, adaptations, independent reimplementations based on an upstream proof, and integrations verified outside the main build.

- Credit the project and original author when known. Link to the original result or proof, preferably at a fixed revision, and preserve required attribution and license notices in the code.
- State the result and relevant assumptions. Link to the corresponding LeanSolid or companion declarations and explain how the external work connects to them. Distinguish what was reused or adapted from what LeanSolid proves independently.
- Before marking the work complete, verify that the page covers each new use, that the links resolve to the intended sources, and that the description matches the implementation. Extend an existing entry when appropriate.

## Start a maintenance task

Check the current branch, local edits and upstream main before changing files. Use a fresh branch from a verified base. Preserve ongoing work. Read only the guide for your task, then inspect the source and tests. Do not publish, merge, tag or send messages without authorization.

| Task | Start here |
| --- | --- |
| Scope and existing research | [Handoff](HANDOFF.md), [research directions](docs/ResearchDirections.md) |
| Define, prove, refactor | [Contribution rules](CONTRIBUTING.md), [developer checks](docs/DeveloperGuide.md), [architecture](docs/Architecture.md) |
| Regenerate outputs | [Automation map](docs/Automation.md), [catalog](docs/TheoremExplorer.md) |
| Website, blog or package history | [Website](docs/Website.md), [package log](docs/PackageChangelog.md) |
| Failed build or deployment | [Troubleshooting](docs/Troubleshooting.md), [release](docs/Release.md) |

This checkout is public. Keep credentials, unpublished work, private review notes, machine paths and local logs outside tracked files. Update the relevant guide with any changed workflow and run [the handoff checker](scripts/check_handoff.py). State which checks actually ran and what remains unverified.
