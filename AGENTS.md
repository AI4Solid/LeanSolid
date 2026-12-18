# LeanSolid contributor instructions

Follow [CONTRIBUTING.md](CONTRIBUTING.md) when adding, reviewing, or moving declarations. Pay particular attention to the configuration, measure, and material assumptions of physical definitions. For component operations, identify each input and output basis and check the contracted indices. Preserve public declaration names and import paths during compatible reorganizations. Validate changes with the build and the affected public entry points.

## Sources & Integrations

Whenever LeanSolid uses a mathematical result, proof argument, or Lean proof from another project, add or update the corresponding entry in [Sources & Integrations](website/SourcesIntegrations/index.html) in the same change. This applies to direct imports, adaptations, independent reimplementations based on an upstream proof, and integrations verified outside the main build.

- Credit the project and original author when known. Link to the original result or proof, preferably at a fixed revision, and preserve required attribution and license notices in the code.
- State the result and relevant assumptions. Link to the corresponding LeanSolid or companion declarations and explain how the external work connects to them. Distinguish what was reused or adapted from what LeanSolid proves independently.
- Before marking the work complete, verify that the page covers each new use, that the links resolve to the intended sources, and that the description matches the implementation. Extend an existing entry when appropriate.
