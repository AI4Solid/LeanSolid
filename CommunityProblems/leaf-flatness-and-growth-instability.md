# How Does a Growing Leaf Stay Flat?

- **Contributor** — [ssong26](https://github.com/ssong26)
- **Topic** — Biological morphogenesis, growth mechanics, thin-sheet instability
- **Solution status** — Partially solved
- **Literature checked** — 2026-11-30

## The question

A leaf can remain nearly flat as it grows, even though its margin and interior can grow at different rates. When does mechanical feedback on growth maintain flatness, and when does a flat leaf first become unstable? Can the same model predict whether the first out-of-plane mode is a global bend or localized ripples near the margin?

## Technical statement

Use a thin, initially flat elastic strip of length $L$, width $b$, and thickness $h$ as a benchmark for a leaf blade. Take the strip to be mechanically free, with symmetric marginal bands that have a higher preferred longitudinal growth rate than the interior. Assume uniform growth through the thickness and use quasistatic thin-plate mechanics with an evolving in-plane growth strain.

First prescribe the growth strain and find the critical accumulated edge-to-interior growth mismatch and first buckling mode. Then couple the longitudinal growth rate to the through-thickness average of longitudinal stress. As a benchmark, take the growth rate to be its prescribed value plus $\chi\bar{\sigma}_{xx}$, where tension is positive and $\chi\geq 0$ is a feedback coefficient. This law tests a stress-relaxing feedback in which compression slows growth and tension accelerates it. Its biological validity is a separate modeling question.

Determine whether the flat growth trajectory reaches a mechanical instability for a sustained preferred growth-rate difference. If it does, record the critical accumulated mismatch and identify the first mode as the aspect ratio, marginal-band width, and feedback coefficient vary. Track margin wavelength when the unstable mode localizes near the edge.

## Known results

- Nath and coauthors observed excess marginal growth and the development of negative Gaussian curvature in *CINCINNATA* mutant snapdragon leaves. [Nath et al., 2003](https://doi.org/10.1126/science.1079354)
- *The shape of a long leaf* uses leaf dissections, foam-strip experiments, and stability analysis to explain how prescribed differential growth produces global saddle shapes and localized edge ripples. It provides a benchmark for the prescribed-growth part of this problem. [Primary study](https://pmc.ncbi.nlm.nih.gov/articles/PMC2799782/)
- *How to grow a leaf* identifies the coordination of molecular patterning, spatial growth, and mechanical feedback as an open question in the maintenance and modulation of leaf flatness. [2026 review](https://doi.org/10.1016/j.pbi.2026.102915)

## What remains open

The proposed benchmark asks how feedback changes the stability of the flat growth trajectory and when it changes the first buckling mode. A resolution would recover the prescribed-growth limit at $\chi=0$, give a stability boundary or a reproducible numerical map, and report which predictions could be tested by measuring spatial growth rates and three-dimensional leaf shape over time.

## References

1. [How to grow a leaf: Generating, maintaining, and modulating flatness](https://doi.org/10.1016/j.pbi.2026.102915). *Current Opinion in Plant Biology*, 92, 102915 (2026).
2. U. Nath, B. C. W. Crawford, R. Carpenter, and E. Coen (2003). [Genetic Control of Surface Curvature](https://doi.org/10.1126/science.1079354). *Science*, 299, 1404–1407.
3. [The shape of a long leaf](https://pmc.ncbi.nlm.nih.gov/articles/PMC2799782/). *Proceedings of the National Academy of Sciences* (2009).
4. M. Lewicka and L. Mahadevan (2022). [Geometry, analysis, and morphogenesis: Problems and prospects](https://doi.org/10.1090/bull/1765). *Bulletin of the American Mathematical Society*, 59.

## Updates

- 2026-11-30 — Initial submission by ssong26.
