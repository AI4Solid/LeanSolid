# T-Stress and Path Stability of Pressurized Cracks

- **Contributor** — [ssong26](https://github.com/ssong26)
- **Topic** — Fracture mechanics, crack-path instability
- **Solution status** — Partially solved
- **Literature checked** — 2026-11-30

## The question

When a crack is opened by internal pressure, what quantity plays the role of the T-stress in the Cotterell–Rice criterion for the stability of straight Mode I growth? The question arises from a disagreement over the T-stress reported by Abaqus for cracks with loaded faces. The quantity extracted from the straight-crack stress field and the coefficient governing a perturbation of the crack path both need an explicit definition.

## Technical statement

Start with a straight crack in a homogeneous, isotropic, two-dimensional linear elastic solid in plane strain, with symmetric Mode I loading. Let $x$ point along the crack extension, $y$ be normal to the crack, and take tension as positive. Apply a prescribed uniform pressure $p>0$ to both crack faces, with zero shear traction. For the baseline propagation problem, assume the same pressure acts normal to the newly created faces up to the moving tip. Compare this with a case where a fluid lag leaves a finite traction-free segment behind the tip.

Let $T_{xx}^{(0)}$ denote the constant coefficient of the physical stress $\sigma_{xx}$ after removing the $K_I$ singular field. With pressure reaching the tip, the in-plane constant stress tensor of the straight-crack field is $\operatorname{diag}(T_{xx}^{(0)},-p)$. The constant tangential stress in the field shifted by $pI$ is therefore $T_{xx}^{(0)}+p$. For the fully pressurized benchmark, this shift makes the face tractions zero on any orientation, provided the outer boundary data are transformed consistently.

Derive the first-order change of $K_{II}$ for a small perturbation of the advancing crack path, including the traction on the perturbed faces, and impose local symmetry ($K_{II}=0$) at the advancing tip. Determine whether the sign governing growth or decay of the perturbation is that of $T_{xx}^{(0)}$, $T_{xx}^{(0)}+p$, or a quantity involving additional pressure or geometry terms. State the assumptions under which any single-coefficient criterion applies.

## Known results

- Cotterell and Rice derived the role of the nonsingular tangential stress for the directional stability of straight Mode I growth with traction-free faces. In their setting, negative T-stress is stabilizing and positive T-stress is destabilizing. [Original paper](https://doi.org/10.1007/BF00012619)
- Wang and Dempsey argued that Abaqus gives an incorrect value under crack-face traction. In their uniformly pressurized edge-crack example, they report approximately $-0.5260$ for the normalized Abaqus output and $+0.4740$ for the comparison value as the crack-length-to-width ratio tends to zero. [Wang and Dempsey, 2022](https://doi.org/10.1016/j.engfracmech.2022.108881)
- Hurtado and Bose rejected the claimed extraction error and attributed the discrepancy to the interpretation of the loaded-face asymptotic field and the definition of T-stress. The Abaqus theory guide defines its output as the constant coefficient of $\sigma_{11}$ and represents the crack-face tractions separately in the expansion. [Hurtado and Bose, 2023](https://doi.org/10.1016/j.engfracmech.2023.109590) · [Abaqus theory guide](https://docs.software.vt.edu/abaqusv2026/English/SIMACAETHERefMap/simathe-c-tstress.htm)

## What remains open

Relate the two reporting conventions to the actual path perturbation problem. A resolution should recover the original Cotterell–Rice result as $p\to0$, show explicitly what changes if pressure stops short of the advancing tip, and check the prediction in a benchmark where the two reported coefficients have opposite signs. The pressurized edge crack used by Wang and Dempsey provides a starting point for that comparison.

## References

1. B. Cotterell and J. R. Rice (1980). [Slightly curved or kinked cracks](https://doi.org/10.1007/BF00012619). *International Journal of Fracture*, 16, 155–169.
2. X. Wang and J. P. Dempsey (2022). [On the T-stress extraction method used by current version of Abaqus](https://doi.org/10.1016/j.engfracmech.2022.108881). *Engineering Fracture Mechanics*, 276, 108881.
3. J. A. Hurtado and K. Bose (2023). [Comments on Wang and Dempsey’s note](https://doi.org/10.1016/j.engfracmech.2023.109590). *Engineering Fracture Mechanics*, 291, 109590.
4. H. Zhang, W. Kong, Y. H. Liu, and Y. J. Chao (2024). [Modified Williams’ crack tip solution including crack face pressure](https://doi.org/10.1016/j.engfracmech.2023.109721). *Engineering Fracture Mechanics*, article 109721.
5. Dassault Systèmes. [T-stress extraction](https://docs.software.vt.edu/abaqusv2026/English/SIMACAETHERefMap/simathe-c-tstress.htm). *Abaqus 2026 Theory Guide*.

## Updates

- 2026-11-30 — Initial submission by ssong26.
