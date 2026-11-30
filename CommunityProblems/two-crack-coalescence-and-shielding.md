# When Do Two Cracks Coalesce or Shield Each Other?

- **Contributor** — [ssong26](https://github.com/ssong26)
- **Topic** — Fracture mechanics, crack interaction
- **Solution status** — Partially solved
- **Literature checked** — 2026-11-30

## The question

When two cracks grow in a brittle plate under tension, their stress fields interact. When does that interaction cause them to join, and when does one crack reduce the driving force at the other enough to delay or arrest its growth? ssong26 proposed this benchmark, motivated by the challenge of predicting multiple freely propagating cracks discussed in the [Oberwolfach workshop report](https://publications.mfo.de/handle/mfo/4108).

## Technical statement

Consider a rectangular brittle plate in plane stress under monotonic, quasistatic displacement-controlled tension. Place two initially straight, parallel through-thickness cracks in the interior, with their initial lines perpendicular to the loading direction. Fix the plate dimensions and fracture toughness. Vary the separation normal to the crack lines and the offset along them, normalized by the mean initial crack length. Begin with equal lengths and then test a small length mismatch to see whether the outcome persists when symmetry is broken.

Use homogeneous isotropic linear elasticity and a specified quasistatic brittle fracture evolution law. Allow both cracks to change direction. Measure shielding by comparing a tip’s energy release rate with that of an isolated crack of the same initial length and location at the same imposed displacement. Track which tip advances first and whether the cracks coalesce before either crack reaches an external boundary. Record any intervals of arrested growth separately, since shielding and later coalescence can occur in the same specimen.

## Known results

- The Oberwolfach workshop report discusses methods for predicting fracture when multiple cracks can propagate freely, including variational and phase-field approaches. [Fracture as an Emergent Phenomenon](https://publications.mfo.de/handle/mfo/4108)
- A tensile study of PMMA specimens with parallel **edge** cracks examined shielding and size effects. It provides a comparison for shielding in a related geometry. [Parallel edge cracks under uniaxial tension](https://doi.org/10.1007/s10704-023-00756-1)

## What remains open

For this interior-crack benchmark, determine the regions in separation–offset space that lead to coalescence, and identify where shielding delays or arrests a crack. Quantify sensitivity to the initial length mismatch. A resolution would report a reproducible transition map, specify the evolution law and any model length scale, and check at least one predicted transition against crack paths measured in a controlled tensile test.

## References

1. Mathematisches Forschungsinstitut Oberwolfach (2024). [Fracture as an Emergent Phenomenon](https://publications.mfo.de/handle/mfo/4108). *Oberwolfach Reports*, Workshop Report 2024/01.
2. [Crack tip shielding and size effect related to parallel edge cracks under uniaxial tensile loading](https://doi.org/10.1007/s10704-023-00756-1). *International Journal of Fracture*, 245, 223–233 (2024).

## Updates

- 2026-11-30 — Initial submission by ssong26.
