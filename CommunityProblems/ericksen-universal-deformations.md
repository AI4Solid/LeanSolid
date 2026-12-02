# Ericksen’s Problem: Universal Deformations in Incompressible Elasticity

- **Contributor** — [ssong26](https://github.com/ssong26)
- **Topic** — Nonlinear elasticity, universal deformations
- **Solution status** — Preprint stage
- **Literature checked** — 2026-12-02

## The question

Do the six classical families exhaust the local universal deformations of a three-dimensional, homogeneous, isotropic, incompressible hyperelastic solid? The longstanding case is that of three distinct, spatially constant principal stretches whose directions can vary in space.

## Technical statement

Consider an orientation-preserving, incompressible local deformation of class $C^3$. Call it universal if, for every sufficiently smooth isotropic strain-energy function $W(I_1,I_2)$, a pressure field can enforce static equilibrium without body forces. The pressure and the required boundary tractions may depend on $W$. The classification asks whether every such deformation agrees locally with a member of Families 0–5, including regular continuations of the classical coordinate formulas.

For constant, pairwise distinct principal stretches, the key step is to prove that one principal direction has an integrable orthogonal plane field on a neighborhood. Equivalently, for a suitable local unit principal direction $e_i$, the quantity $e_i\cdot\operatorname{curl}e_i$ vanishes throughout that neighborhood.

## Known results

- Ericksen’s 1954 work identified four nonhomogeneous families associated with varying principal invariants. In the constant-invariant branch, homogeneous isochoric deformations form Family 0. Singh and Pipkin’s logarithmic cylindrical Family 5 shows that constant principal stretches can also occur in nonhomogeneous universal deformations.
- Jingbei Bai’s October 2026 preprint claims completeness of the six families for the local $C^3$ problem. Its Theorem 2.1 establishes the principal-plane integrability condition, which is then used with earlier classifications in Theorem 2.2. [Preprint](https://mechanicsarxiv.org/index.php/engineering/preprint/view/155) · [SageMath reproduction files](https://github.com/Jingbei-Bai/Ericksen-complete)
- **AI disclosure.** Bai reports using OpenAI Codex for mathematical discussions, proof assistance, SageMath code, and editing prose and LaTeX. Bai takes responsibility for the mathematical content, computations, and final manuscript. [Author disclosure, p. 212](https://mechanicsarxiv.org/index.php/engineering/preprint/download/155/165/134#page=212)

## What remains to verify

The claim is recorded at the preprint stage. LeanSolid has yet to independently check the proof and its accompanying calculations. The local theorem leaves separate global questions, such as which classical deformations extend injectively around a full annulus and admit a single-valued pressure.

## References

1. J. L. Ericksen (1954). [Deformations possible in every isotropic, incompressible, perfectly elastic body](https://doi.org/10.1007/BF01601214). *ZAMP*, 5, 466–489.
2. M. Singh and A. C. Pipkin (1965). [Note on Ericksen’s problem](https://doi.org/10.1007/BF01590971). *ZAMP*, 16, 706–709.
3. J. Bai (2026). [A local solution of Ericksen’s problem](https://mechanicsarxiv.org/index.php/engineering/preprint/view/155). MechanicsArXiv, version 1, posted October 16, 2026.

## Updates

- 2026-12-02 — Initial submission by ssong26.
