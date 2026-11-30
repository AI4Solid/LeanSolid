# Buckling Mode for bimodular plate

- **Contributor** — [ssong26](https://github.com/ssong26)
- **Topic** — Instability
- **Solution status** — Partially solved
- **Literature checked** — 2026-11-30

## The question

Heat a thin bimodular plate whose ends are fixed so that it cannot freely expand along its length. At what temperature rise does it first buckle, what is the corresponding mode shape, and how does that shape evolve just beyond onset? Determine the lowest natural frequency along the flat equilibrium branch as heating increases. Which of these quantities is governed by the compressive modulus, the tensile modulus, or a combination that changes with the deformation?

## Technical statement

**Proposed benchmark.** Consider a perfect, homogeneous rectangular plate of length $L$, width $b$, thickness $h$, and mass density $\rho$. Take the two opposite ends at $x=0,L$ to be clamped, with in-plane displacement, transverse displacement, and normal slope set to zero there. The two long edges are free. Apply a quasistatic, spatially uniform temperature rise $\Delta T$ with a constant positive thermal expansion coefficient $\alpha$ and no external mechanical loading or through-thickness temperature gradient.

Use a geometrically nonlinear thin-plate model with von Kármán kinematics. For a first benchmark, take a plane-stress energy with zero Poisson coupling and split the principal elastic strains $e_i$ into tensile and compressive parts. Compute these strains from the membrane and bending strains at each depth after subtracting $\alpha\Delta T I$. The benchmark energy density is

$$
W(e_1,e_2)=\tfrac12\sum_{i=1}^{2}
\left[E_t\max(e_i,0)^2+E_c\min(e_i,0)^2\right],
\qquad E_t,E_c>0.
$$

Solve the in-plane equilibrium of the flat plate first to obtain the thermal prestress. Then address three related quantities.

1. **Static onset.** Find the first critical temperature rise $\Delta T_{\mathrm{cr}}$ at which the flat branch loses incremental stability to a transverse perturbation. Identify the associated mode shape or critical mode space if several modes become critical together.
2. **Natural frequency.** Find the lowest transverse natural frequency $\omega_1(\Delta T)$ about the flat, thermally prestressed equilibrium. Determine whether it tends to zero at static onset in this conservative model and how the frequency curve depends on $E_t/E_c$.
3. **Postbuckling.** Continue the nearby nonflat equilibria from the first critical point. Determine the leading shape and amplitude–temperature relation, which branches are stable, and where through the thickness the elastic strain changes sign as the plate deflects.

Use the tangent stiffness where it exists. At a strain-sign switch where the energy lacks a classical second derivative, check stability with directional energy variations and state the interpretation of any frequency derived there.

## Known results and historical background

- **Inelastic column buckling.** Shanley’s 1947 paper and von Kármán’s accompanying discussion provide historical context for the distinction between the stiffness governing first instability and the stiffness governing subsequent deflection. Their problem concerns inelastic columns. The benchmark above uses reversible bimodular elasticity for a thermally loaded plate. [Shanley’s paper](https://doi.org/10.2514/8.1346) · [Bibliographic record for von Kármán’s discussion, reference 21](https://www.aimsciences.org/article/doi/10.3934/dcdss.2023214#references)
- **Thermal buckling with clamped edges.** A theoretical and experimental study considers fully clamped rectangular plates and identifies the critical temperature and buckling mode. It provides a comparison case for the support conditions and onset calculation. [Thermal buckling of rectangular plates](https://www.sciencedirect.com/science/article/abs/pii/S0020768300002407)
- **Thermal buckling with unequal moduli.** A recent analysis derives critical temperature differences for simply supported bimodular functionally graded rectangular plates under several temperature profiles. It gives a direct comparison for the effect of unequal moduli on thermal onset under a different support and material model. [Thermal Buckling Analysis of Bimodular Functionally Graded Rectangular Thin Plates](https://doi.org/10.3390/math14111809)

## What remains open

For the proposed two-end-clamped benchmark, characterize $\Delta T_{\mathrm{cr}}$, the first mode and frequency curve, and the stable initial postbuckling branch as functions of the modulus ratio and plate geometry. Determine which quantities can be obtained from the compressed flat state alone and which depend on regions entering tension during deflection. In particular, check whether any effective modulus that reproduces the onset also reproduces the near-onset postbuckling response.

A resolution would specify the assumptions under which each modulus enters and provide a derivation or a converged numerical benchmark that recovers the equal-modulus case $E_t=E_c$.

## References

1. F. R. Shanley (1947). [Inelastic Column Theory](https://doi.org/10.2514/8.1346). *Journal of the Aeronautical Sciences*, 14, 261–267.
2. Th. von Kármán (1947). Discussion of “Inelastic Column Theory.” *Journal of the Aeronautical Sciences*, 14, 267–268. [Bibliographic entry, reference 21](https://www.aimsciences.org/article/doi/10.3934/dcdss.2023214#references).
3. [Thermal buckling of rectangular plates](https://www.sciencedirect.com/science/article/abs/pii/S0020768300002407). *International Journal of Solids and Structures*.
4. [Thermal Buckling Analysis of Bimodular Functionally Graded Rectangular Thin Plates](https://doi.org/10.3390/math14111809). *Mathematics*, 14(11), 1809.

## Updates

- 2026-11-30 — Initial submission by ssong26.
