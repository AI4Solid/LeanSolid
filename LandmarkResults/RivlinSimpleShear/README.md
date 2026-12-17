# Rivlin's Invariant Stress Law, Simple Shear and Torsion

<!-- metrics-paper: complete -->

**Field:** Hyperelasticity

**Brief description:** Derives the forces for compressible and incompressible cuboid shear and incompressible cylinder torsion from an isotropic energy.

**Primary reference.** R. S. Rivlin, *Large elastic deformations of isotropic materials IV. Further developments of the general theory*, *Philosophical Transactions of the Royal Society of London. Series A*, 241(835), 379–397 (1948). One application in the paper derives the surface forces needed for simple shear of a cuboid. [Original paper](https://doi.org/10.1098/rsta.1948.0024)

**Formalization status.** Complete for the mathematical results of Part IV under the assumptions listed below. The numbering below follows the original journal edition. The [Springer reprint](https://link.springer.com/chapter/10.1007/978-1-4612-2416-7_8) occupies pp. 90–108. The table groups equations proved by a common tensor identity. Section 1 introduces the problems solved in the subsequent sections.

## Source coverage

| Original location | Lean correspondence |
| --- | --- |
| §2, (2.1)–(2.4) | [RivlinStrain](../../LeanSolid/Constitutive/Hyperelasticity/RivlinStrain.lean) gives the direction cosines in both frames (`elementDirection_apply`), the placement differential (`rivlin_line_differential`), and the transformed direction (`rivlin_direction_change`). Directions represent nonzero line elements. |
| §2, (2.5)–(2.7) | `rivlin_length_ratio` gives the squared stretch as the quadratic form of C. `rivlin_six_strains` expands half its excess over one. The mixed coefficients are twice the corresponding Green strain entries. [greenStrain_one_add](../../LeanSolid/ContinuumMechanics/Theorems.lean) expands the strain in the material displacement gradient. |
| §2, (2.8)–(2.11) | Apply the differential and direction formulas to the inverse motion. [rivlin_almansi_length and rivlin_almansi_displacement](../../LeanSolid/Constitutive/Hyperelasticity/RivlinInverseStrain.lean) express the Coker–Filon quadratic form using the current displacement gradient. |
| §2, (2.12)–(2.17) | [rivlin_inverse_cofactor, rivlin_spatial_minors and rivlin_spatial_minors_inverse](../../LeanSolid/Constitutive/Hyperelasticity/RivlinInverseStrain.lean) give the inverse metric and both cofactor conversions. The primed strain has twice its tensor equal to B minus the identity. |
| §3, (3.1)–(3.2) | [rivlin_paired_axes and rivlin_principal_length](../../LeanSolid/Constitutive/Hyperelasticity/RivlinAxes.lean) give paired orthonormal frames and the forward and inverse length forms. A repeated stretch permits rotations in its eigenspace, so the assertion of a unique frame on p. 383 needs qualification. |
| §3, (3.3)–(3.6) | [rivlin_principal_roots, rivlin_stretch_invariants and rivlin_inverse_roots](../../LeanSolid/Constitutive/Hyperelasticity/RivlinAxes.lean) give the secular equations and elementary symmetric functions of squared stretches. |
| §3, (3.7) | [rivlin_reciprocal_invariants and rivlin_left_right_invariants](../../LeanSolid/Constitutive/Hyperelasticity/RivlinInverseStrain.lean) give the three invariants of the inverse spatial metric as I₂/I₃, I₁/I₃ and 1/I₃. |
| §4, (4.1) | [rivlin_symmetric_energy](../../LeanSolid/Constitutive/Hyperelasticity/RivlinAxes.lean) reconstructs the unordered squared stretches with multiplicities. Differentiability of the resulting invariant energy is a separate assumption in stress calculations. |
| §4, (4.2)–(4.6) | The energy gradient and push-forward below give (4.2)–(4.3). [rivlin_adj_polynomial and rivlin_inverse_stress](../../LeanSolid/Constitutive/Hyperelasticity/RivlinSeth.lean) give the minor and inverse-metric forms for both material classes. |
| §5, (5.1)–(5.7) | [RivlinSeth](../../LeanSolid/Constitutive/Hyperelasticity/RivlinSeth.lean) rewrites Seth stress, compares coefficients, derives the required first and mixed partials, and proves the necessary condition λ = −μ for a C² energy on a neighborhood of realizable invariant states. `spatialCombination_injective` justifies comparison in principal axes with three distinct squared stretches. |
| §6, (6.1)–(6.5) | [rivlin_principal_stress and rivlin_biaxial](../../LeanSolid/Constitutive/Hyperelasticity/RivlinPrincipal.lean) use squared principal stretches and eliminate the pressure when the third normal stress vanishes. Set J = 1 for (6.5). |
| §7, pp. 387–388 | [neoHookean_uniaxial](../../LeanSolid/Constitutive/Hyperelasticity/Incompressible.lean) gives the nonlinear tensile law. [rivlin_linear_shear_iff and rivlin_shear_test_ambiguity](../../LeanSolid/Constitutive/Hyperelasticity/RivlinPrincipal.lean) show why shear stress alone cannot recover the whole energy. [RivlinIdentification](../../LeanSolid/Constitutive/Hyperelasticity/RivlinIdentification.lean) adds a transverse normal measurement and recovers the two tangential derivatives at nonzero shear. |
| §8, (8.1)–(8.7) | [rivlin_nominal_expansion](../../LeanSolid/Constitutive/Hyperelasticity/RivlinEquations.lean) decomposes the energy gradient into the three invariant coefficients. With the multiplier zero, its divergence gives the compressible internal force in (8.1). |
| §8, (8.8)–(8.14) | [rivlin_material_div](../../LeanSolid/Constitutive/Hyperelasticity/RivlinEquations.lean) gives all three Cartesian equations. The geometric terms are row divergences of the three explicit matrices in `rivlinD`. The Hessian terms are contractions with the material derivatives of the invariants. |
| §9, (9.1)–(9.4) | The same identity with unit Jacobian and an extension independent of the third invariant gives two energy terms and the cofactor times the material pressure gradient. The cofactor divergence vanishes by the Piola identity. |
| §§10–11, (10.1)–(11.2) | [rivlin_boundary_expansion](../../LeanSolid/Constitutive/Hyperelasticity/RivlinEquations.lean) gives the three components for any oriented reference normal in either specialization. |
| §12, (12.1)–(12.5) | [RivlinCuboid](../../LeanSolid/Constitutive/Hyperelasticity/RivlinCuboid.lean) and [RivlinGeneral](../../LeanSolid/Constitutive/Hyperelasticity/RivlinGeneral.lean) give the placement, constant invariants, stresses and equilibrium. With spatially varying pressure the only spatial divergence term is the gradient of the additive pressure. In material coordinates §9 includes its cofactor transform. |
| §12, (12.6)–(12.14) | [rivlin_free_z and rivlin_oblique_free_z](../../LeanSolid/Constitutive/Hyperelasticity/RivlinLoads.lean) give the traction-free transverse faces and both projections on the inclined faces. Multiply current projections by the area ratio below for reference loads. |
| §12, (12.15)–(12.17) | [rivlin_oblique_alternative and rivlin_normal_load_difference](../../LeanSolid/Constitutive/Hyperelasticity/RivlinLoads.lean) give the alternative loading and the pressure-independent difference of normal loads. |
| §13, (13.1)–(13.3) | [rivlin_compressible_faceTraction](../../LeanSolid/Constitutive/Hyperelasticity/RivlinGeneral.lean) gives all signed face loads including the third energy derivative. |
| §14, (14.1)–(14.3) | [RivlinTwist](../../LeanSolid/Constitutive/Hyperelasticity/RivlinTwist.lean) gives the gradient and invariants. The radial calculation combines the separate Cartesian coefficients of (14.3) before differentiation. |
| §14, (14.4)–(14.7) | [twist_partial_deriv and twist_multiplier_deriv](../../LeanSolid/Constitutive/Hyperelasticity/RivlinTorsion.lean) give the Hessian terms and radial pressure equation. The derivative of radial stress used here follows from `cylinderRadial_deriv`. The Cartesian divergence proof also covers the axis. |
| §14, (14.8)–(14.12) | [twist_wall_from_energy](../../LeanSolid/Constitutive/Hyperelasticity/RivlinCylinder.lean) and [twist_multiplier_conversion](../../LeanSolid/Constitutive/Hyperelasticity/RivlinTorsion.lean) fix the integration constant from the lateral load and express the pressure integral in squared radius. |
| §14, (14.13)–(14.16) | [twist_end_from_energy](../../LeanSolid/Constitutive/Hyperelasticity/RivlinCylinder.lean) gives both end loads. [twist_area_vectors, twist_nominal_loads and twist_mooney_end](../../LeanSolid/Constitutive/Hyperelasticity/RivlinTorsion.lean) give reference forces and the free-wall Mooney specialization including its neo-Hookean limit. |

The correspondence uses equivalent tensor identities for component calculations.
In §§9–14 the paper adds pressure to the stress. For a two-invariant energy
its multiplier is the negative of the library multiplier below. The pressure
in the inverse-metric stress also absorbs the isotropic energy terms.

## Strain and experimental identification

For a reference Cartesian unit line \(e_i\), write \(u_i=|Fe_i|-1\)
and let \(\alpha_{ij}\) be the current angle between two distinct
material lines. With \(E=(C-\mathbf1)/2\),

\[
 E_{ii}=u_i+\tfrac12u_i^2,\qquad
 2E_{ij}=(1+u_i)(1+u_j)\cos\alpha_{ij},\qquad
 u_i=\sqrt{1+2E_{ii}}-1 .
\]

[RivlinStrain](../../LeanSolid/Constitutive/Hyperelasticity/RivlinStrain.lean)
proves these conversions for the line and angle conventions stated here.
The angular formula assumes nonvanishing deformed lines.

Writing \(e_1,e_2,e_3\) for the principal invariants of \(E\), the
same module proves the conversion in both directions
(\(\texttt{rivlin_C_invariants}\), \(\texttt{rivlin_strain_invariants}\)):

\[
(I_1,I_2,I_3)=(3+2e_1,\ 3+4e_1+4e_2,\ 1+2e_1+4e_2+8e_3).
\]

For \(J=1\) this gives \(e_1+2e_2+4e_3=0\).

In spatial principal axes let \(b_i\) be the squared stretches and
\(\sigma_i\) the principal Cauchy stresses. For distinct \(i,j,k\)
and \(b_i\ne b_j\), the stress slope

\[
m_{ij}=\frac{J(\sigma_i-\sigma_j)}{2(b_i-b_j)}=w_1+b_k w_2
\]

eliminates hydrostatic pressure. If the three squared stretches are pairwise
distinct, \(w_2=(m_{12}-m_{13})/(b_3-b_2)\) and \(w_1=m_{12}-b_3w_2\).
An absolute stress with known pressure gives \(w_3\). At \(J=1\),
changing the ambient derivative \(w_3\) by \(\delta\) and the multiplier
by \(2\delta\) leaves the stress unchanged.
[RivlinPrincipal](../../LeanSolid/Constitutive/Hyperelasticity/RivlinPrincipal.lean)
derives these results from the spatial law. For a differentiable path
\(u(t)\) in invariant space with integrable work rate,
[rivlin_invariant_work](../../LeanSolid/Constitutive/Hyperelasticity/RivlinIdentification.lean)
gives \(W(u(b))-W(u(a))=\int_a^b\sum_i w_i(u(t))u_i'(t)\,dt\).
The third term vanishes on paths with constant third invariant.
These results do not identify the energy outside the measured states.

## General theory

Let \(F\) map material to spatial Cartesian components, \(J=\det F>0\),
\(C=F^T F\), \(B=FF^T\). Write \(w_i=\partial W/\partial I_i\) for
the derivatives of energy per reference volume at the three principal
invariants of \(C\), with \(I_3=J^2\). The spatial stress is

\[
\sigma=\frac{2}{J}\left[w_1B+w_2(I_1 B-B^2)+w_3J^2\mathbf 1\right]-p\mathbf 1.
\]

Set \(p=0\) for compressible response. Under \(J=1\) the isotropic term
\(2w_3\mathbf 1\) can be absorbed into the multiplier. The incompressible
law uses an ambient extension of the energy off \(I_3=1\).

| Result | Lean proof |
| --- | --- |
| Differentiate the constrained energy to obtain \(P\) | [rivlin_invariant_piola](../../LeanSolid/Constitutive/Hyperelasticity/RivlinGeneral.lean) |
| Push the material law to \(J\sigma=PF^T\) and divide by \(J\) | [rivlin_kirchhoff and rivlin_spatial_law](../../LeanSolid/Constitutive/Hyperelasticity/RivlinLaw.lean) |
| Independent rotations of the two Cartesian frames | [rivlin_stress_rotate](../../LeanSolid/Constitutive/Hyperelasticity/RivlinStress.lean) |
| \(P=\sigma\,\mathrm{cof}\,F\), oriented surface forces and moment balance | [rivlin_nominal_pullback, rivlin_boundary_force and rivlin_moment_balance](../../LeanSolid/Constitutive/Hyperelasticity/RivlinMotion.lean) |
| \(\mathrm{Div}\,P+J(b-i)\circ\chi=0\) iff \(\mathrm{div}\,\sigma+b-i=0\) at the corresponding point | [rivlin_motion_iff](../../LeanSolid/Constitutive/Hyperelasticity/RivlinMotion.lean) |

The motion theorem works at fixed time. Body force \(b\) and inertia
\(i=\rho a\) are supplied per current volume. It assumes a componentwise
\(C^2\) placement and differentiable spatial stress rows, with local
invertibility supplied by a left inverse near the material point.

## Homogeneous shear

At shear \(\gamma\), the invariant triple is
\((3+\gamma^2,3+\gamma^2,1)\). Put \(d=2(w_1+2w_2+w_3)-p\)
and \(\tau=2(w_1+w_2)\gamma\). The general nominal stress is

\[
P=\begin{pmatrix}
d&\tau&0\\ (p-2w_2-2w_3)\gamma&d&0\\0&0&d+2w_2\gamma^2
\end{pmatrix}.
\]

[RivlinGeneral](../../LeanSolid/Constitutive/Hyperelasticity/RivlinGeneral.lean)
derives the reference tractions, the compressible specialization, the
normal difference \(\sigma_{11}-\sigma_{22}=\gamma\tau\), and the
incompressible choice \(d=0\).
[RivlinCuboid](../../LeanSolid/Constitutive/Hyperelasticity/RivlinCuboid.lean)
derives \(F\) from the placement and proves constant-stress equilibrium.
For the two faces originally normal to \(e_1\), the current area ratio is
\(\sqrt{1+\gamma^2}\). The other four ratios are one.
The current traction is the corresponding signed column of \(P\) divided
by that ratio (\(\texttt{cuboid_current_traction}\)).

## Simple torsion of a solid cylinder

For twist \(k\) per reference length and radius \(R>0\), the motion
maps \((r,a,z)\) to \((r,a+kz,z)\). The local order is circumferential,
axial, radial. In this order the gradient is a shear of amount \(\gamma=kr\).
In the formulas below \(w_i(s)\) is evaluated at
\((3+k^2s,3+k^2s,1)\), where \(s=r^2\).

\[
q(s)=L+\int_{R^2}^{s} k^2 w_1(t)\,dt,\quad
\sigma_{rr}=q,\quad \sigma_{\theta\theta}=q+2w_1 k^2s,\quad
\sigma_{zz}=q-2w_2 k^2s,\quad \sigma_{\theta z}=2(w_1+w_2)kr.
\]

The side traction is \(L e_r\), with \(L=0\) for a free wall.
The end tractions are \(\pm(\sigma_{\theta z}e_\theta+\sigma_{zz}e_z)\)
per current area. Cartesian differentiation in \(s\) includes the axis.

| Result | Lean proof |
| --- | --- |
| Inverse placement, gradient, unit Jacobian, local shear and invariants | [RivlinTwist](../../LeanSolid/Constitutive/Hyperelasticity/RivlinTwist.lean) |
| Pressure and stress from the energy in the rotated section | [twist_stress](../../LeanSolid/Constitutive/Hyperelasticity/RivlinStress.lean) |
| Cartesian divergence, radial integral and constitutive field identity | [cylinder_divergence, cylinderRadial_deriv and twist_stress_field](../../LeanSolid/Constitutive/Hyperelasticity/RivlinBalance.lean) |
| Strong equilibrium in the open cylinder and both boundary loads from energy | [twist_spatial_equilibrium, twist_end_from_energy and twist_wall_from_energy](../../LeanSolid/Constitutive/Hyperelasticity/RivlinCylinder.lean) |

Strong equilibrium assumes \(W\) is \(C^2\) at the invariant states
for squared radii in an open neighborhood of \([0,R^2]\). The boundary
identities require differentiability at the individual state.

## Mooney–Rivlin shear specialization

Take the homogeneous deformation \(x_1=X_1+\gamma X_2,\ x_2=X_2,\ x_3=X_3\). LeanSolid verifies its stress formulas for the incompressible two-invariant energy
\(W=c_1(I_1-3)+c_2(I_2-3)\), using \(C=F^{\mathsf T}F\). The incompressibility multiplier \(p\) uses the library convention \(W-p(J-1)\).

Let \(d=2(c_1+2c_2)-p\) and \(\tau=2(c_1+c_2)\gamma\). The nominal stress is

\[
P=
\begin{pmatrix}
d & \tau & 0\\
(p-2c_2)\gamma & d & 0\\
0 & 0 & d+2c_2\gamma^2
\end{pmatrix}.
\]

The columns give force per unit reference area on the three positive cuboid faces. The corresponding negative faces carry the opposite tractions. With \(p=2(c_1+2c_2)\), the normal stress on the shear plane vanishes. The Cauchy shear is then \(\sigma_{12}=\tau\), and the normal stresses satisfy \(\sigma_{11}=\gamma\tau\) and \(\sigma_{33}=2c_2\gamma^2\).

| Quantity | LeanSolid representation |
| --- | --- |
| Homogeneous shear gradient and unit Jacobian | [simpleShearGradient and jacobian_simpleShearGradient](../../LeanSolid/Constitutive/Hyperelasticity/RivlinShear.lean#L15) |
| Two-invariant stored energy and pressure multiplier | [mooneyRivlinEnergy and constrainedEnergy](../../LeanSolid/Constitutive/Hyperelasticity/Incompressible.lean) |
| Nominal stress and reference traction | [rivlin_simpleShear_nominalStress](../../LeanSolid/Constitutive/Hyperelasticity/RivlinShear.lean#L23), [rivlin_simpleShear_faceTraction](../../LeanSolid/Constitutive/Hyperelasticity/RivlinShear.lean#L69) |
| Spatial stress with zero normal stress on the shear plane | [rivlin_simpleShear_cauchyStress](../../LeanSolid/Constitutive/Hyperelasticity/RivlinShear.lean#L52) |

## Public entry points

```lean
import LeanSolid

#check LeanSolid.ContinuumMechanics.Hyperelasticity.rivlin_six_strains
#check LeanSolid.ContinuumMechanics.Hyperelasticity.rivlin_principal_identification
#check LeanSolid.ContinuumMechanics.Hyperelasticity.rivlin_shear_energy_recovery
#check LeanSolid.ContinuumMechanics.Hyperelasticity.rivlin_motion_iff
#check LeanSolid.ContinuumMechanics.Hyperelasticity.rivlin_material_div
#check LeanSolid.ContinuumMechanics.Hyperelasticity.rivlin_oblique_alternative
#check LeanSolid.ContinuumMechanics.Hyperelasticity.twist_multiplier_deriv
#check LeanSolid.ContinuumMechanics.Hyperelasticity.twist_mooney_end
#check LeanSolid.ContinuumMechanics.Hyperelasticity.cuboid_current_traction
#check LeanSolid.ContinuumMechanics.Hyperelasticity.twist_spatial_equilibrium
#check LeanSolid.ContinuumMechanics.Hyperelasticity.twist_end_from_energy
#check LeanSolid.ContinuumMechanics.Hyperelasticity.twist_wall_from_energy
#check LeanSolid.ContinuumMechanics.Hyperelasticity.rivlin_simpleShear_nominalStress
#check LeanSolid.ContinuumMechanics.Hyperelasticity.rivlin_simpleShear_cauchyStress
#check LeanSolid.ContinuumMechanics.Hyperelasticity.rivlin_simpleShear_faceTraction
```
