# Biot's Surface Instability of Rubber in Compression

<!-- metrics-paper: complete -->

**Field:** Elastic instability

**Brief description:** Derives the incremental moduli, normal surface stiffness and distinct instability thresholds for plane strain and uniaxial compression.

**Primary reference.** M. A. Biot, [Surface instability of rubber in compression](https://doi.org/10.1007/BF03184638), *Applied Scientific Research, Section A* 12 (1963), 168–182.

**Formalization status.** Complete for the mathematical results of the paper under the conditions below. The crosswalk below follows the journal pagination. It groups the 58 numbered equations by mathematical dependence.

## What becomes unstable?

The material occupies a half-space, compressed parallel to its traction-free boundary. Its deformation is incompressible and its energy per reference volume is neo-Hookean. A neutral mode is a nonzero infinitesimal equilibrium perturbation that decays with depth. The criterion is independent of positive horizontal wavenumber. It does not select a wrinkle wavelength or amplitude.

Let \(a,b\) denote the stretches along the surface and into the depth in a principal plane. With natural shear modulus \(\mu_0>0\), set

\[
t=a^2/b^2,\quad k=\sqrt t,\quad
P=\mu_0(b^2-a^2),\quad \mu=\mu_0(a^2+b^2)/2,\qquad
\zeta=P/(2\mu)=(1-t)/(1+t).
\]

Here \(P>0\) denotes compression. For \(0<t<1\), [biot_profile_iff_cubic](../../LeanSolid/ContinuumMechanics/Hyperelasticity/BiotPaths.lean) gives the following equivalence at **every** angular wavenumber \(\ell>0\).

\[
\text{A neutral depth profile exists}\quad\Longleftrightarrow\quad
\zeta^3+2\zeta^2-2=0.
\]

[BiotCritical](../../LeanSolid/ContinuumMechanics/Hyperelasticity/BiotCritical.lean) proves uniqueness of the positive load root and the strict bounds \(0.839286<\zeta_c<0.839287\). The two prestress paths reach this same load ratio at different compressions.

| Initial loading | Principal stretches | \(t\) | Critical axial stretch | Critical \(P/\mu_0\) |
| --- | --- | --- | --- | --- |
| Plane strain | \(x,1/x,1\) | \(x^4\) | (0.54368, 0.54369) | (3.0873, 3.0875) |
| Uniaxial stress | \(u,r,r\) with \(ur^2=1\), \(r>0\) | \(u^3\) | (0.44374, 0.44375) | (2.0566, 2.0567) |

The intervals are strict rational enclosures. The uniaxial case needs more shortening at lower compressive stress. [biot_threshold_comparison](../../LeanSolid/ContinuumMechanics/Hyperelasticity/BiotPaths.lean) also proves \(u_c^3=x_c^4\) and \(0.2955<k_c<0.2957\).

## Source coverage

### §1 and §2 · Incremental equilibrium, pp. 168–173

The paper measures positive depth into the solid. Lean uses \(y<0\) and exponential decay as \(y\to-\infty\). Reflect the depth coordinate and corresponding vector components together. A horizontal phase translation exchanges sine and cosine. In the original Lean modal files the argument `k` denotes the paper's **wavenumber** \(\ell\). In the stiffness and response files `k` denotes the paper's **decay ratio**. Paper indices 1,2,3 correspond to Lean 0,1,2.

| Equations | Verification |
| --- | --- |
| (2.1)–(2.3) | Strain and rotation are the symmetric and skew parts of the spatial displacement gradient. [biot_area_rate and biot_transport_rate](../../LeanSolid/ContinuumMechanics/Hyperelasticity/BiotArea.lean) differentiate the oriented area and frame change. [biot_transport_divergence](../../LeanSolid/ContinuumMechanics/Hyperelasticity/BiotTransport.lean) gives the two prestress terms for a twice continuously differentiable displacement with trace-free gradient. |
| (2.4)–(2.6) | [biot_plane_isotropy](../../LeanSolid/ContinuumMechanics/Hyperelasticity/BiotIncrement.lean) and [biot_free_face_corotating](../../LeanSolid/ContinuumMechanics/Hyperelasticity/BiotTransport.lean) give the constitutive and free-face conditions. The in-plane trace constraint expresses incompressibility and holds for the modal gradients. |
| (2.7) | [biot_mode_from_increment](../../LeanSolid/ContinuumMechanics/Hyperelasticity/BiotTransport.lean) identifies the normalized stress. [biot_halfSpace_twoMode_iff](../../LeanSolid/ContinuumMechanics/Hyperelasticity/Biot.lean) handles the decaying pair. The same file treats the generalized mode at the repeated root. |
| (2.8)–(2.10) | [biot_decay_ratio, biot_cubic_plane, biot_unique_load and biot_load_bounds](../../LeanSolid/ContinuumMechanics/Hyperelasticity/BiotCritical.lean) convert the stress ratio, prove equivalence to the compressed quartic and bound the root. [BiotPaths](../../LeanSolid/ContinuumMechanics/Hyperelasticity/BiotPaths.lean) removes the auxiliary stretch from the depth-profile theorem. |

### §3 · Incremental coefficients, pp. 173–177

| Equations | Verification |
| --- | --- |
| (3.1)–(3.5) | The physical parameter \(\mu_0=NkT\) enters [incompressibleNeoHookean](../../LeanSolid/Constitutive/Hyperelasticity/Incompressible.lean) as a scalar. [biot_reduced_energy](../../LeanSolid/ContinuumMechanics/Hyperelasticity/BiotIncrement.lean) eliminates the third stretch. The supplied printing of (3.5) lacks the square on the reciprocal product. Equations (3.3) and (3.4) require \(1/(\lambda_1\lambda_2)^2\). |
| (3.6)–(3.9) | [biot_reduced_deriv and biot_reduced_stresses](../../LeanSolid/ContinuumMechanics/Hyperelasticity/BiotPrincipal.lean) include an arbitrary hydrostatic shift. [biot_principal_difference](../../LeanSolid/ContinuumMechanics/Hyperelasticity/BiotIncrement.lean) applies to any pair of indices. |
| (3.10)–(3.15) | [biot_corotating_increment](../../LeanSolid/ContinuumMechanics/Hyperelasticity/BiotIncrement.lean) differentiates the Cauchy law along a gradient path with instantaneous frame spin. All three shear coefficients and the normal differences follow from the component law below. |
| (3.16)–(3.20) | [biot_plane_isotropy](../../LeanSolid/ContinuumMechanics/Hyperelasticity/BiotIncrement.lean) works for any distinct pair of principal axes. With the remaining incremental strain zero, the in-plane trace vanishes. This is the incompressible constitutive correspondence with Green discussed on p. 176. |
| (3.21)–(3.25) | [biot_plane_path](../../LeanSolid/ContinuumMechanics/Hyperelasticity/BiotPaths.lean) gives the initial stress, determinant, incremental modulus and ratio for fixed third stretch. |
| (3.26)–(3.29) | [biot_uniaxial_path](../../LeanSolid/ContinuumMechanics/Hyperelasticity/BiotPaths.lean) specializes [neoHookean_uniaxial](../../LeanSolid/Constitutive/Hyperelasticity/Incompressible.lean) to a laterally free body. |
| (3.30)–(3.33) | [biot_stress_path and biot_coaxial_shear](../../LeanSolid/ContinuumMechanics/Hyperelasticity/BiotPrincipal.lean) give the chain rule and the shear coefficient by differentiating coaxiality. [biot_isotropy_ode and biot_plane_converse](../../LeanSolid/ContinuumMechanics/Hyperelasticity/BiotConverse.lean) derive and solve the differential equation. |

In the corotating principal axes the increment is
\(s_{ij}=\mu_0(\lambda_i^2+\lambda_j^2)e_{ij}-\dot p\,\delta_{ij}\).
Each principal plane has its own modulus. At the natural state all equal \(\mu_0\).
For the Mooney observation in the footnote on p. 177, [biot_mooney_block](../../LeanSolid/ContinuumMechanics/Hyperelasticity/BiotPrincipal.lean) reduces the in-plane stress polynomial to the same law with coefficient \(2(c_1+c_2\lambda_3^2)\) and a scalar pressure shift when the third stretch is fixed. Relabel the principal axes for the other planes.

The converse concerns the **plane strain stress path**. The normal stress difference and shear coefficients must correspond to a common incremental modulus. For \(x>0\), \(x\ne1\), this forces \(xS'=2S(x^4+1)/(x^4-1)\). On each branch the quotient by \(x^2-x^{-2}\) is constant. The conditions \(S(1)=0\) and \(S'(1)=4\mu_0\) fix both constants. The conclusion \(S(x)=\mu_0(x^2-x^{-2})\) leaves energies off this path undetermined.

### §4 · Surface response and thresholds, pp. 178–181

| Equations | Verification |
| --- | --- |
| (4.1)–(4.4) | [biot_plane_path](../../LeanSolid/ContinuumMechanics/Hyperelasticity/BiotPaths.lean), [biot_compressed_root_decimal_bounds](../../LeanSolid/ContinuumMechanics/Hyperelasticity/Applications.lean) and [biot_plane_pressure_bounds](../../LeanSolid/ContinuumMechanics/Hyperelasticity/BiotCritical.lean) give the first loading path and critical values. |
| (4.5)–(4.7) | [biot_physical_load](../../LeanSolid/ContinuumMechanics/Hyperelasticity/BiotArea.lean) identifies the surface amplitudes with the two modal tractions. [biot_load_iff](../../LeanSolid/ContinuumMechanics/Hyperelasticity/BiotResponse.lean) eliminates the amplitudes. It keeps the stiffness on the displacement side so the critical case is included. |
| (4.8)–(4.9) | [biot_phi_original and biot_phi_natural](../../LeanSolid/ContinuumMechanics/Hyperelasticity/BiotRigidity.lean) remove the quotient singularity at zero prestress. [biot_load_repeated](../../LeanSolid/ContinuumMechanics/Hyperelasticity/BiotResponse.lean) independently evaluates the repeated mode. |
| (4.10), Table I | [biot_effective_modulus, biot_membrane_effect, biot_rigidity_strictMono and biot_rigidity_zero](../../LeanSolid/ContinuumMechanics/Hyperelasticity/BiotRigidity.lean) give the stiffness factor, sign of the correction, monotonicity and exact onset. [biot_table_one](../../LeanSolid/ContinuumMechanics/Hyperelasticity/BiotTable.lean) checks all nine rows. |
| (4.11)–(4.15) | [BiotPaths](../../LeanSolid/ContinuumMechanics/Hyperelasticity/BiotPaths.lean) identifies the two decay ratios. [biot_uniaxial_critical, biot_uniaxial_bounds and biot_uniaxial_pressure_bounds](../../LeanSolid/ContinuumMechanics/Hyperelasticity/BiotCritical.lean) prove uniqueness and the second set of bounds. |

For plane strain the normalized effective normal stiffness and the surface response are
\[
R(k)=\frac{\mu\varphi}{\mu_0}
=\frac{k^3+k^2+3k-1}{2k(k+1)},\qquad q_0=2\mu_0\ell R(k)V.
\]
The difference \(R-(k+1/k)/2=(k-1)/(k(k+1))\) is negative under compression and positive in tension. The material modulus divided by \(\mu_0\) is \((k+1/k)/2\), minimized at one. At criticality any deflection amplitude is compatible with zero load and no finite response satisfies a nonzero imposed amplitude in this linear problem.

[biot_distributed_load](../../LeanSolid/ContinuumMechanics/Hyperelasticity/BiotSpectrum.lean) makes the normal-load superposition on pp. 179–180 precise. A continuous integrable load with integrable Fourier transform is reconstructed pointwise. Require also integrability of its transform divided by \(|2\pi\xi|\), which controls low frequencies. The normal deflection spectrum exists away from criticality and its inverse transform equals the natural deflection divided by \(R\). Only normal response is asserted. A frequency atom at zero and a prescribed far-field translation are outside this class.

#### Reading the numerical data

The following centers have certified absolute errors below 0.0001 for the **printed input**. They are not exact equalities with the paper's rounded columns.

| Stretch | \(\mu/\mu_0\) | \(R\) |
| ---: | ---: | ---: |
| 2.00 | 2.1250 | 2.2750 |
| 1.50 | 1.3472 | 1.5182 |
| 1.20 | 1.0672 | 1.1924 |
| 1.00 | 1.0000 | 1.0000 |
| 0.90 | 1.0223 | 0.8927 |
| 0.80 | 1.1012 | 0.7583 |
| 0.70 | 1.2654 | 0.5669 |
| 0.60 | 1.5689 | 0.2617 |
| 0.543 | 1.8432 | −0.0038 |

For example, at 0.60 the printed stiffness factor is 0.28. The formula gives about 0.2617. The last row describes onset if 0.543 stands for the critical root. Literal substitution yields a small negative value. The load estimates 3.08 and 2.05 likewise represent low-precision approximations.

### Scope of the comparison

Section 1 discusses related Rayleigh and Stoneley waves and earlier studies of inhomogeneous solids. The final penetration estimate on p. 181 describes exponential attenuation over a few wavelengths. An exponential has no sharp cutoff. The paper does not solve a finite-slab boundary value problem here. The results above cover the static half-space and its incremental response. The periodic-series extension in the project notes and nonlinear post-bifurcation evolution are separate problems.

## Additional modal results

Let \(\lambda\) denote the stretch parallel to the free surface, with \(0<\lambda\leq 1\), and let \(k>0\) denote horizontal wavenumber. The half-space occupies \(y<0\). The depth profile \(f\) of the stream function decays as \(y\to-\infty\). Eliminating incremental pressure from the modal equilibrium equations gives

\[
f''''-(1+\lambda^4)k^2 f''+\lambda^4 k^4f=0.
\]

The zero incremental traction conditions at \(y=0\) become \(f''+k^2 f=0\) and \(f'''=(2+\lambda^4)k^2 f'\). A nonzero decaying profile requires strict compression and \(\lambda^4-2\lambda+1=0\). Conversely, the strict compression root gives such a profile at every positive \(k\). The root is unique in \((0,1)\) and lies in \((0.54368,0.54369)\).

| Mechanical quantity or assumption | LeanSolid representation |
| --- | --- |
| Surface-parallel stretch and horizontal wavenumber | `stretch k : ℝ` with `0 < stretch`, `stretch ≤ 1`, and `0 < k` |
| Depth profile and its derivative chain | `f f₁ f₂ f₃ f₄ : ℝ → ℝ`, with successive `HasDerivAt` hypotheses |
| Decay and free-surface conditions | `Tendsto f atBot (𝓝 0)` and the shear and normal traction equations |
| Horizontally integrable multiwavenumber perturbation | [BiotFourierProblem](../../LeanSolid/ContinuumMechanics/Hyperelasticity/BiotFourier.lean), with horizontal regularity and integrability, local control of depth derivatives, and depth decay |

## Verified implementation

- [Modal stress equilibrium](../../LeanSolid/ContinuumMechanics/Hyperelasticity/Biot.lean#L1154) connects the incremental stress and surface conditions to the criterion. [Modal necessity](../../LeanSolid/ContinuumMechanics/Hyperelasticity/Biot.lean#L948) takes an arbitrary decaying depth profile at a positive wavenumber. [Modal existence](../../LeanSolid/ContinuumMechanics/Hyperelasticity/Biot.lean#L1011) proves the converse within that class.
- [Critical stretch](../../LeanSolid/ContinuumMechanics/Hyperelasticity/Applications.lean#L51) gives the unique strictly compressed root and [rigorous decimal bounds](../../LeanSolid/ContinuumMechanics/Hyperelasticity/Applications.lean#L78).
- [Real-line Fourier decomposition and reconstruction](../../LeanSolid/ContinuumMechanics/Hyperelasticity/BiotFourier.lean#L133) is an additional LeanSolid result for the reduced stream-function equations. It derives modal equations from the physical-space bulk and boundary equations and recovers the original field pointwise. [Criticality for nonzero localized perturbations](../../LeanSolid/ContinuumMechanics/Hyperelasticity/BiotFourier.lean#L217) gives the same necessary stretch criterion.

```lean
import LeanSolid.ContinuumMechanics

#check LeanSolid.ContinuumMechanics.Hyperelasticity.biot_corotating_increment
#check LeanSolid.ContinuumMechanics.Hyperelasticity.biot_plane_converse
#check LeanSolid.ContinuumMechanics.Hyperelasticity.biot_profile_iff_cubic
#check LeanSolid.ContinuumMechanics.Hyperelasticity.biot_threshold_comparison
#check LeanSolid.ContinuumMechanics.Hyperelasticity.biot_distributed_load

#check LeanSolid.ContinuumMechanics.Hyperelasticity.biot_quartic_of_positiveWavenumber_profile
#check LeanSolid.ContinuumMechanics.Hyperelasticity.biot_exists_profile_of_quartic_positiveWavenumber
#check LeanSolid.ContinuumMechanics.Hyperelasticity.BiotFourierProblem.decompose
```
