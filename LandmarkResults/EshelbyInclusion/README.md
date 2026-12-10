# Eshelby's Ellipsoidal Inclusion Problem

<!-- metrics-paper: core-complete -->

**Field:** Micromechanics

**Brief description:** A three-dimensional ellipsoidal inclusion with uniform symmetric eigenstrain has uniform interior strain in an infinite homogeneous isotropic elastic solid.

**Primary reference.** J. D. Eshelby, *The determination of the elastic field of an ellipsoidal inclusion, and related problems*, *Proceedings of the Royal Society of London. Series A*, 241(1226), 376–396 (1957). The result associated with this entry is the uniform interior strain induced by a homogeneous transformation strain in an ellipsoidal inclusion. [Original paper](https://doi.org/10.1098/rspa.1957.0133)

## From the classical statement to Lean

LeanSolid verifies a circular plane-strain counterpart of Eshelby's uniformity result. The inclusion and the infinite matrix share Lamé moduli \(\lambda,\mu\). A uniform in-plane eigenstrain \(\alpha I_2\) is prescribed in the inclusion, with zero axial eigenstrain. For a disk of radius \(R\), take radial displacements \(u_{\mathrm{in}}(r)=Ar\) and \(u_{\mathrm{out}}(r)=B/r\). Matching displacement and radial traction at \(r=R\) gives

\[
AR=B/R,\qquad
2(\lambda+\mu)(A-\alpha)=-2\mu B/R^2.
\]

For \(R>0\) and \(\lambda+2\mu\ne0\), the unique pair of matching amplitudes is

\[
A=\frac{\lambda+\mu}{\lambda+2\mu}\alpha,\qquad B=AR^2.
\]

The radial and hoop components of total interior strain are both \(A\), obtained from \(u_{\mathrm{in}}'(r)\) and \(u_{\mathrm{in}}(r)/r\).

| Mechanical quantity or assumption | LeanSolid representation |
| --- | --- |
| Common isotropic Lamé moduli and in-plane eigenstrain amplitude | `lam mu α : ℝ` |
| Positive radius and nondegenerate amplitude denominator | `0 < R`, `lam + 2 * mu ≠ 0` |
| Interior and exterior radial amplitudes | `A B : ℝ` |
| Displacement and radial traction continuity | [`IsMatched lam mu α R A B`](../../LeanSolid/Plane/Eshelby/Definitions.lean#L15) |
| Interior total strain amplitude | [`amplitude lam mu α`](../../LeanSolid/Plane/Eshelby/Definitions.lean#L12) |

## Verified implementation

- [`matched_iff`](../../LeanSolid/Plane/Eshelby/Corollaries.lean#L18) gives the amplitude formulas, and [`circular_dilatation`](../../LeanSolid/Plane/Eshelby/Corollaries.lean#L90) proves existence and uniqueness of the matching pair.
- [`interior_strain`](../../LeanSolid/Plane/Eshelby/Corollaries.lean#L46) proves that both total normal strains equal \(A\) at nonzero radius. [`interior_stress_equilibrium`](../../LeanSolid/Plane/Eshelby/Corollaries.lean#L54) verifies constant interior stress and radial equilibrium.
- [`circular_interface`](../../LeanSolid/Plane/Eshelby/Corollaries.lean#L100) checks displacement and constitutive radial traction at the interface. [`exterior_equilibrium`](../../LeanSolid/Plane/Eshelby/Corollaries.lean#L69) and [`exterior_far_field`](../../LeanSolid/Plane/Eshelby/Corollaries.lean#L77) verify equilibrium and decay of the exterior branch.

The proof verifies the radial formulas away from the axis and gives uniqueness within the two-amplitude radial ansatz. The full three-dimensional ellipsoidal result and uniqueness among general displacement fields are outside the scope of these declarations.

```lean
import LeanSolid

#check LeanSolid.Plane.Eshelby.circular_dilatation
#check LeanSolid.Plane.Eshelby.interior_strain
#print axioms LeanSolid.Plane.Eshelby.circular_dilatation
#print axioms LeanSolid.Plane.Eshelby.interior_strain
```

Verified locally with Lean 4.36.0. The axiom reports list `propext`, `Classical.choice`, and `Quot.sound`.

## Three-dimensional homogeneous inclusion

The three-dimensional spherical benchmark uses the branches `A r` and `B / r²` and the positive shear and bulk moduli of the homogeneous isotropic solid. `spherical_dilatation` gives unique radial matching amplitudes and `spherical_interface` verifies displacement and constitutive traction continuity. The strain, stress and far-field identities are in [SphericalInclusion.lean](../../LeanSolid/Elastostatics/SphericalInclusion.lean).

The theorem uniformInterior in RadialInversion.lean proves [`UniformInteriorTheorem`](../../LeanSolid/Elastostatics/Eshelby/WeakInclusion.lean). It uses the existing whole-space Sobolev displacement-gradient graph, a constant symmetric transformation strain on the ellipsoid, and homogeneous Lamé stiffness. The weak equilibrium tests the stress `C (ε(u) - 1_E ε*)` against the symmetric gradients of admissible displacements. Its conclusion includes uniqueness and identifies the strain of the classical interior representative with the angular tensor integral evaluated on `ε*`.

The proof separates the integral representation and its interior identity from the mechanical consequences. The angular tensor is defined as a linear map in [AngularTensor.lean](../../LeanSolid/Elastostatics/Eshelby/AngularTensor.lean). The displacement candidate averages the inverse acoustic matrix applied to the polarization traction, multiplied by the derivative profile of the normalized ball's plane section. [`strainField_angularEigenstrain`](../../LeanSolid/Elastostatics/Eshelby/AngularDisplacement.lean) identifies the pointwise strain of this candidate with the angular integral throughout the open ellipsoid. See [Parnell, §5 and appendices](https://arxiv.org/abs/1507.07165).

[`angularEshelby_apply_eq_semiaxis`](../../LeanSolid/Elastostatics/Eshelby/AngularMoments.lean) evaluates the same map componentwise through one-dimensional semiaxis integrals. In principal coordinates with positive semiaxes \(a_i\), the denominators use \(\Delta(s)=\prod_i\sqrt{a_i^2+s}\). The proof reduces the angular kernel to second and fourth direction moments, introduces a Laplace parameter for each reciprocal power, and evaluates the Gaussian volume integrals as products of one-dimensional Gaussian moments. The result applies when semiaxes coincide as well as when all are distinct.

For the whole-space step, [AffineVolume.lean](../../LeanSolid/Elastostatics/Eshelby/AffineVolume.lean) gives the ball-to-ellipsoid change of variables, and [FourierSlice.lean](../../LeanSolid/Elastostatics/Eshelby/FourierSlice.lean) reduces directional integrals in the ellipsoid to the parabolic disk-area density of the unit ball. In the Fourier calculation, the inverse acoustic matrix has degree `-2` in frequency, the polarization traction has degree `1`, and the three-dimensional radial volume element provides a factor of degree `2`. Radial inversion therefore acts by one derivative on the section area. The section area vanishes at both endpoints, so its first weak derivative is the truncated linear profile without endpoint terms. The global weak gradient is constructed spectrally, including across the interface.

With the Fourier convention `exp(-2π i ξ·x)`, write `τ = C ε*`, `χ = 1_E`, and `A(ξ) = μ |ξ|² I + (λ + μ) ξ ⊗ ξ`. The Fourier solution is `û(ξ) = -i/(2π) A(ξ)⁻¹ (τ ξ) χ̂(ξ)` for `ξ ≠ 0`. Its first derivatives have bounded multipliers on `χ̂`; for the displacement itself [FourierEstimates.lean](../../LeanSolid/Elastostatics/Eshelby/FourierEstimates.lean) proves local square integrability of `|ξ|⁻¹` in three dimensions and the multiplier estimate for bounded square-integrable spectra. The spherical volume change of variables uses the same angular convention as the tensor integral.

[`integral_spherical_interval`](../../LeanSolid/Elastostatics/Eshelby/SphericalVolume.lean) gives the three-dimensional change of variables in the angular convention used by the Eshelby integral. [FourierSpectrum.lean](../../LeanSolid/Elastostatics/Eshelby/FourierSpectrum.lean) proves square integrability of the displacement and derivative spectra, and [FourierWeakDerivative.lean](../../LeanSolid/Elastostatics/Eshelby/FourierWeakDerivative.lean) identifies their inverse transforms as distributional derivative pairs. [FourierGraph.lean](../../LeanSolid/Elastostatics/Eshelby/FourierGraph.lean) constructs smooth compactly supported spectral approximations whose errors in the displacement and all coordinate multipliers tend to zero together. [RealFourierGraph.lean](../../LeanSolid/Elastostatics/Eshelby/RealFourierGraph.lean) transfers these errors by Plancherel and uses spatial Schwartz approximation to place the real displacement and gradient in the whole-space Sobolev graph. [FourierStress.lean](../../LeanSolid/Elastostatics/Eshelby/FourierStress.lean) proves that the corresponding stress spectrum is square-integrable and that its inverse has zero row divergence in distributions. [FourierEquilibrium.lean](../../LeanSolid/Elastostatics/Eshelby/FourierEquilibrium.lean) proves that the explicit Fourier displacement satisfies the real whole-space Sobolev weak formulation for the ellipsoid indicator. The Korn identity and injectivity of the whole-space weak gradient give uniqueness. RadialInversion.lean identifies the Fourier displacement with the angular displacement in the interior. Gaussian regularization gives absolutely convergent spherical integration. Dominated convergence removes the cutoff in the angular formula, and Plancherel convergence identifies the limit almost everywhere with the Sobolev displacement.

## Correspondence with Eshelby (1957)

[BoundaryDisplacement.lean](../../LeanSolid/Elastostatics/Eshelby/BoundaryDisplacement.lean) proves continuity of the angular displacement at every point of the ellipsoid surface. Its limit from the matrix is the affine interior displacement evaluated on the surface.

[ExteriorGradient.lean](../../LeanSolid/Elastostatics/Eshelby/ExteriorGradient.lean) computes the exterior limits of the displacement gradient, strain and stress at every surface point. The gradient is the interior affine gradient plus a rank-one correction in the normal direction. The correction comes from the moving endpoints of the polar integral. `exteriorBoundaryGradient_traction` verifies traction matching against the homogeneous interior elastic stress.

[FarField.lean](../../LeanSolid/Elastostatics/Eshelby/FarField.lean) is available through `import LeanSolid`. `tendsto_sq_mul_angularDisplacement_ray_eq_integral` proves that the displacement along each normalized ray, multiplied by the squared ray parameter, converges to an equatorial circle integral divided by \(6\pi\). The integrand is the differential of the acoustic response applied to the ray axis. Its package-root axiom audit reports only `propext`, `Classical.choice`, and `Quot.sound`. The circle integral is evaluated in Kelvin form below.

[KelvinKernel.lean](../../LeanSolid/Elastostatics/Eshelby/KelvinKernel.lean) defines the Cartesian isotropic Kelvin kernel and verifies its directional derivative at each nonzero separation. `integral_inverseAcoustic_orthonormalEquator` evaluates the inverse acoustic symbol integrated around a physical unit equator as \(8\pi^2\) times the Kelvin kernel at its unit normal. The proof uses the full-circle second moments and the orthonormal basis completeness relation. `integral_inverseAcoustic_polarEquator` expresses the result in the same polar-angle convention as the Eshelby displacement integral. The semiaxis change of variables is given below.

[EquatorScaling.lean](../../LeanSolid/Elastostatics/Eshelby/EquatorScaling.lean) proves that reciprocal semiaxis scaling sends directions orthogonal to the normalized observation axis to directions orthogonal to the physical observation axis. `exists_equatorScaling_equiv` constructs the induced planar equivalence, and `abs_det_equatorScaling` computes its absolute determinant through the scaled cross product and semiaxis product. `integral_inverseAcoustic_scaledEquator_eq_kelvin` evaluates the normalized ellipsoid's inverse acoustic circle integral as the Kelvin kernel at the physical observation vector times the semiaxis product and \(8\pi^2\). The area factor and the unit normal's scaling cancel by the degree-minus-one homogeneity of the Kelvin kernel.

[MovingEquator.lean](../../LeanSolid/Elastostatics/Eshelby/MovingEquator.lean) transports the original equator using two reflections. `hasDerivAt_equatorTransport_observationNormal` gives the first-order change of a tangent vector \(z\) as \(-\langle v,z\rangle u\) along the normalized line through the unit observation vector \(u\) with velocity \(v\). `hasDerivAt_radialWeighted_equatorIntegral` differentiates the integral of a smooth response over the moving equator, weighted by the inverse observation radius. Its two terms account for the change in radius and the transport of the tangent directions.

[KelvinFarField.lean](../../LeanSolid/Elastostatics/Eshelby/KelvinFarField.lean) identifies the radius-weighted inverse acoustic integral over the moving equator with the Kelvin kernel along the physical observation line. `hasDerivAt_kelvin_eq_scaledEquator` transfers the integral derivative to that Kelvin expression. `integral_fderiv_acousticPolarization_eq_kelvinPartial` identifies each polarized component's azimuth integral with the negative Cartesian Kelvin derivative times the semiaxis product and \(8\pi^2\). `tendsto_sq_mul_angularDisplacement_ray_eq_kelvin` contracts the components with the polarization stress and proves the leading displacement term along every ellipsoidal ray, with coefficient minus the ellipsoid volume times the Kelvin derivative contraction. `kelvinPartial_eq` gives the evaluated Cartesian derivative.

[PlanarGaussian.lean](../../LeanSolid/Elastostatics/Eshelby/PlanarGaussian.lean) proves the planar angular change of variables through a Gaussian volume integral. The radial integration cancels the directional quadratic coefficient, leaving the absolute determinant of the linear coordinate change as a constant factor between the two angular integrals. `angularIntegral_homogeneous_negTwo` applies the formula to measurable functions homogeneous of degree minus two whose product with squared radius is bounded, matching the degree of the inverse acoustic symbol.

`angularIntegral_inverseAcoustic_linearEquiv` in `KelvinKernel.lean` specializes the planar change of variables to every inverse acoustic component in orthonormal physical plane coordinates, using the same azimuth interval from \(0\) to \(2\pi\) as the displacement. `norm_dot_mul_inverseAcoustic_le` gives the uniform bound used for Gaussian integrability. `integral_inverseAcoustic_equatorEmbedding_linearEquiv` combines the determinant factor with the Kelvin value for arbitrary invertible linear coordinates on the physical equator.

`backgroundStressPotential_eq` in [StoredEnergy.lean](../../LeanSolid/Elastostatics/Eshelby/StoredEnergy.lean) proves that the renormalized potential in a prescribed nonuniform background is the isolated inclusion energy minus the volume integral of the background stress paired with the transformation strain. The compatible strain work is subtracted pointwise, leaving only an integrability condition on the local pairing. `remoteStressPotential_eq` recovers the uniform-background formula.

The section numbers and equation numbers below refer to the [original paper](https://doi.org/10.1098/rspa.1957.0133). The [scan transcript](https://www.scribd.com/document/441823706/Eshelby-1957-pdf) also shows the eight applications listed in §1.

| Section | Verified Lean correspondence | Remaining coverage |
| --- | --- | --- |
| §1, problems and applications | `UniformInteriorTheorem` states the transformation problem. `inhomogeneousInclusion` and `inhomogeneousInclusion_of_remoteStress` state the two-phase problem. The whole-space angular displacement, leading homogeneous far-field term, homogeneous interface limits, and the renormalized interaction energy with a prescribed background field are verified for the homogeneous ellipsoid. | Dilute effective moduli (viii) and the remaining applications below. |
| §2, general inclusion | `fourierEigenstrainDisplacement_equilibrium` proves equilibrium for the ellipsoid indicator with the eigenstrain load represented weakly. `tendsto_strainField_exterior_boundary` and `tendsto_stress_exterior_boundary` give the ellipsoidal interface traces of (2.13). `wholeSpaceStoredEnergy_fourier` gives the ellipsoidal case of (2.21). `backgroundStressPotential_eq` gives the ellipsoidal nonuniform background coupling under the prescribed-stress renormalization of (2.23). `tendsto_sq_mul_angularDisplacement_ray_eq_kelvin` gives the ellipsoidal leading displacement term of (2.18). | General-region Kelvin integral, jumps and far field, and the boundary-work formulation in (2.22)–(2.23). |
| §3, ellipsoidal inclusion | `uniformInterior` gives the uniform constrained strain in (3.6) and uniqueness of the weak solution. `angularEshelby_apply_eq_semiaxis` computes the same map through one-dimensional semiaxis integrals, corresponding to (3.7)–(3.8). `eigenstrainStress_fourierInterior_ae` gives uniform interior stress. `angularDisplacement_ae_eq_fourierEigenstrainDisplacement_wholeSpace` identifies the angular displacement with the weak solution throughout the matrix and inclusion almost everywhere. `tendsto_displacementGradient_exterior_boundary` gives the exterior gradient including its jump. | The paper’s individual coefficient identities and limiting cases. |
| §4, ellipsoidal inhomogeneity | `inhomogeneousInclusion` and `inhomogeneousInclusion_of_remoteStress` solve the equivalent strain matching problem under positive shear and bulk moduli in both phases. `inhomogeneousInteractionEnergy_fourier` gives the uniform remote stress interaction energy, with the factor of one half multiplying the pairing of remote stress and equivalent eigenstrain. | Cavity and rigid limits, energy under prescribed displacement, and dilute increments. |
| §5, applications | Spherical and plane circular pure dilatation provide verified benchmarks for the interior and interface formulas. | Spheroidal shear accommodation, cavity and crack applications, stress concentration, and the viscous-flow analogy. |

`tests/imports/Eshelby.lean` imports the package root and audits the spherical benchmark, uniform interior strain, semiaxis formula, stress and energy corollaries, both inhomogeneous inclusion theorems, and the Kelvin far-field coefficient. Their transitive axiom dependencies are `propext`, `Classical.choice`, and `Quot.sound`.
