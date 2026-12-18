# Noether's First and Second Theorems

<!-- metrics-paper: complete -->

**Field:** Analytical mechanics

**Brief description:** Proves both Noether theorems, regular converses, relative invariance and the Hilbert criterion for improper energy laws.

**Primary reference.** Emmy Noether, *Invariante Variationsprobleme*, Nachrichten von der Königlichen Gesellschaft der Wissenschaften zu Göttingen, Mathematisch-physikalische Klasse (1918), pp. 235–257. [German facsimile and transcription](https://de.wikisource.org/wiki/Index:InvarianteVariationsprobleme.djvu) · [English translation by M. A. Tavel](https://arxiv.org/abs/physics/0503066)

**Formalization status.** Complete for the mathematical results of §§1–6 under the smoothness, regularity, boundary and integration hypotheses specified below. The scope is smooth Cartesian variational problems of arbitrary finite jet order. The historical discussion and open classification questions are distinguished from the proved statements.

## From the classical statement to Lean

For a finite-dimensional Lagrangian $L(q,v)$, let $ξ(t)$ be the generator of a fixed-time variation and let $dξ/dt$ be its velocity variation. If the first variation of $L$ vanishes and the motion satisfies the unforced Euler–Lagrange equations, the charge $J = ∂_v L · ξ$ is constant.

| Mechanical quantity or assumption | LeanSolid representation |
| --- | --- |
| Configuration and velocity | `motion.position`, `motion.velocity` |
| Conjugate momentum | `conjugateMomentum L q v` |
| Generator and its time derivative | `generator`, `rate`, related by `HasDerivAt` |
| Unforced equations | `IsEulerLagrange L motion 0 t` |
| Conserved charge | `noetherCharge L motion generator` |

## Verified implementation

- [`hasDerivAt_noetherCharge`](../../LeanSolid/AnalyticalMechanics/Noether.lean) identifies the charge derivative with the first variation.
- [`noetherCharge_const_of_infinitesimal_invariance`](../../LeanSolid/AnalyticalMechanics/Noether.lean) proves constancy when the first variation vanishes.
- [`noetherCharge_const_of_invariant_lift`](../../LeanSolid/AnalyticalMechanics/Noether.lean) derives the first variation by the chain rule from exact fixed-time invariance. The lifted velocity is the time derivative of the varied position.
- [`noetherCharge_const_of_time_boundary_variation`](../../LeanSolid/AnalyticalMechanics/Noether.lean) allows a time transformation and invariance up to a total time derivative. It proves conservation of $p\cdot ξ-Eτ-B$, where $τ$ generates the time shift and $B$ is the infinitesimal boundary term.
- [`lagrangianEnergy_const`](../../LeanSolid/AnalyticalMechanics/Noether.lean) proves energy conservation for an autonomous Lagrangian, the case of time translation.
- [`cyclic_conjugateMomentum_const`](../../LeanSolid/AnalyticalMechanics/Noether.lean) derives conservation of one component of conjugate momentum from translation invariance in a cyclic coordinate.

## Coverage of the paper

The conservation proof works for finite-dimensional autonomous mechanics. The time-transformation theorem uses a local identity of transformed densities near the identity parameter. It divides the varied trajectory's time derivative by the time Jacobian to obtain the transformed velocity. The formulation supplies compatibility of the mixed derivatives as hypotheses. That mechanics interface uses local density invariance. The Cartesian field module below derives the density identity from action-level invariance and supports explicit dependence on the independent coordinates.

[The multidimensional first-order identity](../../LeanSolid/Noether.lean) is available with `import LeanSolid.Noether`. It allows the coordinate dimension and field dimension to differ and uses a density depending on position, field value, and gradient. The [first-variation module](../../LeanSolid/Math/FirstVariation.lean) computes the density variation by the chain rule. If the local invariance equation holds, the divergence of the current equals the pairing of the Euler–Lagrange expression with the negative fixed-coordinate field variation. The equation holds before imposing the equations of motion and yields a conserved current on solutions. The [continuum compatibility module](../../LeanSolid/ContinuumMechanics/Noether.lean) specializes the same proof to fields with matching coordinate and field dimensions. In this multidimensional first-order result, local invariance is a hypothesis.

## Forward theorems and scope

Import `LeanSolid.Noether.Forward` for both theorems. Core coverage refers to the forward implications of §§1–2 in smooth Cartesian spaces. Exact invariance on every moving closed ball is a hypothesis. The identities hold before imposing the Euler–Lagrange equations.

| Paper | Verified statement |
| --- | --- |
| §1 and (1)–(6) | Finite arrays encode derivatives of any finite order. Repeated integration by parts gives the Euler term and an explicit boundary current. |
| §2, (7)–(12) | The graph construction yields the transformed field near the identity, the fixed-coordinate rate and the local current identity from moving-domain action invariance. |
| (13), first theorem | `exists_family_noether_currents_of_graph_orbits` supplies currents for a basis modulo directions preserving every graph in the chosen family. [Independence](../../LeanSolid/Noether/Independence.lean) proves linear independence of the resulting rows against formal Euler inputs. A zero characteristic leaves only a divergence-free transport contribution. Point generators can be detected on all smooth graphs when the field has a component. This count concerns multipliers. It does not imply functional independence of evaluated charges. |
| (14)–(16), second theorem | [Generators](../../LeanSolid/Noether/Generators.lean) allows smooth coordinate and field paths nonlinear in the path parameter. Their rates are supplied as linear differential operators on finitely many arbitrary smooth compactly supported functions. The fixed-coordinate operator is the value rate minus the field derivative applied to the coordinate rate. [Second](../../LeanSolid/Noether/Second.lean) integrates the compact current, transfers derivatives to the coefficients and localizes each test independently. Each adjoint row annihilates the Euler expressions pointwise. |

The identities require no independence assumption. For the count, `EffectiveGauge` requires a trivial kernel on compact test tuples. Under this sufficient condition, smooth linear relations between the rows on **all** smooth virtual Euler inputs have zero coefficients. Any differential relation in the tested adjoint class is itself the zero operator. These statements concern operators before substituting the actual Euler expressions.

[Curve](../../LeanSolid/Noether/Curve.lean) checks the reparametrization example by change of variables and positive homogeneity. The Euler vector pairs to zero with the tangent for every smooth curve. Global smoothness at zero velocity restricts this example and excludes the usual singular length density.

```lean
import LeanSolid.Noether.Forward

#check LeanSolid.Noether.independent_noether_rows
#check LeanSolid.Noether.second_noether_of_graph_action
#check LeanSolid.Noether.second_noether_with_independent_rows
#check LeanSolid.Noether.gaugeAdjoint_no_differential_relation
#check LeanSolid.Noether.weierstrass_noether_identity
```

## Phase 2 · Finite-parameter converse (§3)

[Converse.lean](../../LeanSolid/Noether/Converse.lean) starts with an off-shell identity $E(L)\cdot v=-\mathrm{Div}\,J$. Write $B$ for the boundary current obtained by transferring the field derivatives in the first variation.

1. **Local converse.** For every smooth characteristic $v$, the variation of the density at fixed coordinates is $\mathrm{Div}\,B-\mathrm{Div}\,J$. This calculation permits arbitrary finite derivative slots. It applies to a derivative-dependent characteristic once evaluated on a smooth field.
2. **Coordinate correction.** The transport velocity must satisfy $L\xi=J-B$ for this choice of flux. The pointwise criterion at a zero of $L$ is $J=B$ there. This criterion does not guarantee a smooth quotient. For a nowhere-zero density, `converse_transport` constructs a smooth velocity and proves cancellation of the infinitesimal density and transport terms. This is an infinitesimal result.
3. **Finite transformation.** Along a smooth vertical path the density change is the parameter integral of the divergence difference. For a concrete integrable class, `ShearSystem` starts with point generators $R_p(x,z)$ linear in a finite parameter vector $p$. At fixed $x$ require $D_zR_p(x,w)R_q(x,z)=0$ for all field values $w,z$ and parameters $p,q$. This sufficient condition includes translations and shears depending on unchanged components. It ensures the rates stay constant along each generated line. Lean constructs the global flow $z+t R_p(x,z)$, proves its differential equation, additive composition and inverse. There is no assumption of a pre-existing group. Dependent parameters can act trivially.
4. **Action.** For a generator direction the divergence relation must hold on every smooth field. On each compact region the finite action difference equals the spatial integral of the accumulated divergence difference. For the canonical current $J=B$, the action is strictly invariant, including through zeros of the density. A general current leaves a boundary term. The proof uses volume integrals and needs no regularity of the boundary.
5. **Example.** `derivative_only_translation` derives the off-shell law and finite invariance under independent constant shifts of all field components for any smooth density with only positive-order field slots. Explicit spatial dependence is allowed.

```lean
import LeanSolid.Noether.Converse

#check LeanSolid.Noether.converse_transport
#check LeanSolid.Noether.converse_along_path
#check LeanSolid.Noether.ShearSystem.action_change
#check LeanSolid.Noether.ShearSystem.action_invariant
#check LeanSolid.Noether.derivative_only_translation
```

## Phase 2B · Moving coordinates and local symmetry groups (§3)

Import [LeanSolid.Noether.Inverse](../../LeanSolid/Noether/Inverse.lean) for both converses. The [import test](../../tests/imports/NoetherInverse.lean) lists the public results.

- [SmoothFlow](../../LeanSolid/Noether/SmoothFlow.lean) proves joint smoothness near time zero for a smooth autonomous vector field on a real Banach space. Local uniqueness gives composition and reversal on the common time domain. Global completeness of the vector field is unnecessary.
- [Transport](../../LeanSolid/Noether/Transport.lean) proves `moving_converse` from (13) along a smooth family of fields with compatible coordinate increments. The transport flux must cancel the boundary term at each intermediate time. The finite integral uses a compact reference region and injective, orientation-preserving endpoint maps. Dividing by a vanishing density need not produce a smooth velocity.
- [Reconstruction](../../LeanSolid/Noether/Reconstruction.lean) derives the infinitesimal symmetry condition from variation data and separating measurements. [Regular](../../LeanSolid/Noether/Regular.lean) solves the nonlinear residual equation in a faithful ambient transformation chart with smooth local operations. The generators must exhaust the linearized kernel, admit a continuous decoder and the residual derivative must have a continuous right inverse. The inverse function theorem yields the symmetry family, its local product and inverse. [Subgroups](../../LeanSolid/Noether/Subgroups.lean) integrates its directions. [AffineChart](../../LeanSolid/Noether/AffineChart.lean) exhibits noncommuting transformations.
- [Jets](../../LeanSolid/Noether/Jets.lean) shows why the point-flow proof cannot simply be applied to all derivative-dependent characteristics. For translation generated by the field derivative, even identical infinite jets at one point can give different finite values. Smoothness alone cannot justify summing a formal Taylor series.

## Phase 3 · Arbitrary functions and mixed transformations (§4)

| Paper step | Verified statement and hypotheses |
| --- | --- |
| (14)–(16) | [GaugeConverse](../../LeanSolid/Noether/GaugeConverse.lean) reverses the adjoint calculation with its boundary current. [Mixed](../../LeanSolid/Noether/Mixed.lean) proves strict invariance along compatible paths with compactly supported tests inside the integration region. [GaugeAction](../../LeanSolid/Noether/GaugeAction.lean) realizes the additive field-independent case and restricts parameter slots to graphs. |
| Time-dependent generators | [Control](../../LeanSolid/Noether/Control.lean) integrates smooth controls using an extra clock coordinate. Reversible local steps generate finite words preserving a first integral. The regular chart construction above also applies to Banach parameter spaces. It requires verification of the chart hypotheses for each application and gives no unrestricted integration theorem for Fréchet pseudogroups. |
| (18)–(19) | [InducedODE](../../LeanSolid/Noether/InducedODE.lean) constructs the induced parameter by local inversion of the straight coordinate displacement and solves the coupled equations near each initial point. Coefficients may depend smoothly on coordinates and field values. [InducedFlow](../../LeanSolid/Noether/InducedFlow.lean) bounds jet order on regular slices. Sharpness requires that a highest-order change affect velocity. [InducedGroup](../../LeanSolid/Noether/InducedGroup.lean) gives composition and inversion for faithful projected lifts. |
| Counts and mixed groups | [JetCount](../../LeanSolid/Noether/JetCount.lean) compares dimensions of formal jet truncations in positive base dimension under two-sided finite-order linearized changes. Counting the extra constants requires preservation of the pure function subgroup. [Combination](../../LeanSolid/Noether/Combination.lean) proves the equivalence of the combined current law and the two separate relations, with transported action invariance under flux balance. |
| Boundary terms | [Boundary](../../LeanSolid/Noether/Boundary.lean) proves equality of Euler expressions for densities differing by the divergence of a germ-local flux, allowing different derivative orders. |

## §5 · Relative invariance

[Relative](../../LeanSolid/Noether/Relative.lean) handles smooth projectable point transformations. The base map $A$ is a smooth Cartesian equivalence with smooth inverse. The fibre map $B(x,u)$ may be nonlinear but uses no derivatives. The volume weight is $J(x)=|\det DA(x)|$. For the transformed graph $v(Ax)=B(x,u(x))$, `relative_euler` proves

$$
E(u)(x) \cdot z = J(x) E(v)(Ax) \cdot D_u B(x,u(x))z .
$$

The proof differentiates the action on each compact region and its image along the corresponding nonlinear paths. It transfers compact support, changes variables in the first variation and localizes scalar tests. The final vector $z$ is unrestricted. A field-dependent base or a derivative-dependent fibre would introduce additional variation terms.

| Source step | Verified result |
| --- | --- |
| (20) | [conjugate_characteristic](../../LeanSolid/Noether/Covariance.lean) differentiates the transformed path at the image point. Subtracting the tangent to the image graph leaves the vertical derivative acting on the original characteristic. |
| (12)–(16) under conjugation | `relative_divergences` transports the divergences of the two currents and proves their difference has zero divergence. [relative_gauge and relative_adjoint_iff](../../LeanSolid/Noether/HilbertExamples.lean) allow different parameter tuples related through their characteristics and separate the weighted adjoint term from the boundary divergence. |
| First integrals | `relative_first_integrals` transfers constancy to the connected open image interval given a nonzero coordinate derivative and an invertible linear parameter change. The constants can change. `intercept_example` checks footnote 24 for the free-particle equation and its intercept integral. |

## §6 · Hilbert's assertion

A finite characteristic is **improper** relative to a differential family if its pairing with arbitrary smooth formal Euler inputs is the weighted sum of the adjoint rows plus a divergence of a smooth support-preserving current. Testing before substituting the actual Euler expressions prevents accidental equalities on solutions from determining a subgroup. The same parameter must work across configurations.

| Source step | Verified result |
| --- | --- |
| Specialization and null currents | [improper_iff_specialization](../../LeanSolid/Noether/Hilbert.lean) proves this operator criterion in both directions by integration by parts and localization. `improper_current` substitutes the actual Euler expressions satisfying (16). The current then differs from an explicit linear differential expression in them by a current with identically zero divergence. |
| Construct the arbitrary-function direction | [lift_improper_current](../../LeanSolid/Noether/CurrentLift.lean) starts with a current linear in derivatives of the Euler field, modulo a divergence-free remainder. Localizing a constant parameter and transferring derivatives gives a new characteristic and its divergence law. `currentLift_const` recovers the finite direction. |
| Generate a containing group | [complete_steps, generate_symmetries and containing_group](../../LeanSolid/Noether/Generated.lean) use uniqueness of individual complete trajectories to prove the group law and inversion. A vanishing action derivative along these directions yields invariance of the generated group, including products and inverses. An injective characteristic readout identifies the specified finite steps with the specialized flows. Global existence for each vector field and the first-variation condition are hypotheses. A divergence law requires suitable boundary or transport conditions to give that condition. |
| Both implications | `hilbert_subgroup` handles a given effective arbitrary-function symmetry with realizable directions and an exhaustive tangent description at the identity. Differentiating curves in the subgroup recovers the specializing functions. The finite group is generated by its small flow steps. Disconnected extensions and singular groups without this tangent property are outside the statement. [hilbert_translations](../../LeanSolid/Noether/HilbertExamples.lean) proves the additive case directly on field space without a Banach chart. |
| Displacements | `hilbert_energy` derives the negative spatial partial derivative by differentiating the translated field at fixed coordinates. The subgroup criterion then applies to all energy components. Reversing the sign convention also reverses the current. |
| Logarithmic example | [Logarithmic](../../LeanSolid/Noether/Logarithmic.lean) verifies the logarithmic cocycle, infinitesimal generator, transformed slopes and finite action by change of variables with positive Jacobian. The classification normalizes the first and second coordinate jets for two fields of unequal slopes. The quotient example includes all four density derivatives and the improper energy identity up to an arbitrary additive constant. The paper leaves classification of all groups containing translations open. |

Import [LeanSolid.Noether.Generated](../../LeanSolid/Noether/Generated.lean) for the full chain. The [public import test](../../tests/imports/NoetherHilbert.lean) checks the results of both sections. Source crosswalk follows [Noether 1918, §§5–6, Tavel translation](https://arxiv.org/pdf/physics/0503066#page=10).


## Moving-domain action

[ActionInvariance.lean](../../LeanSolid/Noether/ActionInvariance.lean) formalizes the fixed-coordinate field rate in equation (9) and the route from invariant actions on moving closed balls to equation (11). It pulls each action back to the fixed ball using the positive Jacobian, differentiates under the integral, and localizes the resulting integral equality. The moving-domain theorem takes the coordinate and Jacobian rates as hypotheses, and a separate lemma proves the Jacobian rate for the affine-in-parameter map $x\mapsto x+\varepsilon\xi(x)$. Given the fixed-coordinate density rate in first-variation form, the first-order bridge gives the Noether current identity.

## Parameter rates of field derivatives

[ParametricField.lean](../../LeanSolid/Math/ParametricField.lean) proves that the parameter derivative commutes with every finite ordered spatial derivative for a jointly smooth field family. Along a moving coordinate path it also proves the transport contribution to the rate of each derivative slot, in the form of [Olver's prolongation formula (3.21)](https://www-users.cse.umn.edu/~olver/sm_/j.pdf#page=9). This result applies to fields already represented in the transformed coordinates. The local construction from a smooth coordinate family is given below. The first-order density calculation now derives the gradient rate from the field rate, and the higher-order density rule computes the contribution from each derivative slot. The proof extends LeanSolid's existing mixed-partial argument, adapted from lean-mechanics, and calls Mathlib's symmetry of the second Fréchet derivative. This step uses Olver's formula as a mathematical reference and the existing LeanSolid and Mathlib code as proof dependencies.

## Higher-order local identity

[HigherVariation.lean](../../LeanSolid/Math/HigherVariation.lean) defines the boundary current for ordered partial derivatives and proves the pointwise decomposition underlying equation (6) for a finite array of jet slots. The public Noether module uses it to derive the higher-order current identity from local invariance. It also proves the local algebraic step of the second theorem's converse, turning an identity among adjoint coefficients into a divergence for each scalar parameter.

[TransformedField.lean](../../LeanSolid/Noether/TransformedField.lean) uses the Mathlib smooth inverse function theorem to construct the transformed field locally from the finite coordinate map and derive equation (9). For smooth coordinate families based at the identity, it proves uniform injectivity and positive Jacobian near parameter zero on each fixed compact set. It also derives the general Jacobian rate and obtains equation (11) from exact moving-ball action invariance for a jointly C¹ density. The action theorem takes that density as input. A single transformed field now agrees with the local inverse construction near every point of the zero-parameter slice. For any prescribed finite derivative order and fixed compact set, one parameter neighborhood works at all transformed points. The higher-order action theorem builds the density by evaluating a jointly C¹ Lagrangian on finitely many ordered spatial derivative slots of this field. Exact invariance on moving closed balls then implies equation (11). The integration proof only uses joint C¹ regularity near the zero-parameter slice.

[LeanSolid.Noether](../../LeanSolid/Noether.lean) exports `exists_transformedField_higherOrder_conservation`. It combines the finite transformation construction, moving-ball localization and the local commutation of parameter and spatial derivatives. For a smooth Lagrangian with finitely many ordered spatial derivative slots, the theorem groups the formal adjoints by field component to give the Euler–Lagrange expressions. The off-shell pairing with the fixed-coordinate field rate equals minus the divergence of the current, and that divergence vanishes where the Euler–Lagrange expressions vanish. This is the forward current identity for one smooth transformation family on Cartesian space under exact action invariance on moving closed balls.

The parameter-direction theorem uses one finite-dimensional parameter family and one Euler–Lagrange expression for all directions. Its basis directions give the indexed divergence identities in equation (13). The field-rate independence theorem uses the explicit hypothesis that only the zero direction gives zero fixed-coordinate field variation everywhere. The combined theorem `higherOrder_conservation_with_independent_multipliers` proves both the basis-direction identities and linear independence of their field-variation multipliers. For additive group actions on field values at fixed coordinates, a directional rate vanishes exactly when the whole parameter line fixes the chosen field. Thus the absence of a nonzero line in the chosen field's stabilizer implies multiplier independence. The finite coordinate transformation determines the local field germ uniquely. Representatives with the same germs have identical moving actions for small parameters on each compact domain, and have the same base field and rate used to define the current.

For additive actions on coordinate–field pairs with a globally differentiable field representation and surjective coordinate slices, the zero fixed-coordinate rate at the identity forces the whole parameter line to preserve the chosen field graph. Finite graph preservation also implies zero rate locally. Thus the absence of a nonzero graph-preserving parameter line gives independent multipliers for this moving-coordinate model. Under exact moving-action invariance, a zero field rate forces zero transport divergence, giving both vanishing terms of footnote 13. For the globally represented additive action, the field-rate map has kernel exactly the graph-preserving parameter directions. The quotient by this kernel is linearly equivalent to the multiplier space, with dimension equal to the parameter dimension minus the kernel dimension. A basis of this size lifts to actual parameter directions, each carrying a Noether current.

The group-chart theorem accepts identity-neighborhood action invariance for an arbitrary acting group, including noncommutative groups. It pulls back along an identity chart with a smooth Cartesian coordinate representation, and gives the basis of multipliers and currents in chart tangent coordinates. The local subgroup criterion identifies a supplied subgroup tangent with a zero-rate direction exactly when its local parameter curve preserves the chosen graph. This criterion uses local multiplication along the curve, differentiability of the represented action and field, and surjective coordinate slices on the interval. The local subgroup is now constructed for any tangent direction in a smooth identity chart of a Lie group. The proof differentiates associativity, solves the left-invariant ODE, and uses uniqueness to obtain the local multiplication law. The graph-kernel theorem combines this construction with the local subgroup criterion for actions whose graph representation and surjectivity hold on a common parameter neighborhood. A separate theorem constructs a jointly smooth transformed field as a germ along the identity slice directly from the orbit of the base graph. The graph-orbit conservation theorem uses this construction and returns a basis of independent multipliers with their currents under exact action invariance and global smoothness of the represented coordinate family. The latter construction works pointwise in the base coordinate, so it does not by itself supply a common parameter neighborhood or global surjectivity for arbitrary local actions.

The pointwise graph criterion removes the common parameter neighborhood and surjectivity assumptions from the kernel characterization. It applies the graph case of Olver’s infinitesimal criterion by solving the projected ODE and using ambient ODE uniqueness. The combined forward theorem constructs the transformed field, identifies the kernel with directions whose local subgroup preserves the chosen graph pointwise, and gives a basis of the remaining multipliers with Noether currents under exact moving-ball action invariance. The germ version of the action proof only requires smoothness near each point of the identity slice. For each compact integration set, the proof obtains one parameter neighborhood with the change-of-variables hypotheses. This version applies to a chosen base field.

The family multiplier map observes a single parameter direction on every field in an arbitrary indexed family. Its kernel consists of the directions with zero rate on every field. Under the pointwise graph criterion for each family member, this is the space of directions preserving every graph. The simultaneous multipliers have a basis of size the parameter dimension minus the common kernel dimension, with actual directions lifting each basis element. The family graph-orbit theorem constructs the transformed field germs for every member, identifies the simultaneous kernel with local preservation of every graph, and constructs the currents associated with one shared basis under exact action invariance for each field.

## Formalization sources

- The pointwise graph proof follows the geometric criterion in [Olver, §5, Theorems 5.1–5.2](https://www-users.cse.umn.edu/~olver/s_/spde.pdf#page=28) and uses Mathlib local ODE uniqueness.

- The local subgroup construction uses the Mathlib [ODE existence and uniqueness theorems](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/ODE/ExistUnique.html) and [Lie group smooth multiplication](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Geometry/Manifold/Algebra/LieGroup.html).

- The count reuses the Mathlib [quotient–range equivalence](https://leanprover-community.github.io/mathlib4_docs/Mathlib/LinearAlgebra/Isomorphisms.html#LinearMap.quotKerEquivRange), [rank–nullity](https://leanprover-community.github.io/mathlib4_docs/Mathlib/LinearAlgebra/FiniteDimensional/Lemmas.html#LinearMap.finrank_range_add_finrank_ker), and finite basis API. LeanSolid connects the kernel to graph-preserving directions and the basis to Noether currents.

- The closed-ball localization proof adapts the argument and Lean proof structure from LG's Apache-2.0 [Prove2Me / Formalpedia solution](https://github.com/prove2me/formalpedia/blob/main/envs/0df444a/Solutions/hex_3a/hex_b1/Sol_NoetherIVP_invariance_pointwise.lean), submission `089f1ba8-ecee-4fb3-86bf-962657c65222`. We consulted the mission's first-order current and dependency statements to compare scope. The moving-domain change of variables and action differentiation use Mathlib directly.
- The finite-dimensional [lean-mechanics Noether development](https://github.com/raphos-com/lean-mechanics) was consulted for comparison. No proof from that Noether module is copied into the moving-domain module. The higher-order companion reuses LeanSolid’s variational calculus, whose source file records its adaptation from lean-mechanics.

## First-order prototype for the second theorem

[FirstOrderPrototype.lean](FirstOrderPrototype.lean) verifies the local identity for a scalar generator on the real time axis. It assumes the integrated first variation vanishes for every smooth, compactly supported test function (f). Integration by parts transfers the derivative from (f') to its coefficient, and the fundamental lemma of the calculus of variations gives (A=B') pointwise. The file also checks the reverse implication for this integral identity.

With a scalar Euler–Lagrange expression $E$ and generator $Rf+Sf'$, the resulting identity is $ER=(ES)'$. This step holds without assuming $E=0$.

The same file follows the full chain for a two-field model with density $L=(q'-v)^2/2$. It verifies exact invariance under the shifts $q\mapsto q+\varepsilon f$ and $v\mapsto v+\varepsilon f'$. It also differentiates the relative action for independent compactly supported perturbations of both fields and obtains $E_q=-(q'-v)'$ and $E_v=-(q'-v)$. Specializing the first variation to the symmetry gives the pointwise identity $E_q=(E_v)'$ without imposing either equation of motion. The relative action integrates the difference from the base density over the real line, so the base action itself need not be finite.

[MultidimensionalFirstOrder.lean](MultidimensionalFirstOrder.lean) verifies the first-order localization step for any finite number of independent coordinates and field components. On an open set $U$, a scalar parameter $f$ generates variations $R_i f + \sum_j S_{ij}\,\partial_j f$. If the integrated first variation vanishes for every smooth test function compactly supported in $U$, then $\sum_i E_iR_i=\sum_j\partial_j(\sum_i E_iS_{ij})$ pointwise on $U$. The coefficients are defined on the ambient Cartesian space. The file reuses LeanSolid’s compact-support integration by parts and fundamental lemma.

[HigherOrder.lean](HigherOrder.lean) verifies the corresponding localization step for a finite sum of terms of arbitrary finite derivative order, with smooth coefficients on the ambient space. Lean proves repeated integration by parts by induction on the list of coordinate derivatives. The fundamental lemma then yields the pointwise sum of adjoint terms on $U$.

The same file proves `higher_order_noether_of_action_invariance` for a smooth Lagrangian depending on finitely many field derivatives of arbitrary finite order. The independent coordinates are fixed, and the fields vary along the affine family $u+\varepsilon h_f$, where $h_f$ is a finite linear differential expression in a scalar test parameter $f$. The theorem assumes exact action invariance for small $\varepsilon$ on the compact support of each test parameter. It differentiates under the integral, computes the Euler–Lagrange contributions by integration by parts, and proves the pointwise Noether identity. The main library extends this prototype to moving coordinates and non-affine paths.

From the repository root, check the standalone file with:

```sh
lake env lean -DwarningAsError=true LandmarkResults/NoetherInvariantVariation/FirstOrderPrototype.lean
lake env lean -DwarningAsError=true LandmarkResults/NoetherInvariantVariation/MultidimensionalFirstOrder.lean
lake env lean -DwarningAsError=true LandmarkResults/NoetherInvariantVariation/HigherOrder.lean
```

```lean
import LeanSolid.AnalyticalMechanics

#print axioms LeanSolid.AnalyticalMechanics.noetherCharge_const_of_invariant_lift
#print axioms LeanSolid.AnalyticalMechanics.noetherCharge_const_of_time_boundary_variation
#print axioms LeanSolid.AnalyticalMechanics.lagrangianEnergy_const
```
