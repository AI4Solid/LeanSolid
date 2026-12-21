# The Geometry of Grasping

<!-- metrics-paper: complete -->

**Field:** Rigid-body mechanics

[comment on the geometry of grasping](CommentOnTheGeometryOfGrasping.pdf) (Revision 2, 25 pages) gives mathematical proofs of Theorems 1 and 3, derives the convex polyhedral corollary and exhibits a seven-contact grasp with an exact positive preload.

[Typst source](CommentOnTheGeometryOfGrasping.typ) · [Review 001](Reviews/Review-001.md) · [Response](Reviews/Response-001.md) · [Revision history](Reviews/RevisionHistory.md)

The [explicit box witness](../../LeanSolid/RigidBody/GraspingBoxWitness.lean) verifies the rational data proposed in Review 001, B2. The theorem `box_explicit_seven` checks all seven contacts on open faces and proves form closure by signed synthesis and positive balance. Claude Code (Opus 5.5) reviewed the first PDF and suggested this example. This was an AI cross-check of the exposition, separate from Lean verification and human peer review.

[Case study with a Lean replay](SevenFingers.md) · Four coplanar ball contacts and a seven-finger grasp.

**Brief description:** Proves the planar four-finger and spatial twelve-finger bounds without friction, seven fingers under the four-contact condition of Theorem 3 and independently for polyhedra, and the sharp worst-case three- and four-finger bounds with friction. Theorem 3 uses regular surface and edge charts and includes coplanar ball contacts. The Lean proof of Theorem 1 uses separation, a quadratic potential and a selection argument in place of the paper's case analysis of maximal inscribed disks.

Xanthippi Markenscoff, Luqun Ni, and Christos H. Papadimitriou, *The Geometry of Grasping*, The International Journal of Robotics Research 9(1), 61–74 (1990). [Publisher abstract and DOI](https://doi.org/10.1177/027836499000900102)

A local copy supplied for this project was consulted. The PDF is kept outside the repository.

## Complete

[GraspingCore](../../LeanSolid/RigidBody/GraspingCore.lean) proves Theorems 1, 2, 4 and 5 and Corollary 1. The frictionless minimum is exactly four in the plane for a non-disk. In space the frictionless bounds are seven necessary and twelve sufficient in the absence of an axis of continuous rotational symmetry. With positive friction, three in the plane and four in space suffice, including for symmetric bodies. These last two bounds are sharp in the worst case for small positive friction.

```lean
import LeanSolid.RigidBody.GraspingCore

open LeanSolid.RigidBody.Grasping

#check planar_four_fingers
#check spatial_twelve_fingers
#check planar_three_friction
#check spatial_four_friction
#check triangle_sharp
#check tetrahedron_sharp
```

### Boundary and contact conventions

The [atlas](../../LeanSolid/RigidBody/GraspingAtlas.lean) describes the actual body near every boundary point using local defining functions with nonzero gradients. Increasing values point inward. A smooth patch gives one unit normal. A convex edge allows either incident unit normal, and a reentrant edge allows their convex combinations. The two faces must have nonopposite inward normals. A finite convex corner admits any incident face normal and requires a common strictly inward direction. This covers ordinary polyhedral vertices. Cusps and arbitrary junctions of multiple reentrant sheets are outside this model.

The planar frictionless proof uses a closed, oriented parametrization covering the frontier, regular and continuously differentiable between finitely many joints. The smooth face lies to the left there. The other upper bounds require no global parametrization. The bodies are compact with nonempty interior (nonemptiness suffices for the spatial frictionless equivalence).

### Proofs of the core results

* **Four without friction.** On the [closed curve](../../LeanSolid/RigidBody/GraspingTrace.lean), a separating wrench functional makes a quadratic potential monotone. The loop forces constancy, which [forces a disk](../../LeanSolid/RigidBody/GraspingDisk.lean). Regular motion changes the wrench ray arbitrarily near each regular contact. Among finite closing families, [maximize the independent subfamilies](../../LeanSolid/RigidBody/GraspingGeneric.lean) for a fixed number of fingers. This stabilizes dependencies under small perturbations. A [minimal positive balance](../../LeanSolid/RigidBody/GraspingConePlane.lean) either spans three dimensions with four wrenches or lies in a plane. In the latter case a [pair crossing the plane](../../LeanSolid/RigidBody/GraspingFour.lean) combines with two planar wrenches to give closure. This route bypasses the maximal-disk case split.
* **Twelve without friction.** A separator generates a rigid motion preserving the body in forward time. Compactness excludes translation and axial drift. Periodicity supplies both directions of rotation. Conversely [tangency along boundary orbits](../../LeanSolid/RigidBody/GraspingContactRule.lean) obstructs closure for every legal contact, including at joints. A discrete symmetry alone does not obstruct closure.
* **Positive friction.** The [local pieces](../../LeanSolid/RigidBody/GraspingPieces.lean) supply legal contacts at maximal-ball tangencies. [Positive rescaling](../../LeanSolid/RigidBody/GraspingSpatialPieces.lean) transfers closure to the actual combinations allowed at reentrant edges. The [triangle and tetrahedron](../../LeanSolid/RigidBody/GraspingSimplexBodies.lean) are compact bodies with connected frontiers and all incident face choices included. Their minimum counts are three for `0 < μ ≤ 1/√3` and four for `0 < μ ≤ 1/√8`, respectively.

### Seven fingers in space

The following results are available from [GraspingSevenResults](../../LeanSolid/RigidBody/GraspingSevenResults.lean).

```lean
import LeanSolid.RigidBody.GraspingSevenResults

open LeanSolid.RigidBody.Grasping

#check nonconcentric_positive
#check IsolatedTouch.moment
#check ContactTangent.moment
#check polyhedron_seven
#check isolated_sphere_seven
#check mixed_sphere_seven
#check analytic_surface_seven
#check seven_without_four_flat
#check seven_off_double
#check RegularContacts.seven
#check LocalSpans.fixed_cover
#check LocalSpans.opposites_four
#check LocalSpans.one_confined
#check LocalSpans.both_confined
#check LocalSpans.prescribed_twice
#check jointMaximum_rank_bound
#check SymmetricRay.projected_plane
#check equal_ratio_of_opposite
#check unique_first_pivot
#check positive_after_pivot
#check LocalSpans.diameter_dichotomy
#check seven_of_isolated_diameter
#check seven_of_four_weak
#check atlas_rays_span
#check seven_of_four_symmetric_rates
#check seven_of_four_dense_rates
#check concave_edge_ray
#check seven_of_four_charts
#check seven_of_two_diameters
#check common_balance_diameter
#check LocalSpans.triangle_four
#check seven_of_isolated_triangle
#check seven_of_balances_avoiding_diameters
#check at_most_two_radial_germs
#check seven_of_isolated_off_two_planes
#check seven_of_incident_charts
#check box_not_spanning
#check box_seven
```

**Theorem 3 under symmetric normal rates.** [The combined theorem](../../LeanSolid/RigidBody/GraspingAtlasSpan.lean) starts with a compact body, a local contact atlas, no axis of rotational symmetry, and four distinct isolated touches of the same ball. It uses the paper's strict open-hemisphere test. Maximality of the ball is unnecessary for this result. The atlas supplies inner face inequalities at smooth points, convex edges, concave edges and finite corners. Rigid-motion invariance then gives positive spanning of all legal loads. The [balance reduction](../../LeanSolid/RigidBody/GraspingWeak.lean) separates full-dimensional support, a balanced triangle and an opposite pair. A pair can carry the whole balance because at least one of four distinct points on a sphere lies off any given diameter.

**Theorem 3 with a dense family of regular contacts.** The [chart theorem](../../LeanSolid/RigidBody/GraspingSheet.lean) allows arbitrary additional legal loads in the closure of a regular family. Only the four prescribed ball rays must themselves belong to that family. Its members can come from twice continuously differentiable surface patches with differentiable normal fields or strictly positive mixtures of the two independent normals along a regular concave edge. On surfaces, differentiating normality and interchanging the two position derivatives gives symmetry. On an [edge](../../LeanSolid/RigidBody/GraspingEdgeSheet.lean), changing the representative point along the line of action leaves the wrench unchanged and recovers the missing velocity direction. [Density](../../LeanSolid/RigidBody/GraspingDense.lean) preserves local spans even at a point with no differentiable chart of its own.

**Theorem 3 with geometric charts.** [seven_of_piecewise_smooth](../../LeanSolid/RigidBody/GraspingBoundaryCharts.lean) removes the requirement that all four ball contacts lie in the regular family. Here piecewise smooth means regular C² surface charts with differentiable normals, regular concave dihedrals with independent normals and the full closed interval of mixtures, and convex junctions with two distinct local supporting normals and incident face limits. These are explicit geometric hypotheses in addition to the pointwise atlas. The paper gives no general contact rule for higher singularities. No extension to arbitrary nonconvex vertices or singular seams is asserted.

[Approximation and motion](../../LeanSolid/RigidBody/GraspingRegularLoads.lean) follow from these hypotheses. A convex junction cannot touch the interior ball. At a concave endpoint the finger can move along the edge. The [moment argument](../../LeanSolid/RigidBody/GraspingMomentPath.lean) recovers projected velocities without differentiating the contact selection. See the [case study](SevenFingers.md).

**Corollary 2.** [Polyhedron seven-finger theorem](../../LeanSolid/RigidBody/GraspingPolySeven.lean) proves closure using only open faces. The [surface model](../../LeanSolid/RigidBody/GraspingPolySurface.lean) allows nonconvex solids. Outside finitely many edge lines each point of the frontier is locally a halfspace with one of finitely many unit normals. The compact nonempty body is the closure of its interior. Lines avoiding the edges give an inward tangent condition by passage to the limit. The resulting rigid motion argument gives positive spanning on the open faces alone.

For a face normal n the available wrenches locally span a [three-dimensional subspace](../../LeanSolid/RigidBody/GraspingFacePencil.lean) consisting of forces parallel to n and moments perpendicular to n. Two distinct such spaces span five dimensions. The [selection proof](../../LeanSolid/RigidBody/GraspingPencil.lean) chooses a positive dependence of maximum rank after stabilizing independent subsets. If its span is proper, [lifting a dependence from the quotient](../../LeanSolid/RigidBody/GraspingLift.lean) gives a second dependence whose intersection with the first is spanned by shared fingers. The dimension restrictions rule out every proper maximum. This proof uses no insphere classification.

**Theorem 3.** The [isolated-contact result](../../LeanSolid/RigidBody/GraspingSphereSeven.lean) applies to any positively spanning set of isolated radial force directions. The [mixed construction](../../LeanSolid/RigidBody/GraspingPick.lean) requires only three independent isolated directions if all sphere contacts together positively span. Four moving contacts generate the moments. Three stationary contacts carry the residual force. This also handles a triangular prism with a nonisolated fifth point. A separate [analytic theorem](../../LeanSolid/RigidBody/GraspingWalls.lean) dispenses with sphere hypotheses for a connected boundary with a single legal normal at each point and continuous wrenches analytic in local charts. In fact any exception with positive spanning must have all wrenches in a union of at most 4,096 proper linear subspaces. These are the proper spans of subsets of a fixed twelve-finger family.

For positively spanning families satisfying the [local span conditions](../../LeanSolid/RigidBody/GraspingRankGap.lean), failure requires both a four-dimensional local span and a [cover by two hyperplanes](../../LeanSolid/RigidBody/GraspingDouble.lean). Each local span must contain the contact and have dimension at least three. Every subspace containing all nearby contacts must contain that span. Distinct local spans must together span at least five dimensions, and two distinct three-dimensional ones must span exactly five. The [regular contact theorem](../../LeanSolid/RigidBody/GraspingPatch.lean) proves these local conditions whenever each wrench has a contact representative admitting motion in every tangent direction with continuous normal. It uses the [smallest local span](../../LeanSolid/RigidBody/GraspingGerm.lean) and a [classification of three-dimensional spans](../../LeanSolid/RigidBody/GraspingKlein.lean) by parallel or concurrent normal lines. Thus a positively spanning family of these regular contacts admits seven fingers if no two linear hyperplanes cover it. For a compact nonempty body without a rotation axis, [incident face charts](../../LeanSolid/RigidBody/GraspingLimitFaces.lean) suffice to deduce positive spanning. The precise hypotheses require legal regular contact pairs with full tangent charts and continuous normals, and inner defining faces whose point-normal pairs are limits of those regular contacts up to positive normal scaling. Only a separating inequality passes to the limits. The seven selected contacts belong to the original regular family. The [fixed cover theorem](../../LeanSolid/RigidBody/GraspingAnchor.lean) requires the intersection to be spanned by contacts with that very four-space as their local span. For contact germs this family is relatively open. A [residual inequality](../../LeanSolid/RigidBody/GraspingResidual.lean) also confines all moving opposite pairs to a common four-space of this kind. Here a wrench must have its negative available and admit a two-sided differentiable path with derivative outside its own line. The [neighborhood result](../../LeanSolid/RigidBody/GraspingConfined.lean) shows that for each such nonzero pair at least one endpoint has its entire contact germ in a common four-space. Separately, [isolated contacts on a common ball](../../LeanSolid/RigidBody/GraspingRadialFlat.lean) whose nearby legal rays all lie in one four-space are confined to an antipodal pair. This restricts neighborhoods of rays, not individual radial vectors.

**Two diameters.** Combining the two restrictions proves [seven fingers for two distinct diameters](../../LeanSolid/RigidBody/GraspingTwoDiameters.lean) with isolated endpoints. Assume the local contact models, a closed body and a regular, positively spanning set of legal contact rays. At least one endpoint per diameter must admit a differentiable wrench path with derivative outside its own line. A differentiable contact curve with differentiable normal and nonzero transverse velocity suffices. Failure would confine one endpoint from each diameter to the same four-space, forcing the diameters to coincide. This covers a coplanar configuration where the four radial forces cannot span space.

**A common diameter.** The [balance theorem](../../LeanSolid/RigidBody/GraspingHalf.lean) treats arbitrary finite nonnegative balances of isolated contacts on the same ball under the regularity and spanning hypotheses above. Each balance must have at least one positive-weight contact admitting a transverse wrench motion. If seven contacts fail, a single diameter must contain a positive-weight contact of every such balance. Thus seven suffice if every candidate diameter can be avoided by some balance. One antipodal pair or a single balanced triangle need not meet this criterion.

**Balanced triples.** Under the local span and positive spanning hypotheses, [a further restriction](../../LeanSolid/RigidBody/GraspingTriangle.lean) applies to nonzero loads x, y, z summing to zero with zero moments about a fixed center. If seven contacts fail, every such x admitting a two-sided differentiable load path with nonzero moment derivative belongs to a common four-space. The proof [exchanges a shared contact](../../LeanSolid/RigidBody/GraspingExchange.lean) and [subtracts its contribution](../../LeanSolid/RigidBody/GraspingFacet.lean) before differentiating the supporting inequalities. This places individual loads in the four-space. It does not confine all their neighborhoods or handle vanishing moment derivatives.

**Both ends of a diameter.** The [two-sided confinement theorem](../../LeanSolid/RigidBody/GraspingBoth.lean) assumes a positively spanning set of loads in dimension six and the local dimension and motion conditions of `LocalSpans`. If seven contacts fail, there is a single four-dimensional subspace equal to the local span at **both** ends of every nonzero opposite pair admitting transverse differentiable motion at each end. The proof perturbs four shared loads while preserving the two supporting hyperplanes. If the other end could leave either hyperplane locally, two independent [test directions](../../LeanSolid/RigidBody/GraspingEdgeLimit.lean) would force the [same load to be replaced](../../LeanSolid/RigidBody/GraspingPivot.lean) throughout a neighborhood. The resulting coordinate bounds rule out transverse velocity. This step alone allows both ends to move inside the same four-space.

**Two successive replacements.** Given a stable balanced circuit with four shared loads whose local spans equal the common four-space, the [exchange lemma](../../LeanSolid/RigidBody/GraspingReanchor.lean) preserves four such loads and the original five-dimensional span. The [closedness argument](../../LeanSolid/RigidBody/GraspingReplay.lean) allows two prescribed loads with the same local span, even when adding them destroys stability. The first test functional must be positive on the original four loads and the first entering load. The second replacement test applies whenever a functional is positive on the updated four and the second entering load. Separately, the [velocity bound](../../LeanSolid/RigidBody/GraspingTie.lean) shows that two complementary systems of distinct weights admitting a common maximizing index constrain the normalized velocities to at most one dimension.

**A forced equality of ratios.** For a contact with symmetric normal rate, a [projection killing only its radial direction within the local span](../../LeanSolid/RigidBody/GraspingVelocity.lean) produces a two-dimensional plane of velocities. Symmetry suffices for linearity after projection even when the chosen normal rates have arbitrary radial components. In a frame containing the opposite load, normalize the other coordinates by the sums of the corresponding coordinates of two test loads. If these sums are positive and the second replacement tests hold locally, the [ratio theorem](../../LeanSolid/RigidBody/GraspingRatio.lean) forces two of the remaining ratios to agree. In the initial frame, distinct ratios imply uniqueness of the first replacement and strict positivity of the updated coordinate sums. The next step handles the case in which this equality cannot be avoided.

**One diameter and one off-axis contact.** [Seven fingers from a single diameter](../../LeanSolid/RigidBody/GraspingCollapse.lean) assumes a closed body with local contact models, positive spanning of all contact rays and symmetric normal rates for those rays. One isolated endpoint, an admissible opposite load and another isolated contact off the diameter suffice. In particular, no positive coefficient is required for the off-axis contact.

The [coordinate change](../../LeanSolid/RigidBody/GraspingOblique.lean) and [two replacements](../../LeanSolid/RigidBody/GraspingTransfer.lean) exclude any frame that stays in general position modulo the test plane. The [frame selection argument](../../LeanSolid/RigidBody/GraspingChoose.lean) constructs one whenever the diameter load lies outside that plane. Hence every independent pair of test loads spans a plane containing the diameter load. This forces a dichotomy for any other load. It either lies in the four-dimensional local span at the diameter or has a three-dimensional local span containing the diameter load. At another isolated ball contact, [rotational invariance](../../LeanSolid/RigidBody/GraspingSpin.lean) rules out both possibilities unless the radii are collinear.

**Isolated triangle.** The [triangle theorem](../../LeanSolid/RigidBody/GraspingTriad.lean) proves seven legal contacts for three noncollinear isolated radii in strictly positive balance. It assumes a closed body with the local contact models, positive spanning of all legal rays and a representative for each ray admitting differentiable tangential motions with symmetric normal rate. Measuring moments [at the initial contact point](../../LeanSolid/RigidBody/GraspingTransverse.lean) removes the need for a nonzero moment derivative about the ball center. Failure forces all three rays into one four-space and confines a neighborhood of at least one ray there. [Infinitesimal rotation invariance](../../LeanSolid/RigidBody/GraspingSpin.lean) then forces the three radii to be parallel. The diameter argument above handles the remaining two-point balance under the same rate assumptions.

**Two planes.** If two proper linear subspaces cover all legal rays, [the isolated directions lie in two planes](../../LeanSolid/RigidBody/GraspingRadialCover.lean) through the ball center. This gives seven legal contacts when the directions escape every such pair and a positively spanning regular family of legal rays is dense in all legal rays. Four directions alone always fit in two planes by pairing them. The four-contact argument below handles the double-hyperplane case under the symmetric-rate assumption.

**Gap in the case split on p. 70.** The preceding page defines M using a strict inequality. Empty intersection excludes a common open hemisphere. It permits the origin on the boundary of the convex hull. The [long box](../../LeanSolid/RigidBody/GraspingBox.lean) has half-widths 1, 1 and 2. Its central unit ball is maximal, and its only contacts are the four isolated points ±e₁ and ±e₂. Their open halfspaces have empty intersection, yet their radial forces miss the third coordinate. The box has no continuous axis of symmetry and admits seven fingers. This refutes the exhaustiveness of the stated insphere cases for the chosen ball. It does not refute the seven-finger conclusion. The chart proof above includes this weak balance case.

## Mechanical model

A frictionless contact at a point `r` with inward normal `n` applies a force `λ n`, with nonnegative strength `λ`. Its unit-strength spatial wrench about `o` is `(n, (r − o) × n)`. The planar wrench has two force components and one scalar moment. Form closure means that every external wrench can be balanced by a positive combination of the contact wrenches.

| Quantity | Lean declaration |
| --- | --- |
| Planar and spatial wrench spaces | `PlanarWrench`, `SpatialWrench` |
| Unit-strength contact wrench about a fixed origin | `planarFinger`, `spatialFinger` |
| Positive contact strengths balancing an arbitrary external wrench | `IsFormClosure` |

## Verified results

- `isFormClosure_iff` characterizes form closure by surjectivity of the signed wrench-combination map and a strictly positive combination that produces zero wrench. Adding a sufficiently large multiple of this zero-wrench combination turns any signed solution into a strictly positive one.
- `isFormClosure_iff_nonnegative` proves that allowing zero contact strengths gives the same closure criterion. A nonnegative balance of the sum of the given wrenches yields a strictly positive zero-wrench combination after adding one to each coefficient.
- `finrank_lt_card_of_formClosure` formalizes the lower bound in Lemma 1 (p. 63) using rank–nullity. The combination map is onto, and positive strengths balancing the zero wrench give a nonzero kernel vector in positive dimension. The planar and spatial specializations give four and seven, respectively.
- `not_formClosure_of_axis_tangent` proves the local mechanical obstruction behind the rotational-symmetry exception. If the normal of every contact is perpendicular to the infinitesimal rotation velocity about a nonzero axis, every contact moment has zero projection along that axis. A pure moment along that axis therefore cannot be balanced.
- `not_formClosure_of_rotation_curves` derives that tangency directly when each contact lies on a differentiable boundary level set preserved by the rotation curve.
- [`planar_formClosure_of_two_couples`](../../LeanSolid/RigidBody/GraspingPlanar.lean) proves the four-wrench balance in the last case of the planar construction.
- [`exists_formClosure_card_le`](../../LeanSolid/RigidBody/GraspingSelection.lean) proves Lemma 5 for possibly infinite families. If the available wrenches positively span a real space of dimension `d`, a subfamily of at most `2d` achieves form closure. `exists_spatial_formClosure_card_le_twelve` gives the spatial bound of twelve under the positive-spanning hypothesis.
- [`not_positiveSpanning_iff_separator`](../../LeanSolid/RigidBody/GraspingSeparation.lean) proves the separation step at the start of Theorem 2 for possibly infinite contact families. Its spatial specialization characterizes failure of positive spanning by the existence of a nonzero rigid velocity whose normal component is nonpositive at every available contact.
- [`exists_rotation_axis_of_bounded_trajectory`](../../LeanSolid/RigidBody/GraspingMotion.lean) proves that a nonzero rigid velocity field admitting even one forward orbit in a bounded body is a pure rotation about an axis. `exists_oneSided_rotation_of_not_positiveSpanning` combines this with separation when each one-sided velocity field admits such an orbit.
- [`rigidTrajectory_stays_in_sublevel`](../../LeanSolid/RigidBody/GraspingBoundary.lean) proves forward invariance for a differentiable defining sublevel set with an exterior distance bound and a Lipschitz normal rate. `exists_oneSided_rotation_of_sublevel_contact_normals` applies it to the reverse of a separating twist with inward contact normals.
- [`exists_sublevel_rotation_symmetry_of_not_positiveSpanning`](../../LeanSolid/RigidBody/GraspingRotation.lean) proves that failure of positive spanning implies rotational symmetry of the entire defining sublevel set under the explicit regularity and contact hypotheses. In this setting, absence of symmetry gives positive spanning, and Lemma 5 then gives at most twelve contacts.
- [`rigidTrajectory_stays_in_finite_sublevels_of_face_witnesses`](../../LeanSolid/RigidBody/GraspingFaces.lean) extends forward invariance to an intersection of finitely many differentiable defining inequalities. The boundary sign is imposed on feasible faces. Each most violated face, including each tied face, must have a feasible zero-level point within the stated distance bound.
- [`exists_canonical_affineFace_formClosure_card_le_twelve`](../../LeanSolid/RigidBody/GraspingAffineFaces.lean) proves the twelve-contact conclusion for a bounded finite intersection of affine halfspaces with a strict common point and no continuous rotational symmetry. Canonical contacts pair each feasible point with one of its active inward face normals, so non-smooth convex corners are included.
- [`eventually_formClosure_of_paired_first_order_moments`](../../LeanSolid/RigidBody/GraspingSeven.lean) proves the perturbative seven-contact construction under explicit force and moment hypotheses. It combines the ideal paired configuration, invariance under nonzero moment scaling, and openness of finite form closure.
- [`exists_sevenContactCurves_of_nondegenerate_sphere_contacts`](../../LeanSolid/RigidBody/GraspingContactCharts.lean) constructs the contact curves for the corrected nondegenerate tetrahedral case. The hypotheses are four force-closing sphere contacts, differentiable local position and normal charts, and surjectivity onto the tangent plane of the adjusted derivative at three contacts.
- [`coulombClosure_iff_unbounded_of_preload`](../../LeanSolid/RigidBody/GraspingFriction.lean) proves Lemma 9 for every positive friction coefficient. The module also defines planar and spatial Coulomb closure.
- [`planarCoulombClosure_of_radial_preload` and `spatialCoulombClosure_of_radial_preload_and_nonparallel`](../../LeanSolid/RigidBody/GraspingRadialFriction.lean) verify the frictional wrench construction for radial contacts. In the plane any positive normal preload with a nonzero normal suffices. In space the construction also requires two nonparallel normals. The same module gives conditional selection bounds of three planar contacts and four spatial contacts from a convex-hull condition.
- [`exists_maximalInscribedBall_with_balanced_contacts`](../../LeanSolid/RigidBody/GraspingInscribedBall.lean) proves existence of a maximal-radius inscribed ball and positive balance of its nearest boundary directions in the convex-hull sense. Its planar and spatial applications connect this geometric conclusion to the Coulomb bounds, with the spatial application covering the nonparallel case.
- [`spatialCoulombClosure_of_antipodal_pair_and_opposite_axial_moments` and `spatialCoulombClosure_of_two_antipodal_pairs`](../../LeanSolid/RigidBody/GraspingAntipodalFriction.lean) prove the two spatial antipodal wrench constructions. The first construction can select its extra contacts from a positively spanning family, while the second allows the two pairs to have different centers.
- [Inscribed-ball contact normals](../../LeanSolid/RigidBody/GraspingContactNormals.lean) identify the radial direction with the inward unit normal of a regular local defining inequality, exclude a ball contact at a convex dihedral edge with distinct normals, and place the radial direction in the positive cone of the two normals at a regular concave edge.
- [The axisymmetric spatial branch](../../LeanSolid/RigidBody/GraspingAxisymmetric.lean) constructs the perpendicular antipodal supports and uses them with the original radial pair to obtain four-contact Coulomb closure.
- [The simplex lower bounds](../../LeanSolid/RigidBody/GraspingFrictionLowerBound.lean) verify the small-friction force obstruction for the triangle and tetrahedron under the face-normal contact rule, including the endpoint coefficients `1/√3` and `1/√8`.

The proof lives in the [RigidBody grasping module](../../LeanSolid/RigidBody/Grasping.lean), under `LeanSolid.RigidBody.Grasping`.

## Scope

The public results derive admissibility from the local geometry above. Some auxiliary results below also allow abstract families of contacts.

The scope includes the paper's lemmas, theorems and corollaries. Illustrations and numerical or geometric checks of already established claims are outside the scope. An example that establishes a worst-case lower bound is part of the proof and remains in scope.

| Result in the paper | Scope of the Lean development |
| --- | --- |
| Lemma 1 (p. 63) | The positive-spanning lower bound is verified in any positive finite dimension. |
| Lemmas 2–3 (p. 64) | The general positive-preload criterion and the maximal-circle contact-balance argument are verified. The closed-half-plane characterization of positive spanning is verified for arbitrary planar families, and for closure of a finite family of pure forces. |
| Theorem 1 (pp. 64–67) | Verified by separation and selection of four distinct admissible fingers on regular arcs of any non-disk with the stated outline. |
| Lemma 4 (p. 68) | [Verified for families of nonconcentric closed boundary components](../../LeanSolid/RigidBody/GraspingSections.lean). A common separator determines a common center. |
| Theorem 2, Lemma 5 and Corollary 1 (pp. 68–69) | Verified. Positive spanning and existence of a closing family of at most twelve are each equivalent to absence of continuous axial symmetry. |
| Theorem 3 and Corollary 2 (p. 70) | Verified for the geometric charts described above. Corollary 2 is proved independently on open faces. |
| Lemmas 6–8 (pp. 69–70) | Maximal-sphere balance and transverse moment perturbations are verified. At curve contacts the entire local contact locus must have the stated tangent. |
| Lemma 9 and Theorems 4–5 (pp. 71–73) | Verified, including both sharp small-friction examples. |

The strictly convex normal-angle chart theorem combines the varying-width and constant-width proofs. Strict convexity implies strict inequalities between a supporting point and any distinct point: a second point on the same supporting line would place their midpoint in the interior, contradicting the supporting inequality. This supplies the unique-position condition for the varying-width branch. The differentiable support-map version derives the tangential velocity from the supporting inequality along the curve. It uses the explicit angle normal and derives periodicity of the contact positions from uniqueness. A supporting-point map is now constructed for any nonempty compact strictly convex body and any continuous nonzero normal family. Its graph is the closed intersection of the supporting inequalities, and its range lies in the compact body, so it is continuous. The angle-normal specialization yields existence and continuity directly. The four-finger theorem still assumes differentiability and a noncircular trace. The support-value increment estimate bounds its remainder by the product of the normal and point displacements. This proves the support-value derivative with only a continuous support map: the derivative is the inner product of the angular derivative of the normal and the current supporting point. Applying it to both opposite normals supplies the width derivative and removes differentiability of the support points from the varying-width four-finger theorem.

The continuous constant-width chart theorem uses the derivative of the centered support value, which is the single contact moment. A proper wrench span would produce a center where this derivative vanishes everywhere, so a centered support value that varies about every center guarantees a spanning triple. The proof also identifies a closed convex body with the ball when its centered support value is constant in all unit directions. The explicit angle normals now exhaust the unit circle. A compact nonempty strictly convex planar body distinct from every disk therefore has four unit supporting fingers, with no boundary differentiability hypothesis. This directly applies to the paper contact rule at smooth strictly convex boundaries. At a convex corner only the individual incident face normals are allowed, so the supporting-finger theorem alone does not discharge that admissibility requirement.

With three fixed basis wrenches, a fourth closes precisely when all three of its basis coordinates are strictly negative. If two incident face wrenches already have negative coordinates in the same two slots, closure of a convex combination ensures that one endpoint works. Without this sign condition, even two forces applied at the same point can give a closing midpoint while neither endpoint closes with the three fixed wrenches. This is a counterexample to unrestricted single-finger replacement, rather than to the geometric four-finger theorem.

Two transfer results give bounds for a specified set of admissible contacts. If each selected wrench can be approximated by admissible wrenches, openness of form closure preserves the four-finger bound even when all four contacts move. When each unit supporting normal instead splits as a nonnegative combination of two admissible normals at the same point, linearity of the wrench in the normal transfers positive spanning to the admissible set. Lemma 5 then gives six admissible fingers for a compact strictly convex nondisk. The six-finger result assumes the normal decomposition and is superseded for oriented outlines by the four-finger proof above.

In a closing four-finger family, a positive zero-wrench preload eliminates a chosen coefficient from every signed representation. The other three wrenches therefore form a basis. In particular, the two exact radial wrenches from an antipodal maximal-disk pair cannot both appear in a closing four-finger family. At least one of those two contacts must be changed in that branch.

With one radial wrench along the first coordinate axis, fix the fourth load to one and solve the transverse-force and moment equations for the second and third loads. Closure requires a nonzero two-by-two determinant: the radial wrench has zero transverse force and moment, so the next two wrenches must span both projected coordinates. When the determinant is nonzero, closure is equivalent to the two solved loads being positive and the remaining axial force pointing against the radial wrench. In particular, a nonradial axial contact and two flanking contacts suffice when the latter have nonpositive axial components and their transverse-balanced moment opposes the axial contact's moment. Existence of contacts satisfying these selection conditions under the full boundary hypotheses remains open.

The equivalent division-free criterion consists of three strict polynomial inequalities in the three candidate wrenches. The inequalities automatically reject determinant-zero triples. They allow geometric sign and continuity arguments to work directly with the wrench components.

The varying-width construction can skip some intervals of inadmissible angle pairs. If both opposite support points stay fixed throughout such an interval, the derivative of the couple moment is the negative of the signed width. With inward normals the signed width is nonpositive, so the couple moment is nondecreasing. With admissible opposite pairs at the two endpoints, a positive moment can be moved to the right endpoint and a negative one to the left endpoint. The continuous strictly convex support-chart theorem uses this to retain four admissible fingers when every excluded direction pair has such an interval. The interval condition still needs justification for each boundary class where it is used, and the argument does not cover gaps in which only one supporting point stays fixed.

The endpoint argument also works when just one support point stays fixed. With the opposite point's signed speed measured along the derivative of the first inward normal, the derivative of the couple moment is the unsigned support width minus that speed. A speed bounded above by the width therefore preserves the same monotonicity and the same four-contact bound, given admissible endpoint pairs. More generally it suffices to bracket each couple moment by moments of two admissible pairs, with no requirement that the bracketing pairs be the endpoints of one interval. The moving-support speed bound is an additional hypothesis in the current formalization.

The one-fixed-point derivative also gives a nonincreasing couple moment when the opposite speed is everywhere at least the width. The four-finger endpoint selection permits either monotonicity direction on each interval. An opposite circular arc provides a geometric sufficient condition for the nondecreasing case. Its radial displacement contributes zero moment, so the couple moment equals the moment computed with the arc center in place of the moving point. If the center belongs to the body, the fixed point's inward support inequality supplies the sign. This gives a four-finger theorem for varying-width charts with such gaps and admissible endpoint pairs, without a separate speed bound.

For the same-side normal pairing in Figure 8A, the offset-graph comparison is formalized under tangent and strict-gap hypotheses. If the paired tangents have separation at least the original width, the tangent inequality forces the two center graphs to overlap vertically at one of the two abscissae. A strict gap therefore forces a width drop and the mean-value theorem gives a strictly negative couple moment for the chosen orientation. The missing geometric bridge is to identify overlap of the two center graphs with feasibility for the entire radius-`r` disk near the original center. A second task is to find the required stopping centers along the family of maximal disks.

For this feasibility step, an open patch containing all original contacts suffices. Compactness gives a uniform strict radius margin on the rest of the frontier, and a nearby disk escaping the body would have to cross the frontier. For a Cartesian boundary graph, the squared-distance minimization step uses the second derivative divided by two, `1 + f'² + (f - b) f''`, where `b` is the candidate center's vertical coordinate. If this quantity is nonnegative throughout the patch, a stationary foot minimizes distance on the patch. Assembly into the offset-graph criterion still requires the local normal-coordinate inverse and the identification of the feasible side.

The strict stationary-distance inequality persists uniformly when both the graph parameter and the center height vary near the initial contact. The horizontal coordinate of the signed normal offset has derivative `1 - offset * f'' / (1 + f'²)^(3/2)`. At horizontal tangency this gives the nonfocal condition directly. The intermediate value theorem and strict monotonicity then give a unique local boundary parameter for each nearby horizontal coordinate of the offset curve.

If the upper center graph is above the lower center graph at a shared abscissa, the upper tangent center is a candidate for both boundary patches. Its height leaves the distance to the upper patch unchanged and increases the distance to the lower patch. The compactness lemma then turns the two local distance bounds into disk feasibility. Consequently local blocking gives the strict center-graph gap used by the mean-value argument. The bundled theorem produces a negative couple once the local graph data, tangent comparison, and blocking hypothesis are supplied.

Radius maximality also rules out a strict overlap of the nearby offset graphs. A center halfway between strictly overlapping heights has distance strictly greater than the radius on both contact patches, but any nearby center must have a frontier point within the maximal radius, and at least one such point lies in the patches. Thus feasible overlap is necessarily equality. The force-couple selection has a one-gap version: it only needs a strict gap at the abscissa used in the tangent comparison, so it does not require all nearby centers on one side to be blocked.

The centers of fixed-radius inscribed closed disks form a compact set. On a common chart where upper offset heights are bounded by lower offset heights, an equality component bracketed by two strict gaps is a closed interval, with gaps accumulating on the outside of its endpoints. Continuity of the abscissa used in the tangent comparison lets an accumulating gap be pulled back to a small pairing angle, which supplies a strict couple without an interval of blocked centers. This proves the local endpoint argument once the chart has gaps on the required sides. Establishing suitable endpoints for the global family remains open.

Two distinct maximal disks can be cross-paired when they have the same antipodal normal direction. The resulting couples have equal and opposite moments, proportional to the transverse component of the center chord. The antipodal disk inequalities make this component nonzero for a nonzero chord shorter than the diameter. Two nonparallel repeated directions then give four-finger closure. A continuous angle profile with a strict turn, including a turn with a flat plateau, attains an open interval of angles on both sides. The remaining geometric question is when the global two-contact disk-center family must provide such a turn or another source of a missing moment sign.

At a double normal reversal at an endpoint, admissible outside contacts can be paired with the opposite contacts of interior disks. Replacing the contact on the outer-normal side gives the forward tangential displacement as the couple moment. Replacing the opposite-side contact gives minus that displacement. Two independent directions with the respective strict displacements therefore suffice for four-finger closure. An oriented boundary chart supplies strict displacement when its velocity has positive projection on the fixed tangent throughout the intervening interval. A single-wall reversal supplies only its corresponding sign by this calculation.

With one positive axial couple already selected, the remaining two fingers need not themselves form a couple. Choose one on each transverse side, balance their transverse forces, and use the appropriate axial finger to cancel their remaining axial force. A strictly negative moment of this loading suffices. A positive multiple of the original couple cancels that moment and makes all four preload coefficients strictly positive. This supplies a selection criterion for the single-wall reversal branch, with existence of the two further contacts still to be shown.

On a continuous antipodal-line chart parameterized by the horizontal force divided by the vertical force, write the normalized wrench as `((s, 1), intercept s)`. Its negative describes the opposite contact on the same diameter. A noncollinear triple of slope-intercept values gives a wrench basis. The continuous chart supplies nearby wrenches off each of the basis lines because the slope varies and the vertical component stays one. The existing signed-wrench selection then gives four contacts directly, including when the admissible wrenches are separate positive rescalings of the two normalized signs.

The antipodal-line result also applies directly to a continuous chart of disk centers and oriented unit normals with positive vertical component. The short-chord inequality shows that two distinct nearby centers cannot have the same diameter line, so local center variation supplies the neighborhood hypothesis even when the slope is not monotone. If all slope-intercept determinants vanish, the diameter lines are either all parallel or concurrent. The outstanding step is to handle those geometric families and to obtain the necessary charts from the full boundary hypotheses.

The antipodal chord bound also differentiates a Lipschitz center graph: the line with slope `-nx / ny` has quadratic error at the point, so it is the derivative. This argument uses no boundary curvature. Alternatively, for a differentiable center arc, the distance to a fixed radial contact has a local minimum and gives the same orthogonality. With parallel diameters the center projection onto the normal is constant. With concurrent diameters the squared distance to the common point is constant.

The same chord bound controls the slope of the center set. On a compact neighborhood where the oriented normals have vertical component at least `a > 0`, sufficiently short chords have vertical displacement at most `(1 + 2/a)` times the horizontal displacement. Thus projection represents that neighborhood as a Lipschitz graph over a compact subset of the horizontal axis. The compact frontier also gives continuity of an upper contact at every point where the upper choice is unique. The projected center domain may still have gaps, which require a separate connected-component argument.

Projection identifies the connected components of a local Lipschitz center graph with the components of its compact horizontal domain. These are closed intervals, with missing abscissae arbitrarily close outside each endpoint. A component inside a rectangle whose boundary misses the center set is also a component of the full center set. For the possible closed-loop case, a full round circle of centers is excluded directly: the antipodal contacts are on different radial sides of the circle, so connectedness of the frontier forces a boundary point on the interior center circle. This requires no general Jordan separation theorem. The globalization from local straight or circular arcs to a full round circle in the absence of endpoints remains to be proved.

The signed-wrench construction can use a single parameter space of centers equipped with oriented normals, without selecting a common slope chart. If three of those wrenches span and their centers vary locally, the short-chord bound provides the necessary changes of wrench line. Otherwise a proper force span gives parallel directions, and a full force span with a proper wrench span gives one common point for all diameter lines in the parameter space. Also, a nonempty closed set of centers contained in a round circle and locally containing that circle at each of its points must be the whole circle.

For a round family, the actual radius-`r` inscribed centers on the circle give a closed periodic angle set. A connected frontier and a radial antipodal contact pair exclude the entire circle. Each angular contact interval therefore has endpoints with non-inscribed disks arbitrarily close on the outside. The selection proof also verifies that two opposite-moment contacts and two independent zero-moment contacts give four-finger closure if the latter positively cancel the force left after balancing the two moments.

The circular-arc selection can now be carried out on a piecewise regular periodic boundary with varying distance from the common point and three independent-in-pairs signed radial axes. A finite-exception mean-value argument finds both moment signs at regular contacts. A small change of the positive contact can ensure nonzero force after balancing the two moments: otherwise its unit force and moment would both stay fixed, contrary to the nonzero tangential speed. Of three radial axes at most one is parallel to that residual, so two independent axes with selectable signs cancel it using strictly positive loads.

For a nondegenerate concentric center arc, three nearby angles give the three independent-in-pairs radial axes. If the periodic boundary trace contains the two radial contact points of any one disk on the arc, their squared distances from the common point differ by `4 * centerRadius * diskRadius`. The bundled four-finger theorem therefore needs no separate force-axis selection or radial-profile variation hypothesis in this circular subclass.

For two smooth antipodal graph contacts, selecting points at horizontal parameters `-t` and `t` on each graph gives a second construction. Divide horizontal force and moment by `t`. The normalized family converges to a four-wrench limit with a uniform positive preload and a spanning condition controlled by `κt + κb - 2*r*κt*κb`. A nonzero determinant gives closure for all sufficiently small positive parameters. The proof transfers through the common coordinate rescaling and through separate positive normalization of each legal contact force. The zero-determinant cases require different geometric arguments.

### Details added to the proof of Lemma 5

The formal proof first selects finite representations of each member of a basis and its negative. Their supports give a finite positively spanning family. To justify the choice of a generic target for this finite family, it proves that the complements of all proper subfamily spans are open and dense. For the target and its negative, it deletes zero coefficients and eliminates linear dependence by subtracting a kernel vector at the smallest positive coefficient ratio. Both representations then use at most `d` generators. The first representation spans because the target avoids all proper subfamily spans. Combining the two gives a positive zero-wrench preload, so the form-closure characterization replaces the paper's final half-space argument.

### Details added to the separation step of Theorem 2

The paper invokes Farkas' lemma on the available boundary contacts, which can form an infinite family. The Lean proof forms their conic hull and explicitly handles its closure. In finite dimension a dense convex set is the whole space, since it has full affine span and its interior equals the interior of its closure. A proper conic hull therefore has proper closure, so geometric Hahn–Banach separation applies. Scaling along each contact ray makes the separator nonpositive on every available wrench. Pairing it with the contact wrench gives the normal component of the rigid velocity, using LeanSolid's moment convention `(point − origin) × force`.

### A bounded-trajectory reduction for Theorem 2

The boundedness step uses a trajectory argument in place of the paper's projection case analysis. The projection of an orbit along the angular axis has constant derivative equal to the axial drift. A bounded forward orbit forces that derivative to vanish. For pure translation the same argument along the translation direction forces the translation to vanish. With nonzero angular velocity and zero axial drift, the vector triple product gives an explicit shift of origin to a point on the rotation axis. The existence of a bounded forward orbit is an explicit hypothesis of this reduction.

### Forward invariance for a defining sublevel set

The boundary argument uses a defining function with the body on its nonpositive side. Along the reverse of the separating twist, the derivative of this function is nonpositive at zero-level points because the contact normals point inward. Outside the body, a Lipschitz estimate for the normal rate and a distance-to-boundary bound give an upper bound on the derivative proportional to the positive level value. An integrating factor rules out any crossing from nonpositive to positive. Establishing the defining-function, distance and Lipschitz hypotheses for the paper's general boundary model remains a separate step.

### From a rotation axis to setwise symmetry

Lean constructs global trajectories of each constant rigid velocity field explicitly. With nonzero angular velocity, the trajectory is a Rodrigues orbit plus a translation along the axis. Once boundedness eliminates the axial drift, the Rodrigues orbit has positive period `2π / angularSpeed`. Forward invariance therefore gives membership at all real times. The composition law follows from uniqueness of the rotation equation, since the squared distance between any two solutions with the same initial point has zero derivative. Applying the inverse rotation proves the reverse membership implication for every point of the ambient space.

### Multiple defining faces

For an intersection of finitely many sublevel sets, the proof uses the first time any constraint reaches a small increasing positive threshold after applying the integrating factor. At that time every face that reaches the threshold is a most violated face. Its derivative from the left must be nonnegative, in contradiction with the exterior rate bound and the strictly increasing threshold. This avoids differentiating the maximum at a tie.

For affine faces, normalize the constraints to equal minus one at the strict common point `c`. If the largest violation at `x` is `m > 0`, the point `y = c + (x − c)/(1 + m)` is feasible and lies on every most violated face. The identity `x − y = m (y − c)` and boundedness give the uniform distance estimate. Each face rate is affine for a rigid velocity field, so its Lipschitz bound follows from the operator norm of its linear part. This discharges both quantitative trajectory hypotheses for bounded affine bodies. Nonlinear face-distance estimates and local unions at reentrant corners remain separate tasks.

### Positive tangent directions at local faces

The [positive tangent cone](../../LeanSolid/RigidBody/GraspingTangentCone.lean) at a regular local intersection of finitely many inward face inequalities consists of the directions with nonnegative derivative on every face. A common strictly inward direction lets one perturb a grazing direction into a strict direction. Short positive rays along the strict directions lie in the body, and closedness of the positive tangent cone gives the grazing direction by taking a limit. At a concave union, satisfying the weak inequality for either regular constituent is sufficient. The local result supplies the tangent hypothesis for forward invariance.

### Closed-body invariance from tangent directions

For a solution of a Lipschitz field, squared distance to a closed body has a differentiable upper support at each time: freeze a nearest body point and take squared distance to that point along the trajectory. Minimization at the nearest point gives a nonpositive inner product of the displacement to the exterior point with every positive tangent direction. Lipschitz continuity transfers this inequality to the velocity at the exterior point. The upper support derivative is at most twice the Lipschitz constant times the squared distance. After applying an integrating factor and subtracting a positive linear tilt, a minimum argument rules out positive distance. The distance function itself need only be continuous. The periodic Rodrigues orbit turns forward invariance into symmetry for all rotation times.

The nonaxisymmetric antipodal branch now needs only a finite local intersection of inward inequalities contained in the body at each frontier point, a common strict inward direction, and a matching admissible contact for each face used in the intersection. At a concave union, one inward constituent can serve as the local inner set. Either one-sided sign of all axial moments would imply symmetry about the chosen axis. Failure of that symmetry therefore supplies moments of opposite signs and a four-finger grasp. This proof does not use a global defining function or quantitative exterior-distance bound. It still requires the stated local face hypotheses at every frontier point, including junctions in the boundary model.

The same local inner-face hypotheses now yield the frictionless implication in Theorem 2. If the available wrenches fail to positively span, their separator gives a nonzero rigid velocity. With the sign reversed, the velocity lies in the positive tangent cone everywhere on the frontier, so the forward trajectory remains inside the body. Compactness rules out translation and axial drift. The remaining pure rotation preserves the entire body by periodicity. For a body without rotational symmetry this gives positive spanning and, by finite selection, form closure with at most twelve fingers. The atlas supplies these inner faces at every frontier point.

The reverse implication also has a local proof. Along a symmetric orbit, a differentiable inward inequality for the body has zero derivative at its contact. The axial moment is continuous in both the point and its normal, so the identity extends to the closure of the regular contact graph. At a fixed contact position, linearity extends it to convex combinations of the limiting normals. This covers the individual limiting normals used at convex seams and their combinations at concave seams whenever the incident normals are limits of regular contacts. Together the two local contact hypotheses give a twelve-finger if-and-only-if theorem.

A bounded finite affine halfspace body with a strict common point now discharges both local hypotheses for its canonical active-face fingers. At a frontier point, the inactive inequalities stay strict nearby. Each active inequality has strictly positive inward derivative toward the common point, including at vertices with multiple active faces. Every canonical finger also has a differentiable affine inward inequality on the whole body, so it belongs to the regular contact graph directly. The twelve-finger criterion therefore applies to this class without a separate junction or normal-limit hypothesis.

For a finite union of bounded affine pieces, a boundary point can use the local inner faces of one incident piece. The chosen piece may vary with the point, and every active face of that piece at the point must be represented among the available contacts of the union. This yields the nonsymmetric twelve-finger upper bound for such unions. The contact requirement matters at reentrant seams, where a face of an individual piece may be internal to the union and may fail to supply a physical finger.

An incident affine face supplies a limiting normal of the union if the seam is approached along that face by points belonging to no other piece. Finiteness and closedness of the other pieces give a neighborhood around each approach point in which the whole union lies inside the selected piece. The affine inward inequality therefore witnesses a regular contact of the union there. A straight segment certifies the approach when for each other piece one inequality is nonnegative at the seam and strictly violated at the far endpoint. Affinity makes that inequality strictly violated along the open segment. Exposed limiting normals obtained this way can be used individually at convex seams or in the permitted convex combinations at concave seams. This is a sufficient geometric test; it does not assert that every seam of every decomposition admits such a segment.

### A nondegeneracy issue in the proof of Lemma 7

The inference from isolated contact to an invertible moment derivative fails even for a smooth ellipsoid patch. For a unit vector b, use the [cut ellipsoid](../../LeanSolid/RigidBody/GraspingDegenerate.lean) defined by ⟨b,x⟩ ≥ −1 and 2 − 2‖x‖² + (⟨b,x⟩ − 1)² ≥ 0. The unit ball is maximal, b is an isolated contact and the derivative of the unit-normal moment vanishes there. This disproves the linearization step.

The [center perturbation](../../LeanSolid/RigidBody/GraspingTilt.lean) instead minimizes distance to a displaced center on a compact portion of the closed exterior. All minimizing choices tend to the isolated contact. The [moment identity](../../LeanSolid/RigidBody/GraspingMomentTilt.lean) is exact at each chosen point. At a [curve contact](../../LeanSolid/RigidBody/GraspingCurveTilt.lean) a radial correction keeps the minimizer inside the cap while changing the normalized moment by arbitrarily little. The perturbation results use representatives of positive force rays. The [seven-contact realization](../../LeanSolid/RigidBody/GraspingSevenTilt.lean) absorbs each positive scale into its contact strength and returns legal normals.

The Lean version of the local perturbation starts with an explicit derivative of the moment map. Any desired direction in the range of that derivative is realized by the first derivative of a contact curve along a chart line. The seven-contact theorem then uses three pairs whose limiting forces agree within each pair and whose first-order moments are opposite, plus one contact with zero first-order moment. Four limiting force directions must positively span force space. The three moment directions must linearly span moment space. For a nonzero perturbation parameter, multiplying every moment by its reciprocal gives a continuous family at the limiting configuration. Form closure is open because the unit sphere of separating functionals is compact. These results verify the first-order argument once the geometric hypotheses have been established.

For four starting forces with form closure, Lean uses the strictly positive preload to eliminate the fourth coefficient from an arbitrary signed force representation. The first three forces therefore span. Their cyclic cross products give three independent moment directions, each perpendicular to its associated force. At a sphere contact with inward direction `n`, radius `r`, position derivative `P` and normal derivative `N`, the product rule gives the moment derivative `d ↦ −n × (P d + r N d)`. If `P + r N` reaches the tangent plane, so does the moment derivative. Chart lines with positive and negative parameters realize the paired first-order moments, and the fourth contact stays fixed.

### Frictional moments at radial contacts

In the plane, rotating the positively weighted normals by a quarter turn gives a tangential force system with zero resultant force and nonzero moment. Its signed multiples give arbitrary pure moments. In space, the tangential forces at contact `i` are `preload i • (normal i × z)`. Their total force vanishes by the preload equation. Pairing the total moment with `z` gives the sum of the squared magnitudes of `normal i × z`, weighted by the positive radius and preloads. Two nonparallel normals force the kernel of the moment map to be zero. The map is therefore onto. An arbitrary resultant force is first produced at one contact using normal and tangential components. The pure-moment system cancels its moment as needed. Lemma 9 converts the unbounded tangential construction into Coulomb closure at any positive coefficient.

Carathéodory's theorem chooses a positive zero-force preload supported on at most dimension plus one available normals. This proves the stated conditional counts once zero is known to lie in the convex hull of the radial contact normals.

### Maximal inscribed ball and contact balance

The center maximizes its distance to the compact frontier over the body. The maximum is positive because the body has interior. A connected open ball avoiding the frontier stays in the interior, and taking its closure gives an inscribed closed ball. To prove contact balance, suppose the convex hull of the closest inward displacements omits zero. Its compactness follows from Carathéodory's theorem and a finite union of images of compact coefficient simplexes. Separation then gives a direction that strictly increases the distance to all old contacts. The remaining boundary points with small directional derivative form a compact set at uniformly greater distance. A sufficiently small movement therefore increases the minimum distance, contrary to maximality.

This supplies the convex-hull input for the planar radial Coulomb theorem. It also supplies the input for the spatial nonparallel construction. In both applications the points are actual frontier points and the chosen directions are their normalized inward radial displacements. Identifying those directions with the admissible fingers of the paper at nonsmooth points is a separate step.

### Spatial antipodal constructions

For one antipodal pair, the sum of the tangential forces gives the transverse resultant force. Their difference supplies the torque perpendicular to the common normal axis. A common increase in the two normal loads gives enough friction capacity at any positive coefficient without changing the combined wrench. Two extra normal-only contacts with opposite axial-moment signs can therefore supply the remaining moment. The Lean development also verifies the second-pair construction: a perpendicular antipodal pair supplies a pure moment about the first axis. Its center can differ because a wrench with zero resultant force has the same moment at every origin.

### Perpendicular supports in the axisymmetric case

Choose a point at maximum distance from the axis. Its half-turn image has the same axial projection and the opposite transverse displacement. Cauchy–Schwarz bounds the transverse projection of every point in the body between the two support planes. The two points are therefore on the boundary, with opposite inward support normals. Compactness and a point off the axis suffice for the maximization, and invariance under the Rodrigues rotation by π supplies the half-turn. Normalizing the support directions gives the additional pair for four-contact closure with any positive coefficient. The original antipodal pair is supplied as contact data. Each support normal annihilates the velocity of any two-sided differentiable body curve through its support point. The main atlas proof handles the symmetric branch separately using three contacts from local pieces.

### Admissible normals and convex dihedral edges

The definitions on pp. 63 and 68 allow a single inward unit normal at a smooth point, convex combinations of the incident unit normal wrenches at a concave corner or dihedral angle, and only the individual incident unit normals at a convex corner or dihedral angle. The Lean ball-contact result handles a smooth defining face with nonzero derivative. The inward derivative is nonnegative on directions from the contact to any point in the inscribed ball, by restricting the defining function along the ball segment. An inward unit vector whose halfspace contains the ball must coincide with the inward radial direction. At a convex dihedral angle, both defining inequalities hold on the ball, which would force their two unit normals to agree. This excludes such a contact when the normals are distinct. For a concave edge modeled by the local union of two inward inequalities, every strictly inward direction from the ball contact has nonnegative first-order rate on at least one face. If the positive ray of the radial vector missed the segment between the incident normals, strict separation would give a direction into the ball that violates both inequalities to first order. The segment therefore meets the ray, at a nonzero point when the two incident normals have a strict common inward direction.

The same exclusion does not apply to the maximum-radius support construction, which need not touch an inscribed ball. For example, consider the axisymmetric solid given by `|z| ≤ 1` and `sqrt(x² + y²) + |z| ≤ 2`. The unit ball fits inside and is maximal by the two end planes, with regular axial contacts at the centers of the end disks. The largest radial distance occurs on the equatorial ridge. Its radial inward support direction lies strictly between the two tilted incident normals and is excluded by the convex-edge contact rule. This example shows why extra work is needed to justify the paper's pair of tangent planes on p. 73. The azimuthal-friction construction below repairs this example with an incident face normal.

### Repair using azimuthal friction

The tilted normals at the equatorial ridge do give a grasp. For an admissible off-axis contact whose normal lies in the meridian plane, the azimuthal direction is tangent to its face. Friction of either sign in that direction supplies the desired axial moment. The added normal load has zero axial moment. The original antipodal pair cancels the remaining force and moment and supplies its own friction preload. Thus only one additional finger is required in this branch. Lean verifies the general meridian theorem and its Cartesian specialization, which applies to the ridge at `(2, 0, 0)` with either incident inward unit normal and the two disk-center contacts. The local rotation-face theorem derives the meridian condition from the weaker requirement that the body satisfy one differentiable inward inequality locally at the contact. The rotation orbit stays in the body for positive and negative times, so the defining function along it has a local minimum. Its first derivative is therefore zero. At a convex dihedral edge described by an intersection, this applies to each incident inequality individually and hence to either admissible face normal. For a concave edge described by a local union, the two directional derivatives bracket zero along the two-sided orbit. An admissible convex combination of the normals is therefore meridional. A strict common inward direction keeps that combination nonzero. A compact body with interior has an off-axis point, and maximizing a suitable linear functional gives an off-axis frontier point. The three-contact theorem combines this selection with the smooth, convex or concave local models. The proofs use explicit regularity and admissibility hypotheses for these models.

### The prescribed-axis split

For a regular defining sublevel set, if all contact moments about the original pair axis have one weak sign, one of the two orientations of that rotation has nonpositive outward derivative on the boundary. Under the exterior distance and Lipschitz-rate estimates, the rotation preserves the body. Reversing the angular velocity reverses time in the orbit, so the sign assumption forces symmetry about the original axis regardless of its orientation. Failure of that symmetry supplies opposite moment signs and hence two supplemental contacts. The regular-sublevel antipodal theorem chooses between this four-contact construction and the symmetric three-contact construction. This argument permits symmetries about other axes. The maximal-ball split separately proves that distinct parallel radial unit directions are antipodal, and returns either such a pair or a radial grasp with at most four contacts.

Positive normal rescaling preserves closure for every positive coefficient when the unscaled fixed contacts close for every positive coefficient. The proof compensates for the rescaled normals by changing the normal loads and the coefficient used in the original balance. In particular, a nonzero admissible convex combination can be represented by a unit direction on the same force ray.

### End-to-end upper bounds for regular defining sublevels

For a compact regular defining sublevel in the plane or in space, the local derivative identifies each maximal-ball contact with an available inward unit finger. In the plane this yields a grasp of at most three fingers directly. In space the maximal-ball construction chooses between the non-antipodal radial grasp and the regular-sublevel antipodal theorem, giving at most four fingers. The spatial statement assumes the exterior distance estimate and Lipschitz control of the normal rate under pure rotation. These theorems start from the defining function and an available contact family. The proof for local pieces above avoids these quantitative assumptions.

### Planar upper bound for local contact models

The three-finger bound also holds when the boundary is covered by the stated local contact models, with no global defining function. At an inscribed-disk contact a smooth inward face supplies the radial unit normal. A regular concave union supplies an admissible convex combination on the same radial ray. Two nonopposite incident unit normals have a strict common inward direction given by their sum. The same selected disk contacts give closure for every positive coefficient, so positive rescaling transfers the result to the actual admissible normals. The atlas derives this model from the defining functions.

### Small-friction lower bounds

With fewer contacts than the number of simplex faces, at least one face direction is missing. Along its inward unit normal, the contribution from any other face normal is negative. The maximum compensating tangential projection is bounded by Cauchy–Schwarz after projecting the missing normal into the active face plane. With pairwise normal dot product `−σ`, the total projection remains nonpositive whenever `μ √(1 − σ²) ≤ σ`. The equilateral triangle and regular tetrahedron normal families give `σ = 1/2` and `σ = 1/3`, respectively. The proof is independent of the contact locations.

```lean
import LeanSolid.RigidBody.Grasping
import LeanSolid.RigidBody.GraspingAffineFaces
import LeanSolid.RigidBody.GraspingAntipodalFriction
import LeanSolid.RigidBody.GraspingAxisymmetric
import LeanSolid.RigidBody.GraspingBoundary
import LeanSolid.RigidBody.GraspingContactCharts
import LeanSolid.RigidBody.GraspingContactNormals
import LeanSolid.RigidBody.GraspingFaces
import LeanSolid.RigidBody.GraspingFriction
import LeanSolid.RigidBody.GraspingFrictionLowerBound
import LeanSolid.RigidBody.GraspingInscribedBall
import LeanSolid.RigidBody.GraspingInvariance
import LeanSolid.RigidBody.GraspingTangentCone
import LeanSolid.RigidBody.GraspingMotion
import LeanSolid.RigidBody.GraspingPlanar
import LeanSolid.RigidBody.GraspingRotation
import LeanSolid.RigidBody.GraspingSelection
import LeanSolid.RigidBody.GraspingSeparation
import LeanSolid.RigidBody.GraspingSeven

#check LeanSolid.RigidBody.Grasping.four_le_card_of_planar_formClosure
#check LeanSolid.RigidBody.Grasping.seven_le_card_of_spatial_formClosure
#check LeanSolid.RigidBody.Grasping.not_formClosure_of_axis_tangent
#check LeanSolid.RigidBody.Grasping.not_formClosure_of_rotation_curves
#check LeanSolid.RigidBody.Grasping.formClosure_of_opposite_combinations
#check LeanSolid.RigidBody.Grasping.exists_formClosure_card_le
#check LeanSolid.RigidBody.Grasping.exists_spatial_formClosure_card_le_twelve
#check LeanSolid.RigidBody.Grasping.not_positiveSpanning_iff_separator
#check LeanSolid.RigidBody.Grasping.exists_rotation_axis_of_bounded_trajectory
#check LeanSolid.RigidBody.Grasping.exists_oneSided_rotation_of_not_positiveSpanning
#check LeanSolid.RigidBody.Grasping.rigidTrajectory_stays_in_sublevel
#check LeanSolid.RigidBody.Grasping.exists_oneSided_rotation_of_sublevel_contact_normals
#check LeanSolid.RigidBody.Grasping.exists_sublevel_rotation_symmetry_of_not_positiveSpanning
#check LeanSolid.RigidBody.Grasping.rigidTrajectory_stays_in_finite_sublevels_of_face_witnesses
#check LeanSolid.RigidBody.Grasping.affineFaceBody_eq_halfspaces_of_strict
#check LeanSolid.RigidBody.Grasping.exists_canonical_affineFace_formClosure_card_le_twelve
#check LeanSolid.RigidBody.Grasping.eventually_formClosure_of_paired_first_order_moments
#check LeanSolid.RigidBody.Grasping.exists_contact_moment_trajectory_of_derivative_range
#check LeanSolid.RigidBody.Grasping.exists_maximalInscribedBall_with_balanced_contacts
#check LeanSolid.RigidBody.Grasping.exists_planarCoulombClosure_of_maximal_disk
#check LeanSolid.RigidBody.Grasping.exists_spatialCoulombClosure_of_nonparallel_ball_contacts
#check LeanSolid.RigidBody.Grasping.spatialCoulombClosure_of_two_antipodal_pairs
#check LeanSolid.RigidBody.Grasping.exists_antipodal_four_contact_coulombClosure_of_positiveSpanning
#check LeanSolid.RigidBody.Grasping.not_planarCoulombClosure_of_fewer_than_three_equilateral_contacts
#check LeanSolid.RigidBody.Grasping.not_spatialCoulombClosure_of_fewer_than_four_tetrahedral_contacts
#check LeanSolid.RigidBody.Grasping.exists_sevenContactCurves_of_nondegenerate_sphere_contacts
#check LeanSolid.RigidBody.Grasping.exists_spatial_formClosure_card_le_twelve_of_no_oneSided_twist
#check LeanSolid.RigidBody.Grasping.planar_formClosure_of_two_couples
#check LeanSolid.RigidBody.Grasping.coulombClosure_iff_unbounded_of_preload
```
