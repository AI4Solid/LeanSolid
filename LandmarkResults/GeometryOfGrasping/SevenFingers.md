# Seven fingers from four coplanar contacts?

A Lean case study on Theorem 3 of Markenscoff, Ni and Papadimitriou, [The Geometry of Grasping](https://doi.org/10.1177/027836499000900102) (1990), p. 70.

## A box that separates two claims

Take the box [−1,1] × [−1,1] × [−2,2]. The centered unit ball is maximal because the box has width two in the first coordinate. It touches exactly four points, the positive and negative unit vectors on each of the first two axes. All four contacts are isolated.

The paper uses open hemispheres. No direction can have strictly negative dot product with both a vector and its negative. The four contacts therefore pass the open-hemisphere test. Yet every positive combination of their radial forces has third coordinate zero. They cannot balance even a single unit load along the third axis.

This example falsifies the inference from the open-hemisphere test to positive spanning. The seven-finger conclusion **holds** for this very box. The Lean witness allows fingers to move onto the open faces of the box, including faces missed by the ball.

## The seven actual contacts

[Revision 2, pp. 21–22](CommentOnTheGeometryOfGrasping.pdf#page=21) draws the contacts proposed by Claude Code (Opus 5.5) in [Review 001, B2](Reviews/Review-001.md). The [explicit Lean certificate](../../LeanSolid/RigidBody/GraspingBoxWitness.lean) checks the open faces and inward normals. The preload (5, 20, 5, 3, 2, 5, 20) balances to zero, and the first six columns synthesize any signed wrench. Adding enough preload makes all seven strengths positive.

## A different proof of Corollary 2

1. Use regular face interiors. A separating linear functional on forces and moments would give a rigid velocity field pointing inward or tangent on each face. Lines avoiding the edges extend the tangency argument to the boundary. Compactness and the absence of a continuous rotation axis rule out that separator.
2. For a fixed inward normal n, the possible force lines near a face contact span a three-dimensional space. The force is parallel to n and the moment is perpendicular to n. For distinct such spaces the sum has dimension five.
3. Perturb finite closing families inside the open faces and select a positive dependence of maximal rank. The subspace dimensions force a closing family of seven. The resulting contacts are legal face contacts. No inscribed ball enters this argument.

The original contribution claimed here is a different route within this formalization. Priority relative to other published proofs has not been investigated.

## Replay

From the repository root run

~~~sh
lake build LeanSolid.RigidBody.GraspingSevenResults
lake env lean LandmarkResults/GeometryOfGrasping/SevenFingers.lean
~~~

The [replay file](SevenFingers.lean) prints the precise statements and axiom dependencies. Read [the box](../../LeanSolid/RigidBody/GraspingBox.lean), [the selection theorem](../../LeanSolid/RigidBody/GraspingPencil.lean) and [the polyhedron proof](../../LeanSolid/RigidBody/GraspingPolySeven.lean) in that order.

## A second route for two diameters

The box suggests a question for curved surfaces. What if a ball touches the surface at both ends of two distinct diameters? The four radial forces are still coplanar. The [two-diameter theorem](../../LeanSolid/RigidBody/GraspingTwoDiameters.lean) treats this configuration under regularity, mobility and positive spanning hypotheses on the full family of available rays. Positive spanning of just the four radial forces would be impossible.

Suppose seven contacts failed. A single four-dimensional space would then contain every nearby ray at one endpoint of each diameter. Move the center of the ball slightly. At either selected endpoint the limiting moments fill its tangent plane. The two planes together span all three moment directions, and the two independent radial forces contribute two more dimensions in the kernel of the moment map. This requires at least five dimensions, a contradiction.

## When only two contacts carry weight

Suppose the ball touches at opposite ends of a diameter and at a third isolated point off that line. The two opposite forces already balance. Can the third point help even though it carries zero weight in this balance?

[Yes, under extra regularity and spanning hypotheses](../../LeanSolid/RigidBody/GraspingCollapse.lean). The proof uses the way the loads change when the fingers move. Assume all available loads positively span the wrench space and admit the symmetric normal rates specified in the Lean theorem. Failure of seven-finger closure would force the third load into the local span at the first endpoint, or the endpoint load into the local span at the third contact. The corresponding dimensions are four and three. In either case the moment directions accessible at an isolated ball contact, together with rotational invariance, force the two radii onto the same line.

This proof uses the off-axis point without assigning it any initial balancing force. The [proof record](README.md) explains the two successive replacements of contacts that lead to the dimension constraint.

## Putting the three cases together

[The combined proof](../../LeanSolid/RigidBody/GraspingAtlasSpan.lean) now starts from four distinct isolated contacts on one ball and the original open-hemisphere test. Separation gives a nonnegative balance. If the loaded directions span three dimensions, the tilt construction applies. Otherwise a smaller balance uses three points or just two. The triangle and diameter arguments handle these cases. For a compact body with a contact atlas, the absence of a rotation axis supplies positive spanning of the entire legal family.

## What happens at an edge?

At a concave edge the model permits convex mixtures of the two incident normals. An interior mixture can change in two independent ways. The finger can move along the edge, and the weights can change. We can represent the very same load by sliding its point of application along the force line. Since adding a multiple of the force to the position leaves the cross product unchanged, the torque stays fixed. [The edge argument](../../LeanSolid/RigidBody/GraspingEdgeSheet.lean) uses this freedom to obtain the two velocities required by the proof without placing an actual finger off the body.

## Closing the endpoint case

At either endpoint of the interval of concave normals, varying the mixture gives only one-sided motion. Keep the weights fixed and move the point along the edge instead. This gives one genuine motion, and strict mixtures approximate the endpoint. The [endpoint proof](../../LeanSolid/RigidBody/GraspingEdgeEnd.lean) uses these facts separately. At a convex junction, two distinct supporting normals preclude tangency to the same interior ball.

How can one motion suffice? Perturbing the ball gives a [path of moments](../../LeanSolid/RigidBody/GraspingMomentPath.lean) with any prescribed tangent derivative. The selected contact itself need not depend differentiably on the parameter. In the critical local span, projection to moments loses only the radial line. A linear section recovers the two independent projected directions needed for the selection argument.

[The final theorem](../../LeanSolid/RigidBody/GraspingBoundaryCharts.lean) uses four distinct isolated touches of one ball and the original open-hemisphere test. The ball need not be maximal. Its conclusion supplies seven legal contacts on the body. The box exposes a gap in the published case split while satisfying the seven-finger conclusion.

The geometric model uses regular C² faces, regular concave dihedrals with independent normals, and incident face limits at convex junctions. A pointwise tangent plane alone gives no such chart. Singular seams and nonconvex vertices outside this model require separate analysis. The comparison here concerns the 1990 sketch and makes no priority claim.
