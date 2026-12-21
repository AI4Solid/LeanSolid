# Response to Review 001

**Work** · [comment on the geometry of grasping, Revision 2](../CommentOnTheGeometryOfGrasping.pdf)

**Review** · [Original comments in Chinese](Review-001.md), attributed by the project author to Claude Code (Opus 5.5). This was an AI cross-check of the [first PDF](https://github.com/AI4Solid/LeanSolid/blob/f86fe27954cb054c9601b4ad817a417aea458a07/LandmarkResults/GeometryOfGrasping/CommentOnTheGeometryOfGrasping.pdf) against the 1990 article. It did not cover Lean code and does not constitute peer review. The revision and this response were prepared with OpenAI ChatGPT (Codex). Page references below refer to Revision 2 unless explicitly stated otherwise.

We thank the reviewer for identifying a real error in the explanation of the exchange step, calling for an explicit two-stage limit argument, and supplying a checkable seven-contact example. The statement of Theorem 3 and the original Lean proof of the general result are unchanged. The new Lean theorem verifies the concrete grasp separately.

## A1 · Unique discarded index — accepted, with a shorter proof

The sentence on p. 13 of the first PDF inferred sparse coordinates of the entering vector from a tie. This inference fails. For instance, with coefficients (1,1,1,1) and coordinates (2,2,1,1), the minimum positive ratio is attained twice, yet all four coordinates are nonzero.

Lemma 4.7.1 (p. 14) now keeps both outside members. After a tie, the entering load lies in the span H of at most two old basis members and the two outside loads. Stability forces its four-dimensional local span T into H. Thus H equals T, impossible since H contains an outside load. This avoids a separate conformal decomposition theorem. The existing Lean argument uses circuit support and rank in [Exchange](../../../LeanSolid/RigidBody/GraspingExchange.lean) and [Reanchor](../../../LeanSolid/RigidBody/GraspingReanchor.lean).

## A2 · Successive exchanges — accepted

Lemmas 4.7.2 and 4.7.3 (p. 15) give the coordinate change and a simultaneous stable approximation of both entries. Both original circuits persist. The four shared loads stay in T and the nearby outsiders remain in their hyperplanes. A strict maximum fixes the first index. The positive first pivot makes coordinate inversion continuous. The sign conditions persist for the second entry and a subsequence fixes the survivor. The same survivor works for every test load. Section 4.10 (p. 18) then takes the separate derivative limit. See [Replay](../../../LeanSolid/RigidBody/GraspingReplay.lean).

## A3 · Curvature degeneracy — accepted

Section 4.02 (pp. 8–9) calculates the fourth-order gap, identity Hessian and cubic moment for the proposed graph. It also derives the cube-root motion for a transverse center shift. This local example refutes the nondegeneracy inference in the proof of Lemma 7. It does not refute the existence of the required leading moment. The distinct [compact cap example](../../../LeanSolid/RigidBody/GraspingDegenerate.lean) supplies a largest inscribed ball and a zero moment derivative. The [moving-center construction](../../../LeanSolid/RigidBody/GraspingTilt.lean) recovers the desired moment without differentiating the selected contact.

## B1 · Convex polyhedra — accepted

Section 4.12 (p. 20) proves the convex case for bounded full-dimensional polyhedra. Among largest balls choose one with maximal active set size. A perpendicular slide preserves every old contact plane. Each old tangent point lies both in the moving ball and on its supporting plane, hence in its face. Distinct planes cannot touch the sphere at the same point. The first new equality contradicts maximal cardinality. Minimal positive support then gives at most four contacts, padded to four when necessary. This derivation is a written supplement.

## B2 · Explicit seven-finger grasp — accepted and formally verified

Section 4.13 (pp. 21–22) includes the proposed table, two projected views, signed synthesis and a strictly positive preload. The exact [Lean witness](../../../LeanSolid/RigidBody/GraspingBoxWitness.lean) proves legality at all seven face interiors, the force and torque formulas, positive balance, surjectivity and form closure. The paper numbers fingers 1–7 and the Lean table uses indices 0–6 in the same order. The right inverse sets the last coefficient to zero. Adding a positive multiple of the listed preload makes every coefficient positive.

## B3 · Reentrant vertices — accepted with a scope correction

Page 23 separates a question about extending the ball argument from the polyhedral conclusion. The general vertex model lies outside the present chart proof. However, [polyhedron_seven](../../../LeanSolid/RigidBody/GraspingPolySeven.lean) already covers nonconvex bodies satisfying the [PolySurface conditions](../../../LeanSolid/RigidBody/GraspingPolySurface.lean) by selecting open-face contacts. We make no claim that seven-finger closure for that class is open.

## B4 · Sliding the ball — accepted and strengthened

Page 21 explains why any balanced spanning family among signed coordinate directions requires both signs on every axis. Even for a cube no four radial contacts can realize a tetrahedral balance. This excludes a universal reduction by sliding the center. It does not assert uniqueness of the proof method.

## C1–C3 · Attribution and wording — accepted

- C1. Page 7 identifies the original argument as a sketch and quotes the authors’ caution on p. 71 about the more general problem. We distinguish that remark from the specific missing cases.
- C2. The abstract explicitly preserves the conclusion under the stated chart assumptions.
- C3. The introduction distinguishes the Lemma 7 proof issue from the moment conclusion. Page 24 records the review contribution, scope and limits.
