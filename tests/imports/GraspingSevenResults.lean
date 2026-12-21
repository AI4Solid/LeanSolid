module

import LeanSolid.RigidBody.GraspingSevenResults

open LeanSolid.RigidBody.Grasping

#check nonconcentric_positive
#check IsolatedTouch.moment
#check ContactTangent.moment
#check seven_of_isolated_tetrahedron
#check isolated_sphere_seven
#check polyhedron_seven
#check analytic_surface_seven
#check seven_or_finite_cover
#check cut_isolated
#check cut_maximal
#check cut_moment_zero
#check box_open_condition
#check box_not_spanning
#check box_seven
#check mixed_sphere_seven
#check seven_without_four_flat
#check seven_off_double
#check RegularContacts.spans
#check RegularContacts.seven
#check seven_of_incident_charts
#check LocalSpans.fixed_cover
#check at_most_two_radial_germs
#check isolated_two_planes
#check seven_of_isolated_off_two_planes
#check LocalSpans.opposites_four
#check LocalSpans.one_confined
#check seven_of_two_diameters
#check rayMotion_of_contact_curve
#check common_balance_diameter
#check seven_of_balances_avoiding_diameters
#check LocalSpans.triangle_four
#check RegularContacts.smooth_triples
#check spin_radial_unique
#check seven_of_isolated_triangle
#check LocalSpans.both_confined
#check jointMaximum_rank_bound
#check LocalSpans.reanchor_twice
#check LocalSpans.prescribed_twice
#check SymmetricRay.projected_plane
#check RayAccess.no_joint_maximum
#check equal_ratio_of_opposite
#check unique_first_pivot
#check positive_after_pivot
#check LocalSpans.no_oblique_frame
#check LocalSpans.opposite_in_plane
#check LocalSpans.diameter_dichotomy
#check seven_of_isolated_diameter
#check weak_contact_balance
#check seven_of_balanced_isolated
#check seven_of_four_weak
#check atlas_inner_faces
#check atlas_rays_span
#check seven_of_four_symmetric_rates
#check RegularContacts.dense_spans
#check seven_of_dense_diameter
#check seven_of_dense_triangle
#check seven_of_four_dense_rates
#check concave_edge_ray
#check chart_symmetric
#check seven_of_four_charts
#check IsolatedTouch.moment_patch
#check LocalSpans.moment_facet
#check seven_of_four_moving
#check ClosedEdgeRay.changes
#check ClosedEdgeRay.approx
#check PiecewiseContacts.dense
#check ConvexJunction.excludes
#check seven_of_piecewise_contacts
#check PiecewiseSmoothBoundary.contacts
#check seven_of_piecewise_smooth
#print axioms seven_of_piecewise_smooth

-- Explicit witness supplied in review 001, B2.
#check boxPoint_flat
#check boxLoad_balance
#check boxLoad_spans
#check box_explicit_seven
#print axioms LeanSolid.RigidBody.Grasping.box_explicit_seven
