import LeanSolid.RigidBody.GraspingSevenResults

open LeanSolid.RigidBody.Grasping

-- Geometry and hypotheses of the example.
#check box_solid
#check box_no_axis
#check box_maximal
#check box_exact_contacts
#check box_isolated

-- The two predicates diverge on the same family of contacts.
#check box_open_condition
#check box_not_spanning

-- A separate proof of the desired conclusion.
#check seven_of_pencils
#check polyhedron_seven
#check box_seven

#print axioms LeanSolid.RigidBody.Grasping.box_open_condition
#print axioms LeanSolid.RigidBody.Grasping.box_not_spanning
#print axioms LeanSolid.RigidBody.Grasping.polyhedron_seven
#print axioms LeanSolid.RigidBody.Grasping.box_seven
#check seven_of_piecewise_smooth
#print axioms LeanSolid.RigidBody.Grasping.seven_of_piecewise_smooth

-- Revision 2, explicit coordinates, preload and signed right inverse.
#check boxPoint_flat
#check boxLoad_sum
#check boxLoad_balance
#check boxLoad_spans
#check box_explicit_seven
#print axioms LeanSolid.RigidBody.Grasping.box_explicit_seven
