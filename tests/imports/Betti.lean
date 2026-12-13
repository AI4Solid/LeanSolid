module
import LeanSolid

open LeanSolid.Elastostatics

#check VirtualWork.work_eq
#print axioms VirtualWork.work_eq
#check VirtualWork.reciprocal
#print axioms VirtualWork.reciprocal
#check VirtualWork.surface
#print axioms VirtualWork.surface
#check VirtualWork.internal_apply
#print axioms VirtualWork.internal_apply
#check VirtualWork.internal_comm
#print axioms VirtualWork.internal_comm
#check Sobolev.Domain.strainOn_apply
#print axioms Sobolev.Domain.strainOn_apply
#check Sobolev.Domain.betti_anisotropic
#print axioms Sobolev.Domain.betti_anisotropic
#check Sobolev.Domain.betti_surface
#print axioms Sobolev.Domain.betti_surface
#check Rectangle.betti_rectangle
#print axioms Rectangle.betti_rectangle

#check Sobolev.Domain.betti_frontier
#print axioms Sobolev.Domain.betti_frontier

#check Sobolev.Domain.BoundaryLayers.gauss
#print axioms Sobolev.Domain.BoundaryLayers.gauss
#check Sobolev.Domain.BoundaryLayers.green
#print axioms Sobolev.Domain.BoundaryLayers.green
#check Sobolev.Domain.CauchyState.row
#print axioms Sobolev.Domain.CauchyState.row
#check Sobolev.Domain.CauchyState.test
#print axioms Sobolev.Domain.CauchyState.test
#check Sobolev.Domain.CauchyState.weak
#print axioms Sobolev.Domain.CauchyState.weak
#check Sobolev.Domain.betti_from_cauchy
#print axioms Sobolev.Domain.betti_from_cauchy
#check Sobolev.Domain.dense_free_tests
#print axioms Sobolev.Domain.dense_free_tests
#check Sobolev.Domain.CauchyState.surface_test
#print axioms Sobolev.Domain.CauchyState.surface_test
#check Sobolev.Domain.betti_classical
#print axioms Sobolev.Domain.betti_classical

#check Sobolev.Domain.mem_supportKernel
#print axioms Sobolev.Domain.mem_supportKernel
#check Sobolev.Domain.betti_mixed
#print axioms Sobolev.Domain.betti_mixed
#check Sobolev.Domain.coordinates_surface_preserving
#print axioms Sobolev.Domain.coordinates_surface_preserving
#check LeanSolid.Math.smooth_amplitude_cutoff
#print axioms LeanSolid.Math.smooth_amplitude_cutoff
#check LeanSolid.Math.mem_closure_of_paired_image
#print axioms LeanSolid.Math.mem_closure_of_paired_image
