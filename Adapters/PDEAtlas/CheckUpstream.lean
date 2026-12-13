import PDE.Spaces.Sobolev.Boundary.Atlas.Geometric.GraphConstruction
import PDE.Spaces.Sobolev.Boundary.Flux.GaussGreen.Vector
import PDE.Spaces.Sobolev.Boundary.Trace.C1.AtlasOperator

open SobolevSpace
#check Boundary.HasC1GraphBoundary.nonempty_c1ExtensionAtlas
#print axioms Boundary.HasC1GraphBoundary.nonempty_c1ExtensionAtlas
#check Boundary.Flux.integral_fderiv_eq_normalFlux
#print axioms Boundary.Flux.integral_fderiv_eq_normalFlux
#check Boundary.Flux.integral_divergence_eq_normalFlux
#print axioms Boundary.Flux.integral_divergence_eq_normalFlux
#check Trace.C1.norm_outwardUnitNormal
#print axioms Trace.C1.norm_outwardUnitNormal
#check Trace.C1.traceLp_classical
#print axioms Trace.C1.traceLp_classical
#check Trace.C1.norm_atlasTraceLp_le
#print axioms Trace.C1.norm_atlasTraceLp_le
