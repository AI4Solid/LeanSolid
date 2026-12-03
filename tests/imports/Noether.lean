module

import LeanSolid.Noether

open LeanSolid.Math LeanSolid.Noether
open scoped Matrix

#check LeanSolid.Noether.fixedCoordinateRate_of_movingField
#check LeanSolid.Noether.hasDerivAt_jacobian_affine
#check LeanSolid.Noether.exists_transformedField_with_rate
#check LeanSolid.Noether.exists_transformedField_near_compact
#check LeanSolid.Noether.exists_transformedField_higherOrder_action
#check LeanSolid.Noether.exists_transformedField_higherOrder_conservation
#check LeanSolid.Noether.higherOrder_conservation_of_movingAction
#check LeanSolid.Noether.higherOrder_conservation_in_parameter_directions
#check LeanSolid.Noether.linearIndependent_parameter_fieldRates
#check LeanSolid.Noether.finrank_parameterFieldRate_range
#check LeanSolid.Noether.exists_basis_of_higherOrder_conservation_multipliers
#check LeanSolid.Noether.exists_basis_of_higherOrder_conservation_in_group_chart
#check LeanSolid.Noether.parameterFieldRate_mem_ker_iff_groupCurve_fixes_graph
#check LeanSolid.Noether.exists_localOneParameter_of_lieGroup
#check LeanSolid.Noether.parameterFieldRate_mem_ker_iff_groupChart_fixes_graph
#check LeanSolid.Noether.exists_transformedField_of_groupChart
#check LeanSolid.Noether.exists_basis_of_higherOrder_conservation_of_graph_orbit
#check LeanSolid.Noether.eventually_mem_graph_of_tangent_ODE
#check LeanSolid.Noether.parameterFieldRate_mem_ker_iff_groupChart_fixes_graph_germ
#check LeanSolid.Noether.exists_basis_of_higherOrder_conservation_mod_graphPreserving
#check LeanSolid.Noether.exists_familyParameterFieldRate_basis
#check LeanSolid.Noether.exists_family_basis_of_higherOrder_conservation_multipliers
#check LeanSolid.Noether.exists_family_noether_currents_of_graph_orbits
#check LeanSolid.Noether.local_density_invariance_of_coordinateFamily_germ
#check LeanSolid.Noether.mem_ker_familyParameterFieldRateMap_iff_preserves_graphs
#check LeanSolid.Noether.parameterFieldRate_mem_ker_iff_additiveAction_fixes_graph
#check LeanSolid.Noether.higherOrder_conservation_with_independent_multipliers
#check LeanSolid.Noether.fieldRate_eq_zero_iff_additiveAction_fixes_field
#check LeanSolid.Noether.linearIndependent_fieldRates_of_additiveAction
#check LeanSolid.Noether.fieldRate_eq_zero_of_preserves_graph
#check LeanSolid.Noether.transformedField_eq_base_of_zero_rate_additiveAction
#check LeanSolid.Noether.linearIndependent_fieldRates_of_additiveAction_on_graph
#check LeanSolid.Noether.transport_divergence_eq_zero_of_zero_fieldRate
#check LeanSolid.Noether.transformedField_eventuallyEq
#check LeanSolid.Noether.movingAction_eventuallyEq_of_field_germs
#check LeanSolid.Math.hasDerivAt_iteratedPartial_family_at
#check LeanSolid.Noether.hasDerivAt_movingAction_on
#check LeanSolid.Math.contDiffAt_higherOrderDensity_family
#check LeanSolid.Noether.eventually_coordinateFamily_changeOfVariables
#check LeanSolid.Noether.hasDerivAt_coordinateFamily_jacobian
#check LeanSolid.Noether.local_density_invariance_of_smooth_coordinateFamily
#check LeanSolid.Noether.local_density_invariance_of_movingAction
#check LeanSolid.Noether.fixedDensityRate_of_jet_rate
#check LeanSolid.Math.hasDerivAt_iteratedPartial_family
#check LeanSolid.Math.hasDerivAt_iteratedPartial_movingPoint
#check LeanSolid.Math.hasDerivAt_higherOrderDensity_family
#check LeanSolid.Noether.fixedDensityRate_of_smooth_field
#check LeanSolid.Noether.fieldRate_eq_neg_fixedCoordinateVariation
#check LeanSolid.Noether.firstOrderNoether_of_density_invariance
#check LeanSolid.Noether.higherOrderNoether_of_local_invariance
#check LeanSolid.Noether.generator_pairing_eq_divergence_of_adjoint_identity

-- A scalar field on three-dimensional space has one field component.
example (L : FirstOrderState 3 1 → ℝ) (u v : Vector 3 → Vector 1)
    (ξ : Vector 3 → Vector 3)
    (hW : Differentiable ℝ (fun x => L (firstOrderState u x)))
    (hP : ∀ i j, Differentiable ℝ (fun x => firstOrderGradientDerivative L u x i j))
    (hv : ∀ i, Differentiable ℝ (fun x => v x i))
    (hξ : ∀ i, Differentiable ℝ (fun x => ξ x i)) (x : Vector 3)
    (hinv : coordinateDivergence (fun y => L (firstOrderState u y) • ξ y) x =
      v x ⬝ᵥ firstOrderFieldDerivative L u x +
        fieldGradientPair (firstOrderGradientDerivative L u x) (fieldGradient v x))
    (hEL : firstOrderFieldDerivative L u x -
      fieldGradientDivergence (firstOrderGradientDerivative L u) x = 0) :
    coordinateDivergence (current (fun y => L (firstOrderState u y))
      (firstOrderGradientDerivative L u) v ξ) x = 0 := by
  rw [firstOrderNoether_of_local_invariance L u v ξ hW hP hv hξ x hinv, hEL, dotProduct_zero]
