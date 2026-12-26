module

public import LeanSolid.Constitutive.Hyperelasticity.Ericksen.C2Deformation.Configuration

/-! # Classical spatial admissibility recovered from universality -/

@[expose] public section

noncomputable section
namespace LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial

open LeanSolid.Math LeanSolid.ContinuumMechanics
open LeanSolid.ContinuumMechanics.Hyperelasticity
open Spatial.Representation.Finite
open scoped ContDiff Matrix.Norms.Operator Topology Matrix
open Filter

theorem universal_c2_iff_admissible_of_chart_c2 {U : Set V} {χ ψ : V → V}
    (hχ : IsDeformationC2On U χ) (hp : IsInverseChartC2 U χ ψ) :
    IsUniversalC2On U χ ↔ IsAdmissibleC2On (χ '' U) (spatialMetric ψ) := by
  constructor
  · intro hu
    have hχ' : IsDeformationOn U χ :=
      ⟨(contDiffOn_infty_of_universal_c2 hp.1 hχ hu).of_le (by simp), hχ.2⟩
    have hInv := inverse_chart_of_injOn hp.1 hχ' hp.2.2.1.1.injOn
    have hp' : IsInverseChart U χ ψ := by
      refine ⟨hp.1, hp.2.1, hp.2.2.1, hInv.2.2.2.congr ?_⟩
      rintro _ ⟨Y, hy, rfl⟩
      exact (hp.2.2.1.1 hy).trans (hInv.2.2.1.1 hy).symm
    exact (universal_c2_iff_admissible_chart hχ' hp').mp hu
  · intro ha
    exact (universal_c2_iff_residuals_of_chart_c2 hχ hp).mpr ha.2.2

end LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial
