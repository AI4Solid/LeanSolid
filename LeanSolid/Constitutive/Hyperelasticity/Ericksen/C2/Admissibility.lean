module

public import LeanSolid.Constitutive.Hyperelasticity.Ericksen.C2.Balance
public import LeanSolid.Constitutive.Hyperelasticity.Ericksen.Spatial.Classification.Constant
public import LeanSolid.Constitutive.Hyperelasticity.Ericksen.FiniteTests
import LeanSolid.Math.Calculus.Theorems

/-! # Spatial admissibility and the finite tests -/

@[expose] public section

noncomputable section
namespace LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial.Classification

open LeanSolid.Math LeanSolid.ContinuumMechanics
open LeanSolid.ContinuumMechanics.Hyperelasticity
open Spatial.Representation.Finite
open FiniteTests
open scoped ContDiff Matrix.Norms.Operator Topology Matrix
open Filter

theorem paper_coefficients_c2_iff {D : Set V} {c : V → Mat} {x : V}
    (hc : IsMetricOn D c) (hx : x ∈ D) :
    (∀ W : V → ℝ, SpatialLaw 2 W → paperResidual W c x = 0) ↔
      (∀ n, tensorDivergence (fun y => fluxCoeff (c y) n) x = 0) ∧
      (∀ n m, mixedTerm c x n m + mixedTerm c x m n = 0) := by
  constructor
  · intro h
    exact (paper_coefficients_iff hc hx).mp (fun W hw => h W (spatial_finite hw 2))
  · rintro ⟨hd, hm⟩ W hw
    rw [residual_second hd,
      hessian_contraction_zero (partial_partial_comm_at (hw.at_metric (hc.2.1 x hx))) hm, smul_zero]

theorem spatial_tests_iff_c2 {D : Set V} {c : V → Mat} (hc : IsMetricOn D c) :
    SpatialTestsOn D c ↔
      ∀ W : V → ℝ, SpatialLaw 2 W → IsSpatialEquilibriumOn D (spatialStress W c) 0 := by
  constructor
  · intro h W hw
    apply (spatial_equilibrium_iff_residual_c2 hc hw).mpr
    intro x hx
    exact residual_of_tests hc h hx (hw.at_metric (hc.2.1 x hx))
  · intro h
    exact ⟨fun n => h _ (spatial_finite (coordinate_energy n) 2),
      fun n m _ => h _ (spatial_finite (product_energy n m) 2)⟩

theorem admissible_c2_iff_equilibrium {D : Set V} {c : V → Mat} :
    IsAdmissibleC2On D c ↔ IsMetricOn D c ∧ IsFlatOn D c ∧
      ∀ W : V → ℝ, SpatialLaw 2 W → IsSpatialEquilibriumOn D (spatialStress W c) 0 := by
  constructor
  · rintro ⟨hc, hf, hr⟩
    exact ⟨hc, hf, fun W hw => (spatial_equilibrium_iff_residual_c2 hc hw).mpr (hr W hw)⟩
  · rintro ⟨hc, hf, he⟩
    exact ⟨hc, hf, fun W hw => (spatial_equilibrium_iff_residual_c2 hc hw).mp (he W hw)⟩

theorem admissible_c2_iff_tests {D : Set V} {c : V → Mat} :
    IsAdmissibleC2On D c ↔ IsMetricOn D c ∧ IsFlatOn D c ∧ SpatialTestsOn D c := by
  rw [admissible_c2_iff_equilibrium]
  constructor
  · rintro ⟨hc, hf, he⟩
    exact ⟨hc, hf, (spatial_tests_iff_c2 hc).mpr he⟩
  · rintro ⟨hc, hf, he⟩
    exact ⟨hc, hf, (spatial_tests_iff_c2 hc).mp he⟩

theorem admissible_c2_iff_smooth {D : Set V} {c : V → Mat} :
    IsAdmissibleC2On D c ↔ IsAdmissibleOn D c := by
  constructor
  · rintro ⟨hc, hf, hr⟩
    exact ⟨hc, hf, fun W hw => hr W (spatial_finite hw 2)⟩
  · rintro ⟨hc, hf, hr⟩
    refine ⟨hc, hf, fun W hw x hx => ?_⟩
    exact (paper_coefficients_c2_iff hc hx).mpr
      ((paper_coefficients_iff hc hx).mp (fun Z hz => hr Z hz x hx)) W hw

theorem admissible_c2_locally_constant {D : Set V} {c : V → Mat} {x : V}
    (h : IsAdmissibleC2On D c) (hx : x ∈ D) :
    ∃ r : ℝ, 0 < r ∧ Metric.ball x r ⊆ D ∧ ∀ y ∈ Metric.ball x r, c y = c x := by
  exact admissible_locally_constant (admissible_c2_iff_smooth.mp h) hx

theorem admissible_c2_iff_constant {D : Set V} {c : V → Mat}
    (ho : IsOpen D) (hd : IsConnected D) :
    IsAdmissibleC2On D c ↔ ∃ a : Mat, a.PosDef ∧ ∀ y ∈ D, c y = a := by
  exact admissible_c2_iff_smooth.trans (admissible_iff_constant ho hd)

theorem invariant₃_constant_c2 {D : Set V} {c : V → Mat}
    (hd : IsConnected D) (h : IsAdmissibleC2On D c) :
    ∃ d : ℝ, 0 < d ∧ ∀ y ∈ D, invariant₃ (c y) = d := by
  exact invariant₃_constant hd (admissible_c2_iff_smooth.mp h)

end LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial.Classification
