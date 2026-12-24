module

public import LeanSolid.Constitutive.Hyperelasticity.Ericksen.C2Deformation.MetricBalance
public import LeanSolid.Constitutive.Hyperelasticity.Ericksen.C2Deformation.Inverse
import LeanSolid.Constitutive.Hyperelasticity.Ericksen.Spatial.Universal
import LeanSolid.ContinuumMechanics.PiolaFlux
import Mathlib.Tactic.NormNum

/-! # Strong balance on second-order inverse charts -/

@[expose] public section

noncomputable section
namespace LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial

open LeanSolid.Math LeanSolid.ContinuumMechanics
open LeanSolid.ContinuumMechanics.Hyperelasticity
open Spatial.Representation.Finite
open scoped ContDiff Matrix.Norms.Operator Topology Matrix
open Filter

theorem flux_local_c2 {U D : Set V} {χ v : V → V} {X : V}
    (ho : IsOpen U) (hχ : IsDeformationC2On U χ) (hx : X ∈ U)
    (hd : IsOpen D) (hy : χ X ∈ D) (hv : DifferentiableOn ℝ v D) :
    DifferentiableAt ℝ (piolaFlux χ v) X ∧
      spatialDivergence (piolaFlux χ v) X =
        jacobian (deformationGradient χ X) * spatialDivergence v (χ X) := by
  obtain ⟨f, hf, hf₂, _⟩ := cutoff ho hx χ
  obtain ⟨g, hg, _, hg₁⟩ := cutoff hd hy v
  have h₂ := contDiff_pi.mp (hf₂ hχ.1)
  have h₁ := hg₁ hv
  have he := flux_congr (hχ.1.continuousOn.continuousAt (ho.mem_nhds hx)) hf hg
  constructor
  · apply DifferentiableAt.congr_of_eventuallyEq _ he
    exact differentiableAt_pi.mpr fun j => differentiable_piolaFlux_component f g h₂ h₁ j X
  · unfold spatialDivergence
    rw [gradient_congr he, gradient_congr hf, gradient_congr hg, hf.eq_of_nhds]
    exact spatialDivergence_piolaFlux f g h₂ h₁ X

private theorem piola_pullback_c1_of_chart {U : Set V} {χ ψ : V → V} {W : V → ℝ} {X : V}
    (hχ : IsDeformationC2On U χ) (hp : IsInverseChartC2 U χ ψ)
    (hw : SpatialLaw 1 W) (hx : X ∈ U) :
    piolaField (W ∘ reciprocalTriple) χ X =
      firstPiola (deformationGradient χ X) (spatialStress W (spatialMetric ψ) (χ X)) := by
  have hj := (hχ.2 X hx).ne'
  rw [spatialStress, metric_at_image_c2 hχ hp hx, stress_transform_c1 (hχ.2 X hx) hw,
    piolaField, firstPiola, cauchyFromPiola, Matrix.smul_mul, Matrix.mul_assoc,
    ← Matrix.transpose_mul, Matrix.adjugate_mul, Matrix.transpose_smul, Matrix.transpose_one,
    Matrix.mul_smul, mul_one, smul_smul,
    show (deformationGradient χ X).det = jacobian (deformationGradient χ X) by rfl,
    inv_mul_cancel₀ hj, one_smul]

private theorem piola_row_c2_of_chart {U : Set V} {χ ψ : V → V} {W : V → ℝ} {X : V}
    (hχ : IsDeformationC2On U χ) (hp : IsInverseChartC2 U χ ψ)
    (hw : SpatialLaw 2 W) (hx : X ∈ U) (i : Fin 3) :
    (fun Y => piolaField (W ∘ reciprocalTriple) χ Y i) =ᶠ[𝓝 X]
      piolaFlux χ (fun y => spatialStress W (spatialMetric ψ) y i) := by
  filter_upwards [hp.1.mem_nhds hx] with Y hy
  rw [piola_pullback_c1_of_chart hχ hp (hw.lower (by decide)) hy]
  funext j
  simp only [firstPiola, Matrix.mul_apply, Matrix.transpose_apply, piolaFlux,
    Matrix.mulVec, dotProduct, mul_comm]

private theorem piola_row_balance_c2_of_chart {U : Set V} {χ ψ : V → V} {W : V → ℝ} {X : V}
    (hχ : IsDeformationC2On U χ) (hp : IsInverseChartC2 U χ ψ)
    (hw : SpatialLaw 2 W) (hx : X ∈ U) (i : Fin 3) :
    DifferentiableAt ℝ (fun Y => piolaField (W ∘ reciprocalTriple) χ Y i) X ∧
    spatialDivergence (fun Y => piolaField (W ∘ reciprocalTriple) χ Y i) X =
      jacobian (deformationGradient χ X) *
        spatialDivergence (fun y => spatialStress W (spatialMetric ψ) y i) (χ X) := by
  have hc := metric_c1_of_inverse_chart_c2 hχ hp
  have hd : DifferentiableOn ℝ (fun y => spatialStress W (spatialMetric ψ) y i) (χ '' U) :=
    fun y hy => (differentiableAt_pi.mpr (stress_diff_c2_metric_c1 hc hw hy i)).differentiableWithinAt
  have hf := flux_local_c2 hp.1 hχ hx hp.2.1 (Set.mem_image_of_mem χ hx) hd
  have hr := piola_row_c2_of_chart hχ hp hw hx i
  refine ⟨hf.1.congr_of_eventuallyEq hr, ?_⟩
  unfold spatialDivergence
  rw [gradient_congr hr]
  exact hf.2

theorem divergence_transform_of_chart_c2 {U : Set V} {χ ψ : V → V} {W : V → ℝ} {X : V}
    (hχ : IsDeformationC2On U χ) (hp : IsInverseChartC2 U χ ψ)
    (hw : SpatialLaw 2 W) (hx : X ∈ U) :
    tensorDivergence (piolaField (W ∘ reciprocalTriple) χ) X =
      jacobian (deformationGradient χ X) •
        tensorDivergence (spatialStress W (spatialMetric ψ)) (χ X) := by
  funext i
  exact (piola_row_balance_c2_of_chart hχ hp hw hx i).2

theorem equilibrium_iff_of_chart_c2 {U : Set V} {χ ψ : V → V} {W : V → ℝ}
    (hχ : IsDeformationC2On U χ) (hp : IsInverseChartC2 U χ ψ) (hw : SpatialLaw 2 W) :
    IsReferenceEquilibriumOn U (piolaField (W ∘ reciprocalTriple) χ) 0 ↔
      IsSpatialEquilibriumOn (χ '' U) (spatialStress W (spatialMetric ψ)) 0 := by
  constructor
  · intro he
    refine ⟨hp.2.1, fun i j y hy =>
      (stress_diff_c2_metric_c1 (metric_c1_of_inverse_chart_c2 hχ hp) hw hy i j).differentiableWithinAt, ?_⟩
    rintro _ ⟨Y, hy, rfl⟩
    have hz := he.2.2 Y hy
    rw [Pi.zero_apply, add_zero, divergence_transform_of_chart_c2 hχ hp hw hy] at hz
    rw [Pi.zero_apply, add_zero]
    exact (smul_eq_zero.mp hz).resolve_left (hχ.2 Y hy).ne'
  · intro he
    refine ⟨hp.1, fun i j Y hy => (differentiableAt_pi.mp
      (piola_row_balance_c2_of_chart hχ hp hw hy i).1 j).differentiableWithinAt, ?_⟩
    intro Y hy
    have hz := he.2.2 (χ Y) (Set.mem_image_of_mem χ hy)
    rw [Pi.zero_apply, add_zero] at hz
    rw [Pi.zero_apply, add_zero, divergence_transform_of_chart_c2 hχ hp hw hy, hz, smul_zero]

theorem material_equilibrium_iff_of_chart_c2 {U : Set V} {χ ψ : V → V} {W : V → ℝ}
    (hχ : IsDeformationC2On U χ) (hp : IsInverseChartC2 U χ ψ) (hw : MaterialLaw 2 W) :
    IsReferenceEquilibriumOn U (piolaField W χ) 0 ↔
      IsSpatialEquilibriumOn (χ '' U)
        (spatialStress (W ∘ reciprocalTriple) (spatialMetric ψ)) 0 := by
  have he := equilibrium_iff_of_chart_c2 hχ hp ((material_energy_iff_c2 W).mp hw)
  have hs : Set.EqOn (piolaField ((W ∘ reciprocalTriple) ∘ reciprocalTriple) χ)
      (piolaField W χ) U := fun X hx => piola_twice W (hχ.2 X hx)
  exact ⟨fun h => he.mp (equilibrium_congr hs.symm h),
    fun h => equilibrium_congr hs (he.mpr h)⟩

theorem universal_c2_iff_residuals_of_chart_c2 {U : Set V} {χ ψ : V → V}
    (hχ : IsDeformationC2On U χ) (hp : IsInverseChartC2 U χ ψ) :
    IsUniversalC2On U χ ↔
      ∀ W : V → ℝ, SpatialLaw 2 W →
        ∀ x ∈ χ '' U, paperResidual W (spatialMetric ψ) x = 0 := by
  have hc := metric_c1_of_inverse_chart_c2 hχ hp
  constructor
  · intro hu W hw
    exact (spatial_equilibrium_iff_residual_of_metric_c1 hc hw).mp
      ((equilibrium_iff_of_chart_c2 hχ hp hw).mp (hu _ ((reciprocal_iff 2 W).mp hw)))
  · intro hr W hw
    have ht := (material_energy_iff_c2 W).mp hw
    exact (material_equilibrium_iff_of_chart_c2 hχ hp hw).mpr
      ((spatial_equilibrium_iff_residual_of_metric_c1 hc ht).mpr (hr _ ht))

end LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial
