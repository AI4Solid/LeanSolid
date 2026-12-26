module

public import LeanSolid.Constitutive.Hyperelasticity.Ericksen.C2.Laws
public import LeanSolid.Constitutive.Hyperelasticity.Ericksen.Spatial.Representation.Finite.Balance
import LeanSolid.Constitutive.Hyperelasticity.Ericksen.Spatial.Universal
import LeanSolid.ContinuumMechanics.PiolaFlux

/-! # Reference and spatial strong balance for a finite-order law -/

@[expose] public section

noncomputable section
namespace LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial

open LeanSolid.Math LeanSolid.ContinuumMechanics
open LeanSolid.ContinuumMechanics.Hyperelasticity
open Spatial.Representation.Finite
open scoped ContDiff Matrix.Norms.Operator Topology Matrix
open Filter

theorem piola_pullback_c1 {U : Set V} {χ ψ : V → V} {W : V → ℝ} {X : V}
    (hχ : IsDeformationOn U χ) (hp : IsInverseChart U χ ψ)
    (hw : SpatialLaw 1 W) (hx : X ∈ U) :
    piolaField (W ∘ reciprocalTriple) χ X =
      firstPiola (deformationGradient χ X) (spatialStress W (spatialMetric ψ) (χ X)) := by
  have hj := (hχ.2 X hx).ne'
  rw [spatialStress, metric_at_image hχ hp hx, stress_transform_c1 (hχ.2 X hx) hw,
    piolaField, firstPiola, cauchyFromPiola, Matrix.smul_mul, Matrix.mul_assoc,
    ← Matrix.transpose_mul, Matrix.adjugate_mul, Matrix.transpose_smul, Matrix.transpose_one,
    Matrix.mul_smul, mul_one, smul_smul,
    show (deformationGradient χ X).det = jacobian (deformationGradient χ X) by rfl,
    inv_mul_cancel₀ hj, one_smul]

private theorem piola_row_c2 {U : Set V} {χ ψ : V → V} {W : V → ℝ} {X : V}
    (hχ : IsDeformationOn U χ) (hp : IsInverseChart U χ ψ)
    (hw : SpatialLaw 2 W) (hx : X ∈ U) (i : Fin 3) :
    (fun Y => piolaField (W ∘ reciprocalTriple) χ Y i) =ᶠ[𝓝 X]
      piolaFlux χ (fun y => spatialStress W (spatialMetric ψ) y i) := by
  filter_upwards [hp.1.mem_nhds hx] with Y hy
  rw [piola_pullback_c1 hχ hp (hw.lower (by decide)) hy]
  funext j
  simp only [firstPiola, Matrix.mul_apply, Matrix.transpose_apply, piolaFlux,
    Matrix.mulVec, dotProduct, mul_comm]

private theorem piola_row_balance_c2 {U : Set V} {χ ψ : V → V} {W : V → ℝ} {X : V}
    (hχ : IsDeformationOn U χ) (hp : IsInverseChart U χ ψ)
    (hw : SpatialLaw 2 W) (hx : X ∈ U) (i : Fin 3) :
    DifferentiableAt ℝ (fun Y => piolaField (W ∘ reciprocalTriple) χ Y i) X ∧
    spatialDivergence (fun Y => piolaField (W ∘ reciprocalTriple) χ Y i) X =
      jacobian (deformationGradient χ X) *
        spatialDivergence (fun y => spatialStress W (spatialMetric ψ) y i) (χ X) := by
  have hc := metric_regular hχ hp
  have hd : DifferentiableOn ℝ (fun y => spatialStress W (spatialMetric ψ) y i) (χ '' U) :=
    fun y hy => (differentiableAt_pi.mpr (stress_diff_c2 hc hw hy i)).differentiableWithinAt
  have hf := flux_local hp.1 hχ hx hp.2.1 (Set.mem_image_of_mem χ hx) hd
  have hr := piola_row_c2 hχ hp hw hx i
  refine ⟨hf.1.congr_of_eventuallyEq hr, ?_⟩
  unfold spatialDivergence
  rw [gradient_congr hr]
  exact hf.2

theorem divergence_transform_c2 {U : Set V} {χ ψ : V → V} {W : V → ℝ} {X : V}
    (hχ : IsDeformationOn U χ) (hp : IsInverseChart U χ ψ)
    (hw : SpatialLaw 2 W) (hx : X ∈ U) :
    tensorDivergence (piolaField (W ∘ reciprocalTriple) χ) X =
      jacobian (deformationGradient χ X) •
        tensorDivergence (spatialStress W (spatialMetric ψ)) (χ X) := by
  funext i
  exact (piola_row_balance_c2 hχ hp hw hx i).2

theorem piola_diff_c2 {Ω : Set V} {χ : V → V} {W : V → ℝ}
    (ho : IsOpen Ω) (hχ : IsDeformationOn Ω χ) (hw : MaterialLaw 2 W)
    (i j : Fin 3) :
    DifferentiableOn ℝ (fun X => piolaField W χ X i j) Ω := by
  intro X hx
  obtain ⟨U, hsub, hX, ψ, hp⟩ := inverse_cover ho hχ X hx
  have hlocal := restrict_deformation hχ hsub
  have ht := (material_energy_iff_c2 W).mp hw
  have hd := (piola_row_balance_c2 hlocal hp ht hX i).1
  have he : (fun Y => piolaField W χ Y i j) =ᶠ[𝓝 X]
      fun Y => piolaField ((W ∘ reciprocalTriple) ∘ reciprocalTriple) χ Y i j := by
    filter_upwards [hp.1.mem_nhds hX] with Y hY
    exact congrArg (fun A : Mat => A i j) (piola_twice W (hlocal.2 Y hY)).symm
  exact ((differentiableAt_pi.mp hd j).congr_of_eventuallyEq he).differentiableWithinAt

theorem equilibrium_iff_c2 {U : Set V} {χ ψ : V → V} {W : V → ℝ}
    (hχ : IsDeformationOn U χ) (hp : IsInverseChart U χ ψ)
    (hw : SpatialLaw 2 W) :
    IsReferenceEquilibriumOn U (piolaField (W ∘ reciprocalTriple) χ) 0 ↔
      IsSpatialEquilibriumOn (χ '' U) (spatialStress W (spatialMetric ψ)) 0 := by
  constructor
  · intro he
    refine ⟨hp.2.1, fun i j y hy =>
      (stress_diff_c2 (metric_regular hχ hp) hw hy i j).differentiableWithinAt, ?_⟩
    rintro _ ⟨Y, hy, rfl⟩
    have hz := he.2.2 Y hy
    rw [Pi.zero_apply, add_zero, divergence_transform_c2 hχ hp hw hy] at hz
    rw [Pi.zero_apply, add_zero]
    exact (smul_eq_zero.mp hz).resolve_left (hχ.2 Y hy).ne'
  · intro he
    refine ⟨hp.1, piola_diff_c2 hp.1 hχ ((reciprocal_iff 2 W).mp hw), ?_⟩
    intro Y hy
    have hz := he.2.2 (χ Y) (Set.mem_image_of_mem χ hy)
    rw [Pi.zero_apply, add_zero] at hz
    rw [Pi.zero_apply, add_zero, divergence_transform_c2 hχ hp hw hy, hz, smul_zero]

theorem material_equilibrium_iff_c2 {U : Set V} {χ ψ : V → V} {W : V → ℝ}
    (hχ : IsDeformationOn U χ) (hp : IsInverseChart U χ ψ)
    (hw : MaterialLaw 2 W) :
    IsReferenceEquilibriumOn U (piolaField W χ) 0 ↔
      IsSpatialEquilibriumOn (χ '' U)
        (spatialStress (W ∘ reciprocalTriple) (spatialMetric ψ)) 0 := by
  have he := equilibrium_iff_c2 hχ hp ((material_energy_iff_c2 W).mp hw)
  have hs : Set.EqOn (piolaField ((W ∘ reciprocalTriple) ∘ reciprocalTriple) χ)
      (piolaField W χ) U := fun X hx => piola_twice W (hχ.2 X hx)
  exact ⟨fun h => he.mp (equilibrium_congr hs.symm h),
    fun h => equilibrium_congr hs (he.mpr h)⟩

theorem spatial_equilibrium_iff_residual_c2 {D : Set V} {c : V → Mat} {W : V → ℝ}
    (hc : IsMetricOn D c) (hw : SpatialLaw 2 W) :
    IsSpatialEquilibriumOn D (spatialStress W c) 0 ↔
      ∀ x ∈ D, paperResidual W c x = 0 := by
  rw [equilibrium_c2 hc hw]
  constructor
  · intro h x hx
    funext i
    exact (paperResidual_component hc hx W i).trans (h x hx i)
  · intro h x hx i
    exact (paperResidual_component hc hx W i).symm.trans (congrFun (h x hx) i)

end LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial
