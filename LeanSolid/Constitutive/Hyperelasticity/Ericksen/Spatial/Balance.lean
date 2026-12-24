module

public import LeanSolid.Constitutive.Hyperelasticity.Ericksen.Spatial.Expansion
public import LeanSolid.ContinuumMechanics.PiolaFlux
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
namespace LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial

open LeanSolid.Math LeanSolid.ContinuumMechanics
open LeanSolid.ContinuumMechanics.Hyperelasticity
open scoped ContDiff

variable {Ω U D : Set V} {χ ψ : V → V} {X x : V}
variable {W : V → ℝ} {c : V → Mat} {F : Mat}
open Filter
open scoped Topology Matrix

/-- A representative of a germ obtained by multiplying by a smooth cutoff. -/
theorem cutoff (ho : IsOpen D) (hx : x ∈ D) (f : V → V) :
    ∃ g : V → V, f =ᶠ[𝓝 x] g ∧
      (ContDiffOn ℝ 2 f D → ContDiff ℝ 2 g) ∧
      (DifferentiableOn ℝ f D → Differentiable ℝ g) := by
  obtain ⟨r, hr, hD⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hx)
  let b : ContDiffBump x := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  let g := fun y => b y • f y
  have hz (y : V) (hy : y ∉ D) : g =ᶠ[𝓝 y] 0 := by
    have hn : y ∉ tsupport b := by
      rw [b.tsupport_eq]
      exact fun h => hy (hD h)
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hn] with z hz
    simp only [g, hz, Pi.zero_apply, zero_smul]
  refine ⟨g, ?_, ?_, ?_⟩
  · filter_upwards [b.eventuallyEq_one] with y hy
    simp only [g, hy, Pi.one_apply, one_smul]
  · intro hf
    apply contDiff_iff_contDiffAt.mpr
    intro y
    by_cases hy : y ∈ D
    · exact b.contDiffAt.smul (hf.contDiffAt (ho.mem_nhds hy))
    · exact (contDiffAt_const (c := (0 : V))).congr_of_eventuallyEq (hz y hy)
  · intro hf y
    by_cases hy : y ∈ D
    · have hb : ContDiffAt ℝ 1 b y := b.contDiffAt
      exact (hb.differentiableAt one_ne_zero).smul (hf.differentiableAt (ho.mem_nhds hy))
    · exact (differentiableAt_const (c := (0 : V))).congr_of_eventuallyEq (hz y hy)

theorem gradient_congr {f g : V → V} (h : f =ᶠ[𝓝 x] g) :
    deformationGradient f x = deformationGradient g x := by
  ext i j
  exact partial_congr_at (f := fun y => f y i) (g := fun y => g y i)
    (h.mono fun _ he => congrFun he i) j

theorem flux_congr {v w : V → V} (hχ : ContinuousAt χ X)
    (he : χ =ᶠ[𝓝 X] ψ) (hv : v =ᶠ[𝓝 (χ X)] w) :
    piolaFlux χ v =ᶠ[𝓝 X] piolaFlux ψ w := by
  filter_upwards [he.eventuallyEq_nhds, hχ.eventually hv] with Y hy hw
  change v (χ Y) = w (χ Y) at hw
  rw [piolaFlux, piolaFlux, gradient_congr hy, hw, hy.eq_of_nhds]

theorem flux_local (ho : IsOpen U) (hχ : IsDeformationOn U χ) (hx : X ∈ U)
    {v : V → V} (hd : IsOpen D) (hy : χ X ∈ D) (hv : DifferentiableOn ℝ v D) :
    DifferentiableAt ℝ (piolaFlux χ v) X ∧
    spatialDivergence (piolaFlux χ v) X =
      jacobian (deformationGradient χ X) * spatialDivergence v (χ X) := by
  obtain ⟨f, hf, hf₂, _⟩ := cutoff ho hx χ
  obtain ⟨g, hg, _, hg₁⟩ := cutoff hd hy v
  have h₂ := contDiff_pi.mp (hf₂ (hχ.1.of_le (by norm_num)))
  have h₁ := hg₁ hv
  have he := flux_congr (hχ.1.continuousOn.continuousAt (ho.mem_nhds hx)) hf hg
  constructor
  · apply DifferentiableAt.congr_of_eventuallyEq _ he
    exact differentiableAt_pi.mpr fun j => differentiable_piolaFlux_component f g h₂ h₁ j X
  · unfold spatialDivergence
    rw [gradient_congr he, gradient_congr hf, gradient_congr hg, hf.eq_of_nhds]
    exact spatialDivergence_piolaFlux f g h₂ h₁ X

theorem piola_pullback (hχ : IsDeformationOn U χ) (hp : IsInverseChart U χ ψ)
    (hw : IsSpatialEnergy W) (hx : X ∈ U) :
    piolaField (W ∘ reciprocalTriple) χ X =
      firstPiola (deformationGradient χ X) (spatialStress W (spatialMetric ψ) (χ X)) := by
  have hj := (hχ.2 X hx).ne'
  rw [spatialStress, metric_at_image hχ hp hx, stress_transform (hχ.2 X hx) hw,
    piolaField, firstPiola, cauchyFromPiola, Matrix.smul_mul, Matrix.mul_assoc,
    ← Matrix.transpose_mul, Matrix.adjugate_mul, Matrix.transpose_smul, Matrix.transpose_one,
    Matrix.mul_smul, mul_one, smul_smul, show (deformationGradient χ X).det = jacobian (deformationGradient χ X) by rfl, inv_mul_cancel₀ hj, one_smul]

theorem piola_row (hχ : IsDeformationOn U χ) (hp : IsInverseChart U χ ψ)
    (hw : IsSpatialEnergy W) (hx : X ∈ U) (i : Fin 3) :
    (fun Y => piolaField (W ∘ reciprocalTriple) χ Y i) =ᶠ[𝓝 X]
      piolaFlux χ (fun y => spatialStress W (spatialMetric ψ) y i) := by
  filter_upwards [hp.1.mem_nhds hx] with Y hy
  rw [piola_pullback hχ hp hw hy]
  funext j
  simp only [firstPiola, Matrix.mul_apply, Matrix.transpose_apply, piolaFlux,
    Matrix.mulVec, dotProduct, mul_comm]

theorem spatial_row_diff (hc : IsMetricOn D c) (hw : IsSpatialEnergy W) (i : Fin 3) :
    DifferentiableOn ℝ (fun y => spatialStress W c y i) D := by
  intro y hy
  exact (differentiableAt_pi.mpr (stress_diff hc hw hy i)).differentiableWithinAt

theorem piola_diff (hχ : IsDeformationOn U χ) (hp : IsInverseChart U χ ψ)
    (hw : IsSpatialEnergy W) (i j : Fin 3) :
    DifferentiableOn ℝ (fun Y => piolaField (W ∘ reciprocalTriple) χ Y i j) U := by
  intro Y hy
  have h := flux_local hp.1 hχ hy hp.2.1 (Set.mem_image_of_mem χ hy)
    (spatial_row_diff (metric_regular hχ hp) hw i)
  exact (differentiableAt_pi.mp (h.1.congr_of_eventuallyEq (piola_row hχ hp hw hy i)) j).differentiableWithinAt

theorem divergence_transform (hχ : IsDeformationOn U χ) (hp : IsInverseChart U χ ψ)
    (hw : IsSpatialEnergy W) (hx : X ∈ U) :
    tensorDivergence (piolaField (W ∘ reciprocalTriple) χ) X =
      jacobian (deformationGradient χ X) •
        tensorDivergence (spatialStress W (spatialMetric ψ)) (χ X) := by
  funext i
  have h := flux_local hp.1 hχ hx hp.2.1 (Set.mem_image_of_mem χ hx)
    (spatial_row_diff (metric_regular hχ hp) hw i)
  change spatialDivergence (fun Y => piolaField (W ∘ reciprocalTriple) χ Y i) X = _
  unfold spatialDivergence
  rw [gradient_congr (piola_row hχ hp hw hx i)]
  exact h.2

theorem equilibrium_iff (hχ : IsDeformationOn U χ) (hp : IsInverseChart U χ ψ)
    (hw : IsSpatialEnergy W) :
    IsReferenceEquilibriumOn U (piolaField (W ∘ reciprocalTriple) χ) 0 ↔
      IsSpatialEquilibriumOn (χ '' U) (spatialStress W (spatialMetric ψ)) 0 := by
  constructor
  · intro he
    refine ⟨hp.2.1, fun i j y hy =>
      (stress_diff (metric_regular hχ hp) hw hy i j).differentiableWithinAt, ?_⟩
    rintro _ ⟨Y, hy, rfl⟩
    have hz := he.2.2 Y hy
    rw [Pi.zero_apply, add_zero, divergence_transform hχ hp hw hy] at hz
    rw [Pi.zero_apply, add_zero]
    exact (smul_eq_zero.mp hz).resolve_left (hχ.2 Y hy).ne'
  · intro he
    refine ⟨hp.1, piola_diff hχ hp hw, ?_⟩
    intro Y hy
    have hz := he.2.2 (χ Y) (Set.mem_image_of_mem χ hy)
    rw [Pi.zero_apply, add_zero] at hz
    rw [Pi.zero_apply, add_zero, divergence_transform hχ hp hw hy, hz, smul_zero]

end LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial
