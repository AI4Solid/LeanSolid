module

public import LeanSolid.Constitutive.Hyperelasticity.Ericksen.C2Deformation.Definitions
import LeanSolid.Constitutive.Hyperelasticity.Ericksen.Spatial.Expansion
import LeanSolid.Math.Calculus.Theorems
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum

/-! # The stress and residual for first-order spatial metrics -/

@[expose] public section

noncomputable section
namespace LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial

open LeanSolid.Math LeanSolid.ContinuumMechanics
open LeanSolid.ContinuumMechanics.Hyperelasticity
open Spatial.Representation.Finite
open scoped ContDiff Matrix.Norms.Operator Topology Matrix
open Filter

variable {D : Set V} {c : V → Mat} {x : V}

private theorem metric_diff_c1 (hc : IsMetricC1On D c) (hx : x ∈ D) (i j : Fin 3) :
    DifferentiableAt ℝ (fun y => c y i j) x :=
  ((hc.2.2 i j).contDiffAt (hc.1.mem_nhds hx)).differentiableAt (by norm_num)

private theorem trace_diff_c1 (hc : IsMetricC1On D c) (hx : x ∈ D) :
    DifferentiableAt ℝ (fun y => (c y).trace) x := by
  change DifferentiableAt ℝ (fun y => ∑ i, c y i i) x
  exact DifferentiableAt.fun_sum fun i _ => metric_diff_c1 hc hx i i

private theorem det_diff_c1 (hc : IsMetricC1On D c) (hx : x ∈ D) :
    DifferentiableAt ℝ (fun y => invariant₃ (c y)) x := by
  have h := metric_diff_c1 hc hx
  simp only [invariant₃, Matrix.det_fin_three]
  fun_prop (disch := apply h)

private theorem invariants_diff_c1 (hc : IsMetricC1On D c) (hx : x ∈ D) :
    DifferentiableAt ℝ (fun y => principalInvariants (c y)) x := by
  apply differentiableAt_pi.mpr
  intro n
  fin_cases n
  · exact trace_diff_c1 hc hx
  · have ha : DifferentiableAt ℝ (fun y => (c y * c y).trace) x := by
      change DifferentiableAt ℝ (fun y => ∑ i, ∑ j, c y i j * c y j i) x
      exact DifferentiableAt.fun_sum fun i _ => DifferentiableAt.fun_sum fun j _ =>
        (metric_diff_c1 hc hx i j).mul (metric_diff_c1 hc hx j i)
    change DifferentiableAt ℝ (fun y => ((c y).trace ^ 2 - (c y * c y).trace) / 2) x
    simp only [div_eq_mul_inv]
    exact (((trace_diff_c1 hc hx).pow 2).sub ha).mul (differentiableAt_const (c := (2 : ℝ)⁻¹))
  · exact det_diff_c1 hc hx

private theorem flux_diff_c1 (hc : IsMetricC1On D c) (hx : x ∈ D) (n i j : Fin 3) :
    DifferentiableAt ℝ (fun y => fluxCoeff (c y) n i j) x := by
  have hρ : DifferentiableAt ℝ (fun y => densityRatio (c y)) x :=
    (det_diff_c1 hc hx).sqrt (hc.2.1 x hx).det_pos.ne'
  have hg (r s : Fin 3) :
      DifferentiableAt ℝ (fun y => invariantGradient (c y) (Pi.single n 1) r s) x := by
    have ht := trace_diff_c1 hc hx
    have ha := adjugate_diff (a := c) (metric_diff_c1 hc hx) s r
    have hm := metric_diff_c1 hc hx s r
    simp only [invariantGradient, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul]
    fun_prop
  change DifferentiableAt ℝ (fun y => densityRatio (c y) *
    ∑ k, invariantGradient (c y) (Pi.single n 1) i k * c y k j) x
  exact hρ.mul (DifferentiableAt.fun_sum fun k _ => (hg i k).mul (metric_diff_c1 hc hx k j))

private theorem entries_c2_metric_c1 {D : Set V} {c : V → Mat} {W : V → ℝ}
    (hc : IsMetricC1On D c) (hw : SpatialLaw 2 W) {x : V} (hx : x ∈ D) (i j : Fin 3) :
    (fun y => spatialStress W c y i j) =ᶠ[𝓝 x] fun y =>
      (-2 : ℝ) * ∑ n, partialDeriv W n (principalInvariants (c y)) * fluxCoeff (c y) n i j := by
  filter_upwards [hc.1.mem_nhds hx] with y hy
  simp only [spatialStress, stress_c1 (hc.2.1 y hy) (hw.lower (by decide : 1 ≤ 2)),
    Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]

theorem stress_diff_c2_metric_c1 {D : Set V} {c : V → Mat} {W : V → ℝ}
    (hc : IsMetricC1On D c) (hw : SpatialLaw 2 W) {x : V} (hx : x ∈ D)
    (i j : Fin 3) :
    DifferentiableAt ℝ (fun y => spatialStress W c y i j) x := by
  apply DifferentiableAt.congr_of_eventuallyEq _ (entries_c2_metric_c1 hc hw hx i j)
  apply DifferentiableAt.const_mul
  have hu (n : Fin 3) := (partial_diff_at (hw.at_metric (hc.2.1 x hx)) n).comp x (invariants_diff_c1 hc hx)
  exact sum_product_diff hu (fun n => flux_diff_c1 hc hx n i j)

private theorem divergence_c2_metric_c1 {D : Set V} {c : V → Mat} {W : V → ℝ}
    (hc : IsMetricC1On D c) (hw : SpatialLaw 2 W) {x : V} (hx : x ∈ D) :
    tensorDivergence (spatialStress W c) x = (-2 : ℝ) • paperResidual W c x := by
  let s := fun y => principalInvariants (c y)
  let u := fun n y => partialDeriv W n (s y)
  have hs : DifferentiableAt ℝ s x := invariants_diff_c1 hc hx
  have hu' (n : Fin 3) := (partial_diff_at (hw.at_metric (hc.2.1 x hx)) n).comp x hs
  have hu : ∀ n, DifferentiableAt ℝ (u n) x := hu'
  have hgrad (n : Fin 3) : coordinateGradient (u n) x =
      ∑ m, partialDeriv (partialDeriv W n) m (s x) •
        coordinateGradient (fun y => s y m) x :=
    chain_coordinate hs (partial_diff_at (hw.at_metric (hc.2.1 x hx)) n)
  rw [divergence_products (B := fun n y => fluxCoeff (c y) n)
    (-2) hu (flux_diff_c1 hc hx) (entries_c2_metric_c1 hc hw hx)]
  simp only [hgrad, Matrix.mulVec_sum, Matrix.mulVec_smul]
  rfl

theorem spatial_equilibrium_iff_residual_of_metric_c1 {D : Set V} {c : V → Mat} {W : V → ℝ}
    (hc : IsMetricC1On D c) (hw : SpatialLaw 2 W) :
    IsSpatialEquilibriumOn D (spatialStress W c) 0 ↔
      ∀ x ∈ D, paperResidual W c x = 0 := by
  constructor
  · intro he x hx
    have hz := he.2.2 x hx
    rw [Pi.zero_apply, add_zero, divergence_c2_metric_c1 hc hw hx] at hz
    exact (smul_eq_zero.mp hz).resolve_left (by norm_num)
  · intro he
    refine ⟨hc.1, fun i j x hx => (stress_diff_c2_metric_c1 hc hw hx i j).differentiableWithinAt,
      fun x hx => ?_⟩
    rw [divergence_c2_metric_c1 hc hw hx, he x hx, smul_zero, Pi.zero_apply, add_zero]

end LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial
