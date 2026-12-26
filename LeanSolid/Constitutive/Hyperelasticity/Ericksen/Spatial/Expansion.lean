module

public import LeanSolid.Constitutive.Hyperelasticity.Ericksen.Spatial.Stress
import LeanSolid.Math.Calculus.Theorems
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FinCases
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

theorem metric_diff (hc : IsMetricOn D c) (hx : x ∈ D) (i j : Fin 3) :
    DifferentiableAt ℝ (fun y => c y i j) x :=
  ((hc.2.2 i j).contDiffAt (hc.1.mem_nhds hx)).differentiableAt (by norm_num)

theorem trace_diff (hc : IsMetricOn D c) (hx : x ∈ D) :
    DifferentiableAt ℝ (fun y => (c y).trace) x := by
  change DifferentiableAt ℝ (fun y => ∑ i, c y i i) x
  exact DifferentiableAt.fun_sum fun i _ => metric_diff hc hx i i

theorem det_diff (hc : IsMetricOn D c) (hx : x ∈ D) :
    DifferentiableAt ℝ (fun y => invariant₃ (c y)) x := by
  have h := metric_diff hc hx
  simp only [invariant₃, Matrix.det_fin_three]
  fun_prop (disch := apply h)

theorem invariants_diff (hc : IsMetricOn D c) (hx : x ∈ D) :
    DifferentiableAt ℝ (fun y => principalInvariants (c y)) x := by
  apply differentiableAt_pi.mpr
  intro n
  fin_cases n
  · exact trace_diff hc hx
  · have ha : DifferentiableAt ℝ (fun y => (c y * c y).trace) x := by
      change DifferentiableAt ℝ (fun y => ∑ i, ∑ j, c y i j * c y j i) x
      exact DifferentiableAt.fun_sum fun i _ => DifferentiableAt.fun_sum fun j _ =>
        (metric_diff hc hx i j).mul (metric_diff hc hx j i)
    change DifferentiableAt ℝ (fun y => ((c y).trace ^ 2 - (c y * c y).trace) / 2) x
    simp only [div_eq_mul_inv]
    exact (((trace_diff hc hx).pow 2).sub ha).mul (differentiableAt_const (c := (2 : ℝ)⁻¹))
  · exact det_diff hc hx

theorem flux_diff (hc : IsMetricOn D c) (hx : x ∈ D) (n i j : Fin 3) :
    DifferentiableAt ℝ (fun y => fluxCoeff (c y) n i j) x := by
  have hρ : DifferentiableAt ℝ (fun y => densityRatio (c y)) x :=
    (det_diff hc hx).sqrt (hc.2.1 x hx).det_pos.ne'
  have hg (r s : Fin 3) :
      DifferentiableAt ℝ (fun y => invariantGradient (c y) (Pi.single n 1) r s) x := by
    have ht := trace_diff hc hx
    have ha := adjugate_diff (a := c) (metric_diff hc hx) s r
    have hm := metric_diff hc hx s r
    simp only [invariantGradient, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul]
    fun_prop
  change DifferentiableAt ℝ (fun y => densityRatio (c y) *
    ∑ k, invariantGradient (c y) (Pi.single n 1) i k * c y k j) x
  exact hρ.mul (DifferentiableAt.fun_sum fun k _ => (hg i k).mul (metric_diff hc hx k j))

theorem energy_partial_diff (hc : IsMetricOn D c) (hw : IsSpatialEnergy W)
    (hx : x ∈ D) (n : Fin 3) :
    DifferentiableAt ℝ (partialDeriv W n) (principalInvariants (c x)) :=
  partial_diff_at ((energy_smooth_at hw (hc.2.1 x hx)).of_le (by simp)) n

theorem chain_coordinate {s : V → V} {u : V → ℝ}
    (hs : DifferentiableAt ℝ s x) (hu : DifferentiableAt ℝ u (s x)) :
    coordinateGradient (fun y => u (s y)) x =
      ∑ m, partialDeriv u m (s x) • coordinateGradient (fun y => s y m) x := by
  funext j
  let d := fderiv ℝ s x (Pi.single j 1)
  have hb : d = ∑ m : Fin 3, d m • (Pi.single m (1 : ℝ) : V) := by
    funext i
    simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite]
  change fderiv ℝ (u ∘ s) x (Pi.single j 1) = _
  rw [fderiv_comp x hu hs, ContinuousLinearMap.comp_apply]
  change fderiv ℝ u (s x) d = _
  conv_lhs => rw [hb]
  simp [coordinateGradient, partialDeriv, fderiv_apply hs, d, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, mul_comm]

theorem sum_product_diff {f g : Fin 3 → V → ℝ}
    (hf : ∀ n, DifferentiableAt ℝ (f n) x) (hg : ∀ n, DifferentiableAt ℝ (g n) x) :
    DifferentiableAt ℝ (fun y => ∑ n, f n y * g n y) x :=
  DifferentiableAt.fun_sum fun n _ => (hf n).mul (hg n)

theorem stress_entries (hc : IsMetricOn D c) (hw : IsSpatialEnergy W)
    (hx : x ∈ D) (i j : Fin 3) :
    (fun y => spatialStress W c y i j) =ᶠ[𝓝 x] fun y =>
      (-2 : ℝ) * ∑ n, partialDeriv W n (principalInvariants (c y)) * fluxCoeff (c y) n i j := by
  filter_upwards [hc.1.mem_nhds hx] with y hy
  simp only [spatialStress, stress_expansion (hc.2.1 y hy) hw, Matrix.smul_apply,
    Matrix.sum_apply, smul_eq_mul]

theorem stress_diff (hc : IsMetricOn D c) (hw : IsSpatialEnergy W)
    (hx : x ∈ D) (i j : Fin 3) :
    DifferentiableAt ℝ (fun y => spatialStress W c y i j) x := by
  apply DifferentiableAt.congr_of_eventuallyEq _ (stress_entries hc hw hx i j)
  apply DifferentiableAt.const_mul
  have hu (n : Fin 3) := (energy_partial_diff hc hw hx n).comp x (invariants_diff hc hx)
  exact sum_product_diff hu (fun n => flux_diff hc hx n i j)

theorem divergence_products {A : V → Mat} {B : Fin 3 → V → Mat} {u : Fin 3 → V → ℝ}
    (r : ℝ) (hu : ∀ n, DifferentiableAt ℝ (u n) x)
    (hB : ∀ n i j, DifferentiableAt ℝ (fun y => B n y i j) x)
    (he : ∀ i j, (fun y => A y i j) =ᶠ[𝓝 x] fun y => r * ∑ n, u n y * B n y i j) :
    tensorDivergence A x = r • ((∑ n, u n x • tensorDivergence (B n) x) +
      ∑ n, (B n x).mulVec (coordinateGradient (u n) x)) := by
  funext i
  have hd (j : Fin 3) : partialDeriv (fun y => A y i j) j x =
      r * ∑ n, (u n x * partialDeriv (fun y => B n y i j) j x +
        B n x i j * partialDeriv (u n) j x) := by
    have hg := fun n => hB n i j
    rw [partial_congr_at (he i j), partial_const_mul_at r (sum_product_diff hu hg),
      partial_sum_at (u := fun n y => u n y * B n y i j) (fun n => (hu n).mul (hg n))]
    simp only [partial_mul_at (hu _) (hg _)]
  simp only [tensorDivergence, hd, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
    Finset.sum_apply, Matrix.mulVec, dotProduct, coordinateGradient]
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp only [Finset.sum_add_distrib, Finset.mul_sum]

theorem divergence_expansion (hc : IsMetricOn D c) (hw : IsSpatialEnergy W) (hx : x ∈ D) :
    tensorDivergence (spatialStress W c) x = (-2 : ℝ) • paperResidual W c x := by
  let s := fun y => principalInvariants (c y)
  let u := fun n y => partialDeriv W n (s y)
  have hs : DifferentiableAt ℝ s x := invariants_diff hc hx
  have hu' (n : Fin 3) := (energy_partial_diff hc hw hx n).comp x hs
  have hu : ∀ n, DifferentiableAt ℝ (u n) x := hu'
  have hgrad (n : Fin 3) : coordinateGradient (u n) x =
      ∑ m, partialDeriv (partialDeriv W n) m (s x) •
        coordinateGradient (fun y => s y m) x :=
    chain_coordinate hs (energy_partial_diff hc hw hx n)
  rw [divergence_products (B := fun n y => fluxCoeff (c y) n)
    (-2) hu (flux_diff hc hx) (stress_entries hc hw hx)]
  simp only [hgrad, Matrix.mulVec_sum, Matrix.mulVec_smul]
  rfl

theorem spatial_equilibrium_iff_residual (hc : IsMetricOn D c) (hw : IsSpatialEnergy W) :
    IsSpatialEquilibriumOn D (spatialStress W c) 0 ↔
      ∀ x ∈ D, paperResidual W c x = 0 := by
  constructor
  · intro he y hy
    have hz := he.2.2 y hy
    rw [Pi.zero_apply, add_zero, divergence_expansion hc hw hy] at hz
    exact (smul_eq_zero.mp hz).resolve_left (by norm_num)
  · intro he
    refine ⟨hc.1, fun i j y hy => (stress_diff hc hw hy i j).differentiableWithinAt, ?_⟩
    intro y hy
    rw [divergence_expansion hc hw hy, he y hy, smul_zero, Pi.zero_apply, add_zero]

end LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial
