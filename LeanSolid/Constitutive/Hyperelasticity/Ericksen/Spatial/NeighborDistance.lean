module

public import LeanSolid.Constitutive.Hyperelasticity.Ericksen.Spatial.Metric
import LeanSolid.ContinuumMechanics.Theorems
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The neighboring-particle expansion at the start of Ericksen §2

Use the Cartesian dot product for the physical squared length. The norm on
the coordinate product serves only as the scale in the asymptotic bounds.
-/

@[expose] public section

noncomputable section
namespace LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial

open LeanSolid.Math LeanSolid.ContinuumMechanics
open Filter Asymptotics
open scoped ContDiff Topology Matrix

/-- The Euclidean squared distance in Cartesian coordinates. -/
def squaredSeparation (X Y : V) : ℝ := (Y - X) ⬝ᵥ (Y - X)

/-- The quadratic form is exactly the squared length of the linearized displacement. -/
theorem metric_quadratic_form {ψ : V → V} {x : V} (hd : DifferentiableAt ℝ ψ x) (h : V) :
    h ⬝ᵥ (spatialMetric ψ x *ᵥ h) = fderiv ℝ ψ x h ⬝ᵥ fderiv ℝ ψ x h := by
  rw [spatialMetric, rightCauchyGreen, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose, deformationGradient_eq_toMatrix hd, LinearMap.toMatrix'_mulVec]
  rfl

/-- Control the variation of the derivative on the ball of radius ‖y - x‖,
then apply the mean value inequality to the linearization error. -/
theorem displacement_remainder {ψ : V → V} {x : V} (hp : ContDiffAt ℝ 2 ψ x) :
    (fun y => ψ y - ψ x - fderiv ℝ ψ x (y - x)) =O[𝓝 x] (fun y => ‖y - x‖ ^ 2) := by
  have hd : DifferentiableAt ℝ (fderiv ℝ ψ) x :=
    (hp.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  obtain ⟨C, hc, hC⟩ := hd.isBigO_sub.exists_nonneg
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp
    ((hp.eventually (by norm_num)).and hC.bound)
  apply IsBigO.of_bound C
  filter_upwards [Metric.ball_mem_nhds x hr] with y hy
  have hall (z : V) (hz : z ∈ Metric.closedBall x ‖y - x‖) :=
    hball (y := z) (lt_of_le_of_lt (Metric.mem_closedBall.mp hz)
      (by simpa only [Metric.mem_ball, dist_eq_norm] using hy))
  have hb (z : V) (hz : z ∈ Metric.closedBall x ‖y - x‖) :
      ‖fderiv ℝ ψ z - fderiv ℝ ψ x‖ ≤ C * ‖y - x‖ := by
    refine (hall z hz).2.trans (mul_le_mul_of_nonneg_left ?_ hc)
    simpa only [Metric.mem_closedBall, dist_eq_norm] using hz
  rw [Real.norm_of_nonneg (sq_nonneg _), pow_two, ← mul_assoc]
  exact (convex_closedBall x ‖y - x‖).norm_image_sub_le_of_norm_fderiv_le'
    (fun z hz => (hall z hz).1.differentiableAt (by norm_num)) hb
    (Metric.mem_closedBall_self (norm_nonneg _)) (by simp [Metric.mem_closedBall, dist_eq_norm])

theorem dotProduct_isBigO {u v : V → V} {a b : V → ℝ} {l : Filter V}
    (hu : u =O[l] a) (hv : v =O[l] b) :
    (fun y => u y ⬝ᵥ v y) =O[l] (fun y => a y * b y) := by
  have h (i : Fin 3) (_ : i ∈ Finset.univ) :
      (fun y => u y i * v y i) =O[l] (fun y => a y * b y) := by
    have h₁ : (fun y => u y i) =O[l] u := isBigO_of_le l fun y => norm_le_pi_norm (u y) i
    have h₂ : (fun y => v y i) =O[l] v := isBigO_of_le l fun y => norm_le_pi_norm (v y) i
    exact (h₁.trans hu).mul (h₂.trans hv)
  apply (IsBigO.sum (A := fun i y => u y i * v y i) h).congr_left
  intro y
  rw [Finset.sum_apply]
  rfl

/-- A second-order displacement error is multiplied by a first-order sum. -/
theorem squaredSeparation_remainder {ψ : V → V} {x : V} (hp : ContDiffAt ℝ 2 ψ x) :
    (fun y => squaredSeparation (ψ x) (ψ y) -
      (y - x) ⬝ᵥ (spatialMetric ψ x *ᵥ (y - x))) =O[𝓝 x] (fun y => ‖y - x‖ ^ 3) := by
  have hd := hp.differentiableAt (by norm_num)
  have hlin := (fderiv ℝ ψ x).isBigO_comp (fun y => y - x) (𝓝 x)
  have hs := dotProduct_isBigO (displacement_remainder hp) (hd.isBigO_sub.add hlin).norm_right
  apply hs.congr
  · intro y
    rw [squaredSeparation, metric_quadratic_form hd, sub_dotProduct,
      dotProduct_add, dotProduct_add, dotProduct_comm (fderiv ℝ ψ x (y - x)) (ψ y - ψ x)]
    ring
  · intro y
    exact (pow_succ ‖y - x‖ 2).symm

/-- At an interior spatial point, all sufficiently small increments stay in the chart. -/
theorem neighbor_distance_cubic {U : Set V} {χ ψ : V → V} {x : V}
    (hp : IsInverseChart U χ ψ) (hx : x ∈ χ '' U) :
    (fun h => squaredSeparation (ψ x) (ψ (x + h)) -
      h ⬝ᵥ (spatialMetric ψ x *ᵥ h)) =O[𝓝 0] (fun h : V => ‖h‖ ^ 3) := by
  have hc : ContDiffAt ℝ 2 ψ x :=
    (hp.2.2.2.contDiffAt (hp.2.1.mem_nhds hx)).of_le (by norm_num)
  have ht : Tendsto (fun h : V => x + h) (𝓝 0) (𝓝 x) := by
    have hc' : ContinuousAt (fun h : V => x + h) 0 := continuousAt_const.add continuousAt_id
    simpa using hc'.tendsto
  simpa only [Function.comp_def, add_sub_cancel_left] using
    (squaredSeparation_remainder hc).comp_tendsto ht

/-- Ericksen §2, opening paragraph. The error is negligible relative to ‖h‖². -/
theorem neighbor_distance_expansion {U : Set V} {χ ψ : V → V} {x : V}
    (hp : IsInverseChart U χ ψ) (hx : x ∈ χ '' U) :
    (fun h => squaredSeparation (ψ x) (ψ (x + h)) -
      h ⬝ᵥ (spatialMetric ψ x *ᵥ h)) =o[𝓝 0] (fun h : V => ‖h‖ ^ 2) :=
  (neighbor_distance_cubic hp hx).trans_isLittleO (isLittleO_norm_pow_norm_pow (by norm_num))

end LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial
