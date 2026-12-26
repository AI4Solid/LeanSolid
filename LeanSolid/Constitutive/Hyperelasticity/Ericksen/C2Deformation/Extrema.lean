module

public import LeanSolid.Constitutive.Hyperelasticity.Ericksen.C2Deformation.Definitions
import LeanSolid.Math.Calculus.Theorems
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The Cartesian Laplacian and a quadratic comparison on a ball -/

@[expose] public section

noncomputable section
namespace LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen

open LeanSolid.Math LeanSolid.ContinuumMechanics
open LeanSolid.ContinuumMechanics.Hyperelasticity
open Spatial.Representation.Finite
open scoped ContDiff Matrix.Norms.Operator Topology Matrix
open Filter

/-- The point at signed distance t from X along Cartesian axis j. -/
def cartesianLine (X : V) (j : Fin 3) (t : ℝ) : V :=
  X + t • (Pi.single j 1 : V)

theorem cartesianLine_hasDeriv (X : V) (j : Fin 3) (t : ℝ) :
    HasDerivAt (cartesianLine X j) (Pi.single j 1 : V) t := by
  unfold cartesianLine
  simpa using!
    (((hasDerivAt_id t).smul_const (Pi.single j (1 : ℝ) : V)).const_add X)

theorem deriv_cartesianLine {f : V → ℝ} {X : V} {j : Fin 3} {t : ℝ}
    (hf : DifferentiableAt ℝ f (cartesianLine X j t)) :
    deriv (f ∘ cartesianLine X j) t = partialDeriv f j (cartesianLine X j t) :=
  (hf.hasFDerivAt.comp_hasDerivAt t (cartesianLine_hasDeriv X j t)).deriv

theorem deriv_deriv_cartesianLine {f : V → ℝ} {X : V} (hf : ContDiffAt ℝ 2 f X)
    (j : Fin 3) :
    deriv (deriv (f ∘ cartesianLine X j)) 0 = partialDeriv (partialDeriv f j) j X := by
  have h0 : cartesianLine X j 0 = X := by simp [cartesianLine]
  have hC : ContinuousAt (cartesianLine X j) (0 : ℝ) :=
    (cartesianLine_hasDeriv X j 0).continuousAt
  have hh : ∀ᶠ y in 𝓝 (cartesianLine X j 0), ContDiffAt ℝ 2 f y := by
    rw [h0]
    exact hf.eventually (by norm_num)
  have he : deriv (f ∘ cartesianLine X j) =ᶠ[𝓝 (0 : ℝ)]
      partialDeriv f j ∘ cartesianLine X j := by
    filter_upwards [hC.eventually hh] with t ht
    exact deriv_cartesianLine (ht.differentiableAt (by norm_num))
  rw [he.deriv_eq]
  have hd : DifferentiableAt ℝ (partialDeriv f j) (cartesianLine X j 0) := by
    rw [h0]
    exact partial_diff_at hf j
  rw [deriv_cartesianLine hd, h0]

private theorem second_deriv_nonpos_of_localMax {f : ℝ → ℝ} {t : ℝ}
    (hf : ContinuousAt f t) (hm : IsLocalMax f t) :
    deriv (deriv f) t ≤ 0 := by
  by_contra! hp
  have hn := isLocalMin_of_deriv_deriv_pos hp hm.deriv_eq_zero hf
  have he : f =ᶠ[𝓝 t] fun _ => f t := by
    filter_upwards [hm, hn] with s h₁ h₂ using le_antisymm h₁ h₂
  have hd := he.deriv.deriv_eq
  have hz : deriv (deriv f) t = 0 := by simpa [deriv_const] using hd
  exact hp.ne' hz

theorem laplacian_nonpos_of_isLocalMax {f : V → ℝ} {X : V}
    (hf : ContDiffAt ℝ 2 f X) (hm : IsLocalMax f X) :
    laplacian f X ≤ 0 := by
  apply Finset.sum_nonpos
  intro j _
  have h0 : cartesianLine X j 0 = X := by simp [cartesianLine]
  have hc := (cartesianLine_hasDeriv X j 0).continuousAt
  have hm' : IsLocalMax (f ∘ cartesianLine X j) 0 := by
    have hh : ∀ᶠ y in 𝓝 (cartesianLine X j 0), f y ≤ f (cartesianLine X j 0) := by
      rw [h0]
      exact hm
    exact hc.eventually hh
  have hf' : ContinuousAt f (cartesianLine X j 0) := by rw [h0]; exact hf.continuousAt
  rw [← deriv_deriv_cartesianLine hf j]
  exact second_deriv_nonpos_of_localMax (hf'.comp hc) hm'

theorem partial_linear_sub_at {f g : V → ℝ} {X : V} (a b : ℝ)
    (hf : DifferentiableAt ℝ f X) (hg : DifferentiableAt ℝ g X) (j : Fin 3) :
    partialDeriv (fun Y => a * f Y - b * g Y) j X =
      a * partialDeriv f j X - b * partialDeriv g j X := by
  unfold partialDeriv
  rw [fderiv_fun_sub (hf.const_mul a) (hg.const_mul b), sub_apply,
    fderiv_const_mul hf, fderiv_const_mul hg]
  rfl

theorem laplacian_linear_sub_at {f g : V → ℝ} {X : V} (a b : ℝ)
    (hf : ContDiffAt ℝ 2 f X) (hg : ContDiffAt ℝ 2 g X) :
    laplacian (fun Y => a * f Y - b * g Y) X =
      a * laplacian f X - b * laplacian g X := by
  unfold laplacian
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have he : partialDeriv (fun Y => a * f Y - b * g Y) j =ᶠ[𝓝 X]
      fun Y => a * partialDeriv f j Y - b * partialDeriv g j Y := by
    filter_upwards [hf.eventually (by norm_num), hg.eventually (by norm_num)] with Y hY hY'
    exact partial_linear_sub_at a b (hY.differentiableAt (by norm_num))
      (hY'.differentiableAt (by norm_num)) j
  rw [partial_congr_at he j, partial_linear_sub_at a b
    (partial_diff_at hf j) (partial_diff_at hg j)]

/-- Squared Euclidean distance from X to Y in Cartesian coordinates. -/
def cartesianSquare (X Y : V) : ℝ := ∑ i, (Y i - X i)^2

theorem partial_cartesianSquare (A X : V) (j : Fin 3) :
    partialDeriv (cartesianSquare A) j X = 2 * (X j - A j) := by
  unfold cartesianSquare
  have h (i : Fin 3) : Differentiable ℝ (fun Y : V => Y i - A i) := by fun_prop
  rw [partial_sum_at (u := fun i Y => (Y i - A i)^2) (fun i => ((h i) X).fun_pow 2)]
  simp only [pow_two, partial_mul (h _) (h _), partial_sub (differentiable_apply _)
    (differentiable_const _), partial_const, sub_zero, partial_coord, Pi.single_apply]
  simp [mul_ite, ite_mul, Finset.sum_add_distrib, two_mul]

theorem laplacian_cartesianSquare (A X : V) : laplacian (cartesianSquare A) X = 6 := by
  have he (j : Fin 3) : partialDeriv (cartesianSquare A) j = fun Y => 2 * (Y j - A j) :=
    funext fun Y => partial_cartesianSquare A Y j
  have hf (j : Fin 3) : partialDeriv (partialDeriv (cartesianSquare A) j) j X = 2 := by
    have h : Differentiable ℝ (fun Y : V => Y j - A j) := by fun_prop
    rw [he, partial_const_mul 2 h, partial_sub (differentiable_apply j) (differentiable_const _)]
    simp [partial_coord, partial_const]
  norm_num [laplacian, hf]

theorem sq_radius_le_cartesianSquare {A X : V} {r : ℝ} (hr : 0 ≤ r)
    (hx : X ∈ Metric.sphere A r) : r^2 ≤ cartesianSquare A X := by
  have hsum (j : Fin 3) : (X j - A j)^2 ≤ cartesianSquare A X :=
    Finset.single_le_sum (fun i _ => sq_nonneg (X i - A i)) (Finset.mem_univ j)
  have hnon : 0 ≤ cartesianSquare A X := (sq_nonneg _).trans (hsum 0)
  have hnorm : ‖X - A‖ ≤ Real.sqrt (cartesianSquare A X) := by
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
    intro j
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (hsum j)
  rw [Metric.mem_sphere, dist_eq_norm] at hx
  rw [hx] at hnorm
  nlinarith [Real.sq_sqrt hnon]

theorem laplacian_barrier {f : V → ℝ} {X : V} {r b a : ℝ}
    (hr : 0 < r) (hb : 0 < b)
    (hf : ∀ Y ∈ Metric.closedBall X r, ContDiffAt ℝ 2 f Y)
    (hΔ : ∀ Y ∈ Metric.ball X r, b ≤ laplacian f Y)
    (hclose : ∀ Y ∈ Metric.closedBall X r, |f Y - a| < (b / 12) * r^2 / 4) :
    False := by
  let e : ℝ := b / 12
  let g (Y : V) := e * cartesianSquare X Y - f Y
  have hq : ContDiff ℝ 2 (cartesianSquare X) := by unfold cartesianSquare; fun_prop
  have hg (Y : V) (hy : Y ∈ Metric.closedBall X r) : ContDiffAt ℝ 2 g Y :=
    (contDiffAt_const.mul hq.contDiffAt).sub (hf Y hy)
  have hx := Metric.mem_closedBall_self hr.le (x := X)
  have hc : ∀ Y ∈ Metric.sphere X r, g X < g Y := by
    intro Y hy
    have h₁ := (abs_lt.mp (hclose X hx)).1
    have h₂ := (abs_lt.mp (hclose Y (Metric.sphere_subset_closedBall hy))).2
    have he := mul_le_mul_of_nonneg_left (sq_radius_le_cartesianSquare hr.le hy)
      (show 0 ≤ e by positivity)
    have hp : 0 < e * r^2 := by positivity
    have h0 : cartesianSquare X X = 0 := by simp [cartesianSquare]
    dsimp [g]
    rw [h0]
    change -(e*r^2/4) < f X - a at h₁
    change f Y - a < e*r^2/4 at h₂
    linarith
  obtain ⟨Y, hy, hmin⟩ := Metric.exists_isLocalMin_mem_ball
    (fun Y hY => (hg Y hY).continuousAt.continuousWithinAt) hx hc
  have hw : IsLocalMax (fun Z => 1 * f Z - e * cartesianSquare X Z) Y := by
    simpa only [one_mul, g, neg_sub] using hmin.neg
  have hn := laplacian_nonpos_of_isLocalMax
    (((contDiffAt_const (c := (1 : ℝ))).mul (hf Y (Metric.ball_subset_closedBall hy))).sub
      (contDiffAt_const.mul hq.contDiffAt)) hw
  rw [laplacian_linear_sub_at 1 e (hf Y (Metric.ball_subset_closedBall hy)) hq.contDiffAt,
    laplacian_cartesianSquare, one_mul] at hn
  have hh := hΔ Y hy
  dsimp [e] at hn
  linarith

end LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen
