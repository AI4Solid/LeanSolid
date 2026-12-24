module

public import LeanSolid.Constitutive.Hyperelasticity.Ericksen.Spatial.Representation.Finite.Double
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Global descent through the cubic coefficient map -/

@[expose] public section

noncomputable section
namespace LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial.Representation.Finite

open LeanSolid.Math LeanSolid.ContinuumMechanics
open LeanSolid.ContinuumMechanics.Hyperelasticity
open scoped ContDiff Matrix.Norms.Operator Topology
open Filter

theorem cubic_dominates {R x q r : ℝ} (h : 1 ≤ R) (hx : R ≤ x)
    (hq : |q| ≤ R) (hr : |r| ≤ R) : 0 < 8*x^3 - 6*q*x + r := by
  have hx' := h.trans hx
  have hx0 : 0 ≤ x := by linarith
  have h1 : x ≤ x^2 := by nlinarith
  have h2 : x^2 ≤ x^3 := by nlinarith [mul_le_mul_of_nonneg_right h1 hx0]
  have h3 := mul_le_mul_of_nonneg_right ((le_abs_self q).trans (hq.trans hx)) hx0
  nlinarith [(abs_le.mp hr).1]

theorem chart_onto : Function.Surjective chart := by
  intro s
  let R := 1 + |s 1| + |s 2|
  have h : 1 ≤ R := by unfold R; linarith [abs_nonneg (s 1), abs_nonneg (s 2)]
  have hq : |s 1| ≤ R := by unfold R; linarith [abs_nonneg (s 2)]
  have hr : |s 2| ≤ R := by unfold R; linarith [abs_nonneg (s 1)]
  let f (x : ℝ) := 8*x^3 - 6*s 1*x + s 2
  have hl : f (-R) ≤ 0 := by
    have h' := cubic_dominates h le_rfl hq (show |-s 2| ≤ R by rwa [abs_neg])
    unfold f
    linarith
  have hu : 0 ≤ f R := (cubic_dominates h le_rfl hq hr).le
  have hc : Continuous f := by unfold f; fun_prop
  obtain ⟨x, _, hx⟩ := intermediate_value_Icc (show -R ≤ R by linarith) hc.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (f (-R)) (f R) from ⟨hl, hu⟩)
  refine ⟨![s 0, x, 3*(s 1 - x^2)], ?_⟩
  unfold f at hx
  funext i
  fin_cases i <;> simp [chart]
  linarith

theorem chart_bound {R : ℝ} (h : 1 ≤ R) {v : V} (hv : ‖chart v‖ ≤ R) :
    ‖v‖ ≤ 3 * (R + R^2) := by
  have hc (i : Fin 3) : |chart v i| ≤ R := (norm_le_pi_norm (chart v) i).trans hv
  have he : 8*(v 1)^3 - 6*chart v 1*v 1 + chart v 2 = 0 := by simp [chart]; ring
  have hx : |v 1| ≤ R := by
    apply abs_le.mpr
    constructor
    · by_contra! h'
      have ha := cubic_dominates h (show R ≤ -v 1 by linarith) (hc 1)
        (show |-chart v 2| ≤ R by rw [abs_neg]; exact hc 2)
      linarith
    · exact le_of_not_gt fun ht => (cubic_dominates h ht.le (hc 1) (hc 2)).ne' he
  have hy : v 1 ^ 2 ≤ R^2 := by nlinarith [sq_abs (v 1), abs_nonneg (v 1)]
  apply (pi_norm_le_iff_of_nonneg (by nlinarith : 0 ≤ 3 * (R + R^2))).mpr
  have h0 : |v 0| ≤ R := hc 0
  have h1 : |v 1 ^ 2 + v 2 / 3| ≤ R := hc 1
  intro i
  fin_cases i <;> simp [Real.norm_eq_abs]
  · nlinarith
  · nlinarith
  · rw [abs_le] at h1 ⊢
    constructor <;> nlinarith [h1.1, h1.2]

theorem chart_quotient : Topology.IsQuotientMap chart := by
  have hp : IsProperMap chart := by
    apply isProperMap_iff_tendsto_cocompact.mpr
    refine ⟨chart_regular.continuous, ?_⟩
    rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
    apply tendsto_atTop.2
    intro a
    let R := max 1 a
    filter_upwards [tendsto_norm_cobounded_atTop.eventually
      (eventually_gt_atTop (3 * (R + R^2)))] with x hx
    exact le_of_not_gt fun ht => (not_le.mpr hx)
      (chart_bound (le_max_left 1 a) (ht.le.trans (le_max_right 1 a)))
  exact hp.isClosedMap.isQuotientMap chart_regular.continuous chart_onto

theorem chart_unique {v w : V} (hv : v 2 < 0) (h : chart v = chart w) : v = w := by
  have h0 : v 0 = w 0 := congrFun h 0
  have h1 : v 1 ^ 2 + v 2 / 3 = w 1 ^ 2 + w 2 / 3 := congrFun h 1
  have h2 : -2*v 1^3 + 2*v 1*v 2 = -2*w 1^3 + 2*w 1*w 2 := congrFun h 2
  have he : (v 1 - w 1) * ((2*w 1 + v 1)^2 - v 2) = 0 := by
    linear_combination 3*w 1*h1 - h2/2
  have he' := sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right
    (sub_pos.mpr (hv.trans_le (sq_nonneg _))).ne')
  rw [he'] at h1
  have hv' : v 2 = w 2 := by linarith
  funext i
  fin_cases i <;> assumption

theorem chart_agrees {f : V → ℝ} (hs : PermInvariantOn Set.univ f)
    {N : ℕ} (b : Fin N → ℝ) {v w : V} (h : chart v = chart w) :
    extendSq b (f ∘ frame) v = extendSq b (f ∘ frame) w := by
  rcases lt_or_ge (v 2) 0 with hv | hv
  · rw [chart_unique hv h]
  have he : squareLast (rootAt 1 v) = v := by
    funext i
    fin_cases i <;> simp [squareLast, rootAt, Real.sq_sqrt hv]
  have hc : chart v = center (elementary (frame (rootAt 1 v))) := by
    rw [centered_frame, he]
  exact (chart_value hs hc b).trans (chart_value hs (h.symm.trans hc) b).symm

/-- Function of centered coefficients obtained by evaluating the extended root function at a
chosen chart preimage. -/
def liftRoots {N : ℕ} (b : Fin N → ℝ) (f : V → ℝ) (s : V) : ℝ :=
  extendSq b (f ∘ frame) (chart_onto s).choose

theorem lift_chart {f : V → ℝ} (hs : PermInvariantOn Set.univ f)
    {N : ℕ} (b : Fin N → ℝ) (v : V) :
    liftRoots b f (chart v) = extendSq b (f ∘ frame) v :=
  chart_agrees hs b (chart_onto (chart v)).choose_spec

theorem lift_value {f : V → ℝ} (hs : PermInvariantOn Set.univ f)
    {N : ℕ} (b : Fin N → ℝ) (u : V) :
    liftRoots b f (center (elementary u)) = f u :=
  chart_value hs (chart_onto (center (elementary u))).choose_spec b

end LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial.Representation.Finite
