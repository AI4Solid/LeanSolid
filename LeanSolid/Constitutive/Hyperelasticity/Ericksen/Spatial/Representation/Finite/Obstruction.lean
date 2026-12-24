module

public import LeanSolid.Constitutive.Hyperelasticity.Ericksen.Spatial.Representation.Finite.Homogeneous
import LeanSolid.Math.Calculus.Theorems
import LeanSolid.Constitutive.Hyperelasticity.Theorems
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Loss of differentiability of isotropic stress at order one -/

@[expose] public section

noncomputable section
namespace LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial.Representation.Finite

open LeanSolid.Math LeanSolid.ContinuumMechanics
open LeanSolid.ContinuumMechanics.Hyperelasticity
open scoped ContDiff Matrix.Norms.Operator Topology
open Filter

/-- Power law in the first invariant centered at the identity metric. -/
def tracePower (p : ℝ) (s : V) : ℝ := |s 0 - 3| ^ p

theorem tracePower_regular {p : ℝ} {k : ℕ} (hp : (k : ℝ) < p) :
    ContDiff ℝ k (tracePower p) := by
  let F (t : ℝ) := |t| ^ p
  have hs : Scales p F := by
    intro c hc x
    simp only [F, smul_eq_mul, abs_mul, abs_of_pos hc, Real.mul_rpow hc.le (abs_nonneg x)]
  have hp' : 0 < p := (Nat.cast_nonneg _).trans_lt hp
  have h0 : F 0 = 0 := by simp [F, Real.zero_rpow hp'.ne']
  have hh (x : ℝ) (hx : x ≠ 0) : ContDiffAt ℝ ∞ F x := by
    have ha : ContDiffAt ℝ ∞ (fun y : ℝ => |y|) x := by
      rcases lt_or_gt_of_ne hx with hn | hp
      · apply contDiffAt_id.neg.congr_of_eventuallyEq
        filter_upwards [gt_mem_nhds hn] with y hy using abs_of_neg hy
      · apply contDiffAt_id.congr_of_eventuallyEq
        filter_upwards [lt_mem_nhds hp] with y hy using abs_of_pos hy
    exact ha.rpow_const_of_ne (abs_ne_zero.mpr hx)
  exact (hs.regular h0 hh k hp).comp (show ContDiff ℝ k (fun s : V => s 0 - 3) by fun_prop)

theorem tracePower_law : SpatialLaw 1 (tracePower (3 / 2)) :=
  ⟨Set.univ, isOpen_univ, fun _ _ => trivial,
    (tracePower_regular (by norm_num : ((1 : ℕ) : ℝ) < 3 / 2)).contDiffOn⟩

theorem tracePower_partial {s : V} (hs : 3 < s 0) (i : Fin 3) :
    partialDeriv (tracePower (3 / 2)) i s =
      (3 / 2) * (s 0 - 3) ^ (1 / 2 : ℝ) * (Pi.single i 1 : V) 0 := by
  let L : V →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  have hd : HasFDerivAt (fun v : V => v 0 - 3) L s := L.hasFDerivAt.sub_const _
  have he : tracePower (3 / 2) =ᶠ[𝓝 s] fun v => (v 0 - 3) ^ (3 / 2 : ℝ) := by
    filter_upwards [(continuous_apply 0).continuousAt.eventually (lt_mem_nhds hs)] with v hv
    exact congrArg (fun t : ℝ => t ^ (3 / 2 : ℝ)) (abs_of_pos (sub_pos.mpr hv))
  rw [partialDeriv, (hd.rpow_const (p := 3 / 2) (Or.inr (by norm_num))).congr_of_eventuallyEq
    he |>.fderiv, show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num]
  rfl

/-- A diagonal metric that varies linearly with the first coordinate. -/
def dilation (x : V) : Mat := Matrix.diagonal (fun _ => 1 + x 0)

theorem dilation_metric : IsMetricOn {x : V | 0 < 1 + x 0} dilation := by
  refine ⟨isOpen_lt continuous_const (continuous_const.add (continuous_apply _)),
    fun _ hx => Matrix.PosDef.diagonal (fun _ => hx), fun i j => ?_⟩
  simp only [dilation, Matrix.diagonal_apply]
  split <;> fun_prop

theorem tracePower_stress {a : Mat} (ha : a.PosDef) (ht : 3 < a.trace) :
    paperStress (tracePower (3 / 2)) a 0 0 =
      -2 * densityRatio a * ((3 / 2) * (a.trace - 3) ^ (1 / 2 : ℝ) * a 0 0) := by
  have h : 3 < principalInvariants a 0 := ht
  have hd := (tracePower_law.at_metric ha).differentiableAt (by norm_num)
  rw [paperStress, (hasEnergyGradient_invariantEnergy hd).eq_energyGradient]
  simp only [invariantGradient, tracePower_partial h]
  simp [principalInvariants, invariant₁]

/-- The point with all three coordinates equal to t. -/
def testRay (t : ℝ) : V := fun _ => t

/-- First normal stress of the power law along `testRay`. -/
def rayStress (t : ℝ) : ℝ := spatialStress (tracePower (3 / 2)) dilation (testRay t) 0 0

theorem rayStress_square {t : ℝ} (ht : 0 < t) :
    rayStress t ^ 2 = 27 * (1 + t) ^ 5 * t := by
  have ha := dilation_metric.2.1 (testRay t) (show 0 < 1 + t by linarith)
  have htr : (dilation (testRay t)).trace = 3 + 3 * t := by
    simp [dilation, testRay, Matrix.trace]
  have hd : densityRatio (dilation (testRay t)) ^ 2 = (1 + t) ^ 3 := by
    rw [densityRatio, invariant₃, Real.sq_sqrt ha.det_pos.le]
    simp [dilation, testRay, Matrix.det_diagonal]
  have hp : ((3 * t) ^ (1 / 2 : ℝ)) ^ 2 = 3 * t := by
    rw [← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  rw [rayStress, spatialStress, tracePower_stress ha (by linarith), htr,
    show (3 : ℝ) + 3 * t - 3 = 3 * t by ring]
  simp only [mul_pow, hd, hp]
  simp only [dilation, Matrix.diagonal_apply_eq, testRay]
  ring

theorem rayStress_failure : ¬ DifferentiableAt ℝ rayStress 0 := by
  intro h
  let P (t : ℝ) := 27 * (1 + t) ^ 5 * t
  have hd : HasDerivAt P 27 0 := by
    have hc : DifferentiableAt ℝ (fun t : ℝ => 27 * (1 + t) ^ 5) 0 := by fun_prop
    simpa [P, Pi.mul_def] using! hc.hasDerivAt.mul (hasDerivAt_id' (0 : ℝ))
  have he : (fun t => rayStress t ^ 2) =ᶠ[𝓝[>] (0 : ℝ)] P := by
    filter_upwards [self_mem_nhdsWithin] with t ht using rayStress_square ht
  have hsq := h.hasDerivAt.pow 2
  have hz : rayStress 0 ^ 2 = P 0 := tendsto_nhds_unique_of_eventuallyEq
    hsq.continuousAt.continuousWithinAt hd.continuousAt.continuousWithinAt he
  have heq := (hsq.hasDerivWithinAt (s := Set.Ioi 0)).congr_of_eventuallyEq he.symm hz.symm
  have hd0 := heq.derivWithin (uniqueDiffWithinAt_Ioi 0)
  rw [hd.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi 0)] at hd0
  simp [P] at hz
  norm_num [hz] at hd0

theorem c1_stress_obstruction :
    ∃ (W : V → ℝ) (D : Set V) (c : V → Mat),
      SpatialLaw 1 W ∧ IsMetricOn D c ∧ (0 : V) ∈ D ∧
      ¬ DifferentiableAt ℝ (fun y => spatialStress W c y 0 0) 0 := by
  refine ⟨_, _, _, tracePower_law, dilation_metric, by simp, fun h => rayStress_failure ?_⟩
  have ht : DifferentiableAt ℝ testRay 0 := by unfold testRay; fun_prop
  have h0 : DifferentiableAt ℝ
      (fun y => spatialStress (tracePower (3 / 2)) dilation y 0 0) (testRay 0) := h
  exact h0.comp 0 ht

end LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial.Representation.Finite
