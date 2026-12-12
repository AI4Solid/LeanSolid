module

public import LeanSolid.Elastostatics.Eshelby.PolarBeltBound
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Convergence of spherical source superpositions to the Kelvin volume field -/

@[expose] public section
namespace LeanSolid.Elastostatics.Eshelby
open LeanSolid.Math MeasureTheory Filter
open scoped Topology
local notation "E" => EuclideanSpace ℝ (Fin 3)

theorem integrableOn_inverseSquare (s : Set E) (hf : volume s ≠ ⊤) (x : E) :
    IntegrableOn (fun y => 1 / ‖x - y‖ ^ 2) s := by
  let f : E → ℝ := fun z => 1 / ‖z‖ ^ 2
  have hi : IntegrableOn f (Metric.ball 0 1) := by
    refine integrableOn_ball_of_norm_le_rpow (C := 1) (α := 2) (by simp)
      (by norm_num) ?_ (by apply Measurable.aestronglyMeasurable; unfold f; fun_prop)
    apply ae_of_all
    intro z
    rw [Real.rpow_neg (norm_nonneg z), Real.rpow_two, one_mul]
    simp [f]
  have ht := ((integrable_indicator_iff measurableSet_ball).mpr hi).comp_sub_left x
  refine ((ht.integrableOn (s := s)).add (integrableOn_const (C := (1 : ℝ)) hf)).mono'
    (by apply Measurable.aestronglyMeasurable; fun_prop) ?_
  apply ae_of_all
  intro y
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ 1 / ‖x - y‖ ^ 2)]
  simp only [Pi.add_apply]
  by_cases h : x - y ∈ Metric.ball (0 : E) 1
  · rw [Set.indicator_of_mem h]
    exact le_add_of_nonneg_right zero_le_one
  rw [Set.indicator_of_notMem h, zero_add]
  have hn : 1 ≤ ‖x - y‖ := not_lt.mp (mt mem_ball_zero_iff.mpr h)
  exact one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ hn) |>.trans_eq (one_div_one)

/-- For any region of finite volume the normalized spherical superposition
converges at every observation point, including points of the source. -/
theorem tendsto_integral_ballDipole (s : Set E) (hf : volume s ≠ ⊤)
    (lam mu : ℝ) (τ : Tensor 3) (j : Fin 3) (hm : mu ≠ 0) (hl : lam + 2 * mu ≠ 0)
    (x : E) :
    Tendsto (fun r => ∫ y in s, ballDipole lam mu τ j r (x - y))
      atTop (𝓝 (kelvinVolumeDisplacement s lam mu τ x j)) := by
  obtain ⟨C,_,hC⟩ := ballDipole_uniform_bound lam mu τ j hm hl
  have hn : ∀ᵐ y ∂volume.restrict s, x - y ≠ 0 := by
    filter_upwards [ae_restrict_of_ae ((volume : Measure E).ae_ne x)] with y hy
    exact sub_ne_zero.mpr (Ne.symm hy)
  rw [kelvinVolumeDisplacement, ← integral_neg]
  apply tendsto_integral_filter_of_dominated_convergence (fun y => C * (1 / ‖x - y‖ ^ 2))
  · refine Eventually.of_forall fun r => ?_
    have hc : Continuous (fun y : E => r • (x - y).ofLp) :=
      by fun_prop
    exact ((measurable_const.mul ((measurable_angularDisplacement_component referenceBall
      lam mu τ j hm hl).comp hc.measurable)).div_const _).aestronglyMeasurable
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    filter_upwards [hn] with y hy
    rw [← mul_div_assoc, mul_one]
    exact hC r hr _ hy
  · exact (integrableOn_inverseSquare s hf x).const_mul C
  · filter_upwards [hn] with y hy
    exact tendsto_ballDipole lam mu τ j hm hl _ hy

end LeanSolid.Elastostatics.Eshelby
