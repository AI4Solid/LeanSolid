module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.Calculus.FDeriv.Basic

/-! Smooth cutoffs near a closed displacement support, with scale control. -/
public section
open ContinuousLinearMap Metric MeasureTheory Function Set
open scoped Convolution ContDiff NNReal
namespace LeanSolid.Math

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [HasContDiffBump E]
  {μ : Measure E} [μ.IsAddHaarMeasure]

theorem lipschitz_mollify (φ : ContDiffBump (0 : E)) {K : ℝ≥0}
    {g : E → ℝ} (hg : LipschitzWith K g) :
    LipschitzWith K (φ.normed μ ⋆[lsmul ℝ ℝ, μ] g : E → ℝ) := by
  have hi := φ.hasCompactSupport_normed.convolutionExists_left_of_continuous_right
    (lsmul ℝ ℝ) (φ.integrable_normed (μ := μ)).locallyIntegrable hg.continuous
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm, convolution_def, convolution_def, ← integral_sub (hi x) (hi y)]
  refine (norm_integral_le_integral_norm _).trans ?_
  have h := (φ.integrable_normed (μ := μ)).mul_const ((K : ℝ) * dist x y)
  refine (integral_mono ((hi x).sub (hi y)).norm h ?_).trans ?_
  · intro t
    simp only [Pi.sub_apply, lsmul_apply, ← smul_sub, norm_smul,
      Real.norm_of_nonneg (φ.nonneg_normed t)]
    apply mul_le_mul_of_nonneg_left _ (φ.nonneg_normed t)
    rw [← dist_eq_norm]
    simpa only [dist_sub_right] using hg.dist_le_mul (x-t) (y-t)
  · rw [integral_mul_const, φ.integral_normed, one_mul]

theorem smooth_distance_cutoff (μ : Measure E) [μ.IsAddHaarMeasure]
    (D : Set E) {r : ℝ} (hr : 0 < r) :
    ∃ χ : E → ℝ, ContDiff ℝ ∞ χ ∧ (∀ x, χ x ∈ Icc (0 : ℝ) 1) ∧
      (∀ x, infDist x D ≤ r → χ x = 0) ∧
      (∀ x, 4*r ≤ infDist x D → χ x = 1) ∧
      (∀ x, ‖fderiv ℝ χ x‖ ≤ r⁻¹) := by
  let φ : ContDiffBump (0 : E) := ⟨r/2,r,by positivity,by linarith⟩
  let g := fun x => min (max ((infDist x D - 2*r)/r) 0) 1
  let K : ℝ≥0 := ⟨r⁻¹, by positivity⟩
  have h : LipschitzWith K (fun x => (infDist x D - 2*r)/r) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have hd := (lipschitz_infDist_pt D).dist_le_mul x y
    simp only [NNReal.coe_one, one_mul, Real.dist_eq] at hd
    rw [Real.dist_eq, ← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos hr,
      div_eq_mul_inv, mul_comm]
    exact mul_le_mul_of_nonneg_left hd (by positivity)
  have hg : LipschitzWith K g := (h.max_const 0).min_const 1
  let χ := (φ.normed μ ⋆[lsmul ℝ ℝ, μ] g : E → ℝ)
  refine ⟨χ, φ.hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
    φ.contDiff_normed hg.continuous.locallyIntegrable, ?_, ?_, ?_,
    fun _ => norm_fderiv_le_of_lipschitz ℝ (lipschitz_mollify φ hg)⟩
  · intro x
    have hg' (y : E) : dist (g y) (1/2 : ℝ) ≤ 1/2 := by
      rw [Real.dist_eq, abs_le]
      have h0 : 0 ≤ g y := le_min (le_max_right _ _) zero_le_one
      have h1 : g y ≤ 1 := min_le_right _ _
      constructor <;> linarith
    have hb : dist (χ x) (1/2 : ℝ) ≤ 1/2 :=
      dist_convolution_le (by norm_num) φ.support_normed_eq.subset φ.nonneg_normed
        φ.integral_normed hg.continuous.aestronglyMeasurable (fun y _ => hg' y)
    rw [Real.dist_eq, abs_le] at hb
    constructor <;> linarith
  · intro x hx
    have hz (y : E) (hy : dist y x < r) : g y = 0 := by
      have hl : infDist y D ≤ 2*r := by
        linarith [infDist_le_infDist_add_dist (x := y) (y := x) (s := D)]
      unfold g
      rw [max_eq_right (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hl) hr.le),
        min_eq_left zero_le_one]
    exact (ContDiffBump.normed_convolution_eq_right (φ := φ) (μ := μ) (g := g)
      (x₀ := x) (fun y hy => (hz y hy).trans (hz x (by simpa)).symm)).trans (hz x (by simpa))
  · intro x hx
    have hz (y : E) (hy : dist y x < r) : g y = 1 := by
      have hl : 1 ≤ (infDist y D - 2*r)/r := by
        rw [le_div_iff₀ hr]
        linarith [infDist_le_infDist_add_dist (x := x) (y := y) (s := D), dist_comm x y]
      exact min_eq_right (hl.trans (le_max_left _ _))
    exact (ContDiffBump.normed_convolution_eq_right (φ := φ) (μ := μ) (g := g)
      (x₀ := x) (fun y hy => (hz y hy).trans (hz x (by simpa)).symm)).trans (hz x (by simpa))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [HasContDiffBump E] in
theorem cutoff_derivative_zero {χ : E → ℝ} {D : Set E} {r : ℝ}
    (h : ∀ y, 4*r ≤ infDist y D → χ y = 1) {x : E} (hx : 4*r < infDist x D) :
    fderiv ℝ χ x = 0 := by
  have he : χ =ᶠ[nhds x] (fun _ => (1 : ℝ)) := by
    filter_upwards [((continuous_infDist_pt D).continuousAt.eventually
      (lt_mem_nhds hx))] with y hy
    exact h y (le_of_lt hy)
  rw [he.fderiv_eq]
  simp

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [HasContDiffBump E] in
theorem cutoff_error_sq {χ : E → ℝ} {D : Set E} {r : ℝ}
    (hc : ∀ x, χ x ∈ Icc (0 : ℝ) 1)
    (hout : ∀ x, 4*r ≤ infDist x D → χ x = 1)
    (hd : ∀ x, ‖fderiv ℝ χ x‖ ≤ r⁻¹)
    (f : E → ℝ) (x : E) (v : E) (hv : ‖v‖ ≤ 1) :
    (χ x * f x - f x)^2 ≤ {y | infDist y D ≤ 4*r}.indicator (fun y => f y ^ 2) x ∧
    (f x * fderiv ℝ χ x v)^2 ≤ r⁻¹ ^ 2 *
      {y | infDist y D ≤ 4*r}.indicator (fun y => f y ^ 2) x := by
  by_cases hx : infDist x D ≤ 4*r
  · rw [indicator_of_mem hx]
    constructor
    · have h : (χ x - 1)^2 ≤ 1 := by nlinarith [(hc x).1, (hc x).2]
      rw [← sub_one_mul, mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg _) h
    · have h : ‖fderiv ℝ χ x v‖ ≤ r⁻¹ :=
        ((fderiv ℝ χ x).le_opNorm v).trans
          ((mul_le_of_le_one_right (norm_nonneg _) hv).trans (hd x))
      rw [mul_pow, mul_comm]
      exact mul_le_mul_of_nonneg_right (by simpa using pow_le_pow_left₀ (norm_nonneg _) h 2)
        (sq_nonneg _)
  · have h := lt_of_not_ge hx
    rw [indicator_of_notMem hx, hout x h.le, cutoff_derivative_zero hout h]
    simp

end LeanSolid.Math
