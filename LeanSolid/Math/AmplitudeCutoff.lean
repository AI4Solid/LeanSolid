module

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! Smooth scalar truncation with a scale-independent Lipschitz constant. -/
public section
open Metric
open scoped ContDiff NNReal
namespace LeanSolid.Math

/-- Truncation preserves small values, decreases absolute values and
has a derivative bound independent of the prescribed amplitude. -/
theorem smooth_amplitude_cutoff :
    ∃ C : ℝ≥0, ∀ k : ℝ, 0 < k → ∃ T : ℝ → ℝ,
      ContDiff ℝ ∞ T ∧ LipschitzWith C T ∧
      (∀ x, |x| ≤ k → T x = x) ∧ (∀ x, |T x| ≤ |x|) ∧
      (∀ x, |T x| ≤ 2*k) ∧ (∀ x, ‖fderiv ℝ T x‖ ≤ C) := by
  let φ : ContDiffBump (0 : ℝ) := ⟨1,2,by norm_num,by norm_num⟩
  let g : ℝ → ℝ := fun x => φ x * x
  have hg : ContDiff ℝ ∞ g := φ.contDiff.mul contDiff_id
  have hs : HasCompactSupport g := φ.hasCompactSupport.mul_right (f' := id)
  obtain ⟨C,hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hs hg (by simp)
  refine ⟨C, fun k hk => ?_⟩
  let T : ℝ → ℝ := fun x => k * g (x/k)
  have ht : LipschitzWith C T := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have h := hC.dist_le_mul (x/k) (y/k)
    rw [Real.dist_eq, Real.dist_eq, ← sub_div, abs_div, abs_of_pos hk] at h
    rw [Real.dist_eq, Real.dist_eq]
    unfold T
    rw [← mul_sub, abs_mul, abs_of_pos hk]
    exact (mul_le_mul_of_nonneg_left h hk.le).trans_eq (by field_simp)
  have eq (x : ℝ) : T x = φ (x/k) * x := by
    unfold T g
    field_simp
  have ha (x : ℝ) : |T x| ≤ |x| := by
    rw [eq, abs_mul, abs_of_nonneg φ.nonneg]
    exact mul_le_of_le_one_left (abs_nonneg _) φ.le_one
  refine ⟨T, contDiff_const.mul (hg.comp (contDiff_id.div_const k)),ht,?_,ha,?_,
    fun _ => norm_fderiv_le_of_lipschitz ℝ ht⟩
  · intro x hx
    rw [eq, φ.one_of_mem_closedBall, one_mul]
    rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_div, abs_of_pos hk]
    exact (div_le_one hk).mpr hx
  · intro x
    by_cases hx : |x| ≤ 2*k
    · exact (ha x).trans hx
    rw [eq, φ.zero_of_le_dist, zero_mul, abs_zero]
    · positivity
    rw [dist_zero_right, Real.norm_eq_abs, abs_div, abs_of_pos hk]
    exact (le_div_iff₀ hk).mpr (le_of_not_ge hx)

end LeanSolid.Math
