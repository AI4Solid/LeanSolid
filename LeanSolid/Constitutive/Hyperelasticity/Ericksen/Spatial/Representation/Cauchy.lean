module

public import LeanSolid.Constitutive.Hyperelasticity.Ericksen.Spatial.Representation.Cubic
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Cauchy estimates and restriction to the real coefficient space -/

@[expose] public section

noncomputable section
namespace LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial.Representation

open Real Metric
open scoped ContDiff Topology

theorem cauchy_one {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    {F : CV → G} (hf : Differentiable ℂ F) {s : CV} {r C : ℝ}
    (hr : 0 < r) (hc : 0 ≤ C) (h : ∀ t, dist t s ≤ r → ‖F t‖ ≤ C) :
    ‖fderiv ℂ F s‖ ≤ C / r := by
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro v hv
  let line (z : ℂ) := s + z • v
  have hl : Differentiable ℂ line := by unfold line; fun_prop
  have hd : HasDerivAt line v 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0 : ℂ)).smul_const v).const_add s)
  have he : deriv (F ∘ line) 0 = fderiv ℂ F s v := by
    rw [((hf (line 0)).hasFDerivAt.comp_hasDerivAt _ hd).deriv]
    simp [line]
  rw [← he]
  apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr (hf.comp hl).diffContOnCl
  intro z hz
  apply h
  simpa [line, dist_eq_norm, norm_smul, hv] using (mem_sphere.mp hz).le

theorem cauchy_all (n : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {F : CV → ℂ}, ContDiff ℂ ∞ F →
      ∀ {s : CV} {r C : ℝ}, 0 < r → 0 ≤ C → (∀ t, dist t s ≤ r → ‖F t‖ ≤ C) →
        ‖iteratedFDeriv ℂ n F s‖ ≤ A * C * (r⁻¹) ^ n := by
  induction n with
  | zero =>
    refine ⟨1, zero_le_one, fun {F} _ {s r C} hr _ h => ?_⟩
    simpa [norm_iteratedFDeriv_zero] using h s (by simpa using hr.le)
  | succ n ih =>
    obtain ⟨A, ha, hi⟩ := ih
    refine ⟨A * 2 ^ n * 2, by positivity, fun {F} hf {s r C} hr hc h => ?_⟩
    rw [← norm_fderiv_iteratedFDeriv]
    have hs : Differentiable ℂ (iteratedFDeriv ℂ n F) :=
      hf.differentiable_iteratedFDeriv (mod_cast ENat.natCast_lt_top n)
    refine (cauchy_one hs (s := s) (r := r / 2)
      (C := A * C * ((r / 2)⁻¹) ^ n) (by positivity) (by positivity) ?_).trans ?_
    · intro t ht
      apply hi hf (by positivity) hc
      intro z hz
      exact h z (by linarith [dist_triangle z t s])
    · rw [inv_div, div_eq_mul_inv (2 : ℝ), mul_pow, div_eq_mul_inv, inv_div,
        div_eq_mul_inv, pow_succ]
      exact le_of_eq (by ring)

theorem real_derivative_bound {F : CV → ℂ} (hf : ContDiff ℂ ∞ F) (s : V) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (F ∘ complexify) s‖ ≤
      ‖iteratedFDeriv ℂ n F (complexify s)‖ * ‖complexify‖ ^ n := by
  have h : ContDiffAt ℂ (n : ℕ∞ω) F (complexify s) := (hf.of_le (by simp)).contDiffAt
  rw [complexify.iteratedFDeriv_comp_right (hf.restrict_scalars ℝ) s (by simp : (n : ℕ∞ω) ≤ ∞),
    ← h.restrictScalars_iteratedFDeriv (𝕜 := ℝ)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp

theorem kernel_derivative_bound (n : ℕ) {R : ℝ} (hr : 0 ≤ R) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (s : V) (ξ : Frequency) (L : ℝ), ‖complexify s‖ ≤ R →
      1 ≤ L → ‖ξ‖ ≤ L → -1 ≤ L ^ 6 * disc s →
      ‖iteratedFDeriv ℝ n (kernel ξ ∘ complexify) s‖ ≤ A * L ^ (3 * n) := by
  obtain ⟨B, hb, h⟩ := cauchy_all n
  have ha : 0 < allowance R := by simp only [allowance]; positivity
  refine ⟨B * Real.exp (4 * π) ^ 3 * allowance R ^ n * ‖complexify‖ ^ n, by positivity,
    fun s ξ L hs hl hξ hd => ?_⟩
  have hp : 0 < L := by linarith
  refine (real_derivative_bound (smooth_kernel ξ) s n).trans ?_
  have hK := h (smooth_kernel ξ) (s := complexify s)
    (r := L⁻¹ ^ 3 / allowance R) (by positivity)
    (C := Real.exp (4 * π) ^ 3) (by positivity) (fun t ht => kernel_bound hs hl hξ hd ht)
  refine (mul_le_mul_of_nonneg_right hK (by positivity : 0 ≤ ‖complexify‖ ^ n)).trans ?_
  rw [inv_div, inv_pow, div_inv_eq_mul, mul_pow, pow_mul]
  exact le_of_eq (by ring)

end LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial.Representation
