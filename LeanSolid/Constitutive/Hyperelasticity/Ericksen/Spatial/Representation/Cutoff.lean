module

public import LeanSolid.Constitutive.Hyperelasticity.Ericksen.Spatial.Representation.Cauchy
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Smooth discriminant cutoff and polynomial derivative bounds -/

@[expose] public section

noncomputable section
namespace LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial.Representation

open Real Metric Filter
open scoped ContDiff Topology

theorem compact_derivatives {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : ContDiff ℝ ∞ f) {K : Set E} (hk : IsCompact K) (n : ℕ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ x ∈ K, ∀ i ≤ n, ‖iteratedFDeriv ℝ i f x‖ ≤ A := by
  have h (i : ℕ) := hk.exists_bound_of_continuousOn
    (hf.continuous_iteratedFDeriv (m := i) (by simp)).continuousOn
  induction n with
  | zero =>
    obtain ⟨B, hb⟩ := h 0
    refine ⟨max 1 B, le_max_left _ _, fun x hx i hi => ?_⟩
    obtain rfl := Nat.eq_zero_of_le_zero hi
    exact (hb x hx).trans (le_max_right _ _)
  | succ n ih =>
    obtain ⟨A, ha, hA⟩ := ih
    obtain ⟨B, hb⟩ := h (n + 1)
    refine ⟨max A B, ha.trans (le_max_left _ _), fun x hx i hi => ?_⟩
    rcases Nat.eq_or_lt_of_le hi with rfl | hi
    · exact (hb x hx).trans (le_max_right _ _)
    · exact (hA x hx i (Nat.lt_succ_iff.mp hi)).trans (le_max_left _ _)

theorem plateau_bound {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x : E} {c : F}
    (h : f =ᶠ[𝓝 x] fun _ => c) (i : ℕ) : ‖iteratedFDeriv ℝ i f x‖ ≤ ‖c‖ := by
  rw [(h.iteratedFDeriv ℝ i).eq_of_nhds]
  cases i with
  | zero => simp
  | succ i => simp [iteratedFDeriv_succ_const]

/-- Smooth transition from zero to one between minus one and minus one half. -/
def eta (t : ℝ) := Real.smoothTransition (2 * t + 2)

theorem eta_bound (n : ℕ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ x : ℝ, ∀ i ≤ n, ‖iteratedFDeriv ℝ i eta x‖ ≤ A := by
  have hf : ContDiff ℝ ∞ eta := Real.smoothTransition.contDiff.comp
    (show ContDiff ℝ ∞ fun x : ℝ => 2 * x + 2 by fun_prop)
  obtain ⟨A, ha, h⟩ := compact_derivatives hf (isCompact_Icc (a := -1) (b := 0)) n
  refine ⟨A, ha, fun x i hi => ?_⟩
  by_cases hl : x < -1
  · have he : eta =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [gt_mem_nhds hl] with y hy
      exact Real.smoothTransition.zero_of_nonpos (by linarith)
    exact (plateau_bound he i).trans (by simp; linarith)
  by_cases hu : 0 < x
  · have he : eta =ᶠ[𝓝 x] fun _ => 1 := by
      filter_upwards [lt_mem_nhds hu] with y hy
      exact Real.smoothTransition.one_of_one_le (by linarith)
    exact (plateau_bound he i).trans (by simpa using ha)
  exact h x ⟨le_of_not_gt hl, le_of_not_gt hu⟩ i hi

/-- Smooth cutoff in the discriminant at scale L. -/
def cutoff (L : ℝ) : V → ℝ := eta ∘ (L ^ 6 • disc)

theorem smooth_cutoff (L : ℝ) : ContDiff ℝ ∞ (cutoff L) := by
  change ContDiff ℝ ∞ (fun s : V => Real.smoothTransition (2 * (L ^ 6 * disc s) + 2))
  exact Real.smoothTransition.contDiff.comp
    (show ContDiff ℝ ∞ (fun s : V => 2 * (L ^ 6 * disc s) + 2) by unfold disc; fun_prop)

theorem cutoff_derivative_bound (n : ℕ) (R : ℝ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (s : V) (L : ℝ), ‖s‖ ≤ R → 1 ≤ L →
      ‖iteratedFDeriv ℝ n (cutoff L) s‖ ≤ A * L ^ (6 * n) := by
  have hd : ContDiff ℝ ∞ disc := by unfold disc; fun_prop
  have he : ContDiff ℝ ∞ eta := Real.smoothTransition.contDiff.comp
    (show ContDiff ℝ ∞ fun x : ℝ => 2 * x + 2 by fun_prop)
  obtain ⟨B, hb, hB⟩ := compact_derivatives hd (isCompact_closedBall 0 R) n
  obtain ⟨C, hc, hC⟩ := eta_bound n
  have hb0 : 0 ≤ B := by linarith
  have hc0 : 0 ≤ C := by linarith
  refine ⟨n.factorial * C * B ^ n, by positivity, fun s L hs hl => ?_⟩
  have hk : s ∈ closedBall (0 : V) R := by simpa using hs
  have hm : 1 ≤ L ^ 6 := one_le_pow₀ hl
  have h (i : ℕ) (hi : 1 ≤ i) (hin : i ≤ n) :
      ‖iteratedFDeriv ℝ i (L ^ 6 • disc) s‖ ≤ (L ^ 6 * B) ^ i := by
    rw [iteratedFDeriv_const_smul_apply (hd.of_le (by simp : (i : ℕ∞ω) ≤ ∞)).contDiffAt,
      norm_smul, Real.norm_of_nonneg (by linarith : 0 ≤ L ^ 6)]
    exact (mul_le_mul_of_nonneg_left (hB s hk i hin) (by linarith : 0 ≤ L ^ 6)).trans
      (le_self_pow₀ (one_le_mul_of_one_le_of_one_le hm hb) (by omega))
  have hsmooth : ContDiff ℝ ∞ (L ^ 6 • disc) := contDiff_const.smul hd
  refine (norm_iteratedFDeriv_comp_le he hsmooth (by simp : (n : ℕ∞ω) ≤ ∞) s
    (hC _) h).trans ?_
  rw [mul_pow, pow_mul]
  exact le_of_eq (by ring)

theorem norm_complexify (s : V) : ‖complexify s‖ = ‖s‖ := by
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
    change ‖(s i : ℂ)‖ ≤ _
    rw [Complex.norm_real]
    exact norm_le_pi_norm _ _
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
    rw [← Complex.norm_real]
    exact norm_le_pi_norm (complexify s) i

/-- The frequency weight `1 + ‖ξ‖`. -/
def scale (ξ : Frequency) := 1 + ‖ξ‖

/-- Averaged wave kernel in the invariants, multiplied by the cutoff at the scale of ξ. -/
def localized (ξ : Frequency) (s : V) : ℂ :=
  cutoff (scale ξ) s • kernel ξ (complexify s)

theorem localized_elementary (ξ : Frequency) (u : V) :
    localized ξ (elementary u) = averagedWave u ξ := by
  have h : cutoff (scale ξ) (elementary u) = 1 := by
    apply Real.smoothTransition.one_of_one_le
    change 1 ≤ 2 * (scale ξ ^ 6 * disc (elementary u)) + 2
    have := disc_nonneg u
    have : 0 ≤ scale ξ ^ 6 * disc (elementary u) := by positivity
    linarith
  rw [localized, h, one_smul, kernel_elementary]

theorem localized_vanish {ξ : Frequency} {s : V} (hd : scale ξ ^ 6 * disc s < -1)
    (n : ℕ) : ‖iteratedFDeriv ℝ n (localized ξ) s‖ ≤ 0 := by
  have hc : Continuous (fun t => scale ξ ^ 6 * disc t) := by unfold disc; fun_prop
  have he : localized ξ =ᶠ[𝓝 s] fun _ => 0 := by
    filter_upwards [hc.continuousAt.eventually (gt_mem_nhds hd)] with t ht
    have h : cutoff (scale ξ) t = 0 := by
      apply Real.smoothTransition.zero_of_nonpos
      change 2 * (scale ξ ^ 6 * disc t) + 2 ≤ 0
      change scale ξ ^ 6 * disc t < -1 at ht
      linarith
    rw [localized, h, zero_smul]
  simpa using plateau_bound he n

theorem localized_bound (n : ℕ) {R : ℝ} (hr : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (s : V) (ξ : Frequency), ‖s‖ ≤ R →
      ‖iteratedFDeriv ℝ n (localized ξ) s‖ ≤ C * scale ξ ^ (6 * n) := by
  obtain ⟨A, ha⟩ := Classical.axiomOfChoice (fun i => cutoff_derivative_bound i R)
  obtain ⟨B, hb⟩ := Classical.axiomOfChoice (fun i => kernel_derivative_bound i hr)
  have ha0 (i) := (ha i).1
  have hb0 (i) := (hb i).1
  let D (i : ℕ) : ℝ := n.choose i * A i * B (n - i)
  have hd (i) : 0 ≤ D i := mul_nonneg (mul_nonneg (by positivity) (ha0 i)) (hb0 _)
  have hc : 0 ≤ ∑ i ∈ Finset.range (n + 1), D i := Finset.sum_nonneg fun i _ => hd i
  refine ⟨_, hc, fun s ξ hs => ?_⟩
  have hl : 1 ≤ scale ξ := le_add_of_nonneg_right (norm_nonneg _)
  have hx : ‖ξ‖ ≤ scale ξ := le_add_of_nonneg_left zero_le_one
  have hp : 0 ≤ scale ξ := zero_le_one.trans hl
  rcases lt_or_ge (scale ξ ^ 6 * disc s) (-1) with h | h
  · exact (localized_vanish h n).trans (by positivity)
  have hk := ((smooth_kernel ξ).restrict_scalars ℝ).comp complexify.contDiff
  refine (norm_iteratedFDeriv_smul_le (smooth_cutoff (scale ξ)) hk s
    (by simp : (n : ℕ∞ω) ≤ ∞)).trans ?_
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  have hi' := Finset.mem_range.mp hi
  have hu := (ha i).2 s (scale ξ) hs hl
  have hv := (hb (n - i)).2 s ξ (scale ξ) (by rwa [norm_complexify]) hl hx h
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (n.choose i))) hv
    (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (ha0 _) (by positivity)))).trans ?_
  calc
    _ = D i * scale ξ ^ (6 * i + 3 * (n - i)) := by rw [pow_add]; unfold D; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl (by omega)) (hd i)

end LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial.Representation
