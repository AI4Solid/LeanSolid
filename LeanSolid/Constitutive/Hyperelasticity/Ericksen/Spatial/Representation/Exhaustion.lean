module

public import LeanSolid.Constitutive.Hyperelasticity.Ericksen.Spatial.Representation.Integral
public import LeanSolid.Constitutive.Hyperelasticity.Ericksen.Spatial.Representation.Simple
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Compact truncations in the open positive octant -/

@[expose] public section

noncomputable section
namespace LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial.Representation

open LeanSolid.ContinuumMechanics.Hyperelasticity
open Real Filter Metric
open scoped ContDiff Topology

theorem elementary_positive {u : V} (hu : u ∈ positive) : 0 < elementary u 2 := by
  rw [elementary, rivlin_diagonal_invariants]
  exact mul_pos (mul_pos (hu 0) (hu 1)) (hu 2)

/-- Exhaustion function of the positive invariants, growing with the trace and with the inverse
determinant. -/
def height (s : V) := s 0 + (s 2)⁻¹

theorem height_bounds {u : V} (hu : u ∈ positive) :
    ‖u‖ ≤ height (elementary u) ∧ (elementary u 2)⁻¹ ≤ height (elementary u) := by
  have hp := inv_pos.mpr (elementary_positive hu)
  have ht : ‖u‖ ≤ elementary u 0 := by
    rw [elementary, rivlin_diagonal_invariants]
    change ‖u‖ ≤ u 0 + u 1 + u 2
    have h0 := hu 0
    have h1 := hu 1
    have h2 := hu 2
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
    rw [Real.norm_eq_abs, abs_of_pos (hu i)]
    fin_cases i <;> simp <;> linarith
  exact ⟨ht.trans (le_add_of_nonneg_right hp.le),
    le_add_of_nonneg_left ((norm_nonneg _).trans ht)⟩

theorem compact_enclosure (R : ℝ) :
    ∃ K : Set V, IsCompact K ∧ K ⊆ positive ∧
      ∀ u ∈ positive, height (elementary u) ≤ R → u ∈ K := by
  let H : Set V := {u | ∀ i, 0 ≤ u i}
  have hh : IsClosed H := by
    simp only [H, Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
  have hd : IsClosed {u : V | 1 ≤ R * elementary u 2} :=
    isClosed_le continuous_const (continuous_const.mul
      ((continuous_apply _).comp smooth_elementary.continuous))
  refine ⟨_, (isCompact_closedBall (0 : V) R).inter_right (hh.inter hd), ?_, ?_⟩
  · rintro u ⟨_, hu, ht⟩ i
    change 1 ≤ R * elementary u 2 at ht
    have hn : elementary u 2 ≠ 0 := fun h => by rw [h, mul_zero] at ht; linarith
    apply lt_of_le_of_ne (hu i)
    intro he
    apply hn
    rw [elementary, rivlin_diagonal_invariants]
    change u 0 * u 1 * u 2 = 0
    fin_cases i <;> simp at he <;> simp [← he]
  · intro u hu hr
    obtain ⟨ha, hb⟩ := height_bounds hu
    refine ⟨by simpa using ha.trans hr, fun i => (hu i).le, ?_⟩
    exact (div_le_iff₀ (elementary_positive hu)).mp (by simpa using hb.trans hr)

theorem smooth_height {s : V} (hs : 0 < s 2) : ContDiffAt ℝ ∞ height s := by
  have h (i : Fin 3) : ContDiffAt ℝ ∞ (fun t : V => t i) s := by fun_prop
  exact (h 0).add ((h 2).inv hs.ne')

/-- Smooth cutoff equal to one where the height is at most n and zero where it is at least `n +
1`. -/
def plateau (n : ℕ) (s : V) := Real.smoothTransition ((n : ℝ) + 1 - height s)

theorem smooth_plateau (n : ℕ) {s : V} (hs : 0 < s 2) :
    ContDiffAt ℝ ∞ (plateau n) s :=
  Real.smoothTransition.contDiffAt.comp s
    ((contDiffAt_const (c := (n : ℝ) + 1)).sub (smooth_height hs))

theorem plateau_one {n : ℕ} {s : V} (hs : height s ≤ n) : plateau n s = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem plateau_zero {n : ℕ} {s : V} (hs : (n : ℝ) + 1 ≤ height s) : plateau n s = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

open scoped Classical in

/-- Product of f and the nth plateau on positive eigenvalue triples, extended by zero. -/
def truncation (f : V → ℝ) (n : ℕ) (u : V) :=
  if u ∈ positive then plateau n (elementary u) * f u else 0

theorem truncation_support (f : V → ℝ) (n : ℕ) :
    ∃ K : Set V, IsCompact K ∧ K ⊆ positive ∧ Function.support (truncation f n) ⊆ K := by
  obtain ⟨K, hk, hp, hh⟩ := compact_enclosure (n + 1)
  refine ⟨K, hk, hp, fun u hu => ?_⟩
  change truncation f n u ≠ 0 at hu
  by_cases h : u ∈ positive
  · apply hh u h
    by_contra! h'
    exact hu (by simp [truncation, h, plateau_zero (n := n) h'.le])
  · exact (hu (by simp [truncation, h])).elim

theorem compact_truncation (f : V → ℝ) (n : ℕ) : HasCompactSupport (truncation f n) := by
  obtain ⟨K, hk, _, hu⟩ := truncation_support f n
  exact HasCompactSupport.intro hk fun u h => Classical.byContradiction fun he => h (hu he)

theorem smooth_truncation {f : V → ℝ} (hf : ContDiffOn ℝ ∞ f positive) (n : ℕ) :
    ContDiff ℝ ∞ (truncation f n) := by
  refine contDiff_iff_contDiffAt.mpr fun u => ?_
  by_cases hu : u ∈ positive
  · have hc := (smooth_plateau n (elementary_positive hu)).comp u smooth_elementary.contDiffAt
    apply (hc.mul (hf.contDiffAt (positive_open.mem_nhds hu))).congr_of_eventuallyEq
    filter_upwards [positive_open.mem_nhds hu] with x hx
    simp [truncation, hx]
  · obtain ⟨K, hk, hp, hs⟩ := truncation_support f n
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    have h : u ∈ Kᶜ := fun h => hu (hp h)
    filter_upwards [hk.isClosed.isOpen_compl.mem_nhds h] with x hx
    exact Classical.byContradiction fun he => hx (hs he)

theorem symmetric_truncation {f : V → ℝ} (hs : PermInvariantOn positive f) (n : ℕ) :
    PermInvariantOn Set.univ (truncation f n) := by
  intro u _ σ
  have he := (elementary_eq_iff_perm u (u ∘ σ)).mpr ⟨σ, rfl⟩
  have hp : u ∘ σ ∈ positive ↔ u ∈ positive := by
    refine ⟨fun h i => ?_, fun h i => h (σ i)⟩
    simpa using h (σ.symm i)
  by_cases hu : u ∈ positive
  · simp [truncation, hp, hu, ← he, hs u hu σ]
  · simp [truncation, hp, hu]

end LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial.Representation
