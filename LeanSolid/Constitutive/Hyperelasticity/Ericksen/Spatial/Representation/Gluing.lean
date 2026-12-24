module

public import LeanSolid.Constitutive.Hyperelasticity.Ericksen.Spatial.Representation.Exhaustion
import LeanSolid.ContinuumMechanics.Theorems
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Locally finite assembly of the smooth isotropic energy -/

@[expose] public section

noncomputable section
namespace LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial.Representation

open LeanSolid.Math LeanSolid.ContinuumMechanics
open LeanSolid.ContinuumMechanics.Hyperelasticity
open Filter
open scoped ContDiff Topology Matrix.Norms.Operator

/-- Telescoping partition weights given by differences of successive plateaus. -/
def weight : ℕ → V → ℝ
  | 0 => plateau 0
  | n + 1 => plateau (n + 1) - plateau n

theorem weight_sum (s : V) (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), weight i s = plateau n s := by
  induction n with
  | zero => simp [weight]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, weight, Pi.sub_apply]
    ring

theorem weight_active {n : ℕ} {s : V} (hw : weight n s ≠ 0) : plateau (n + 1) s = 1 := by
  apply plateau_one
  by_contra! h
  apply hw
  cases n with
  | zero =>
    rw [weight]
    exact plateau_zero (by norm_num at h ⊢; linarith)
  | succ n =>
    rw [weight, Pi.sub_apply, plateau_zero, plateau_zero, sub_self] <;>
      push_cast at h ⊢ <;> linarith

/-- Locally finite weighted sum of the invariant representatives. -/
def assemble (W : ℕ → V → ℝ) (s : V) := ∑' i, weight i s * W i s

theorem assemble_fin (W : ℕ → V → ℝ) {s : V} {n : ℕ} (hs : height s ≤ n) :
    assemble W s = ∑ i ∈ Finset.range (n + 1), weight i s * W i s := by
  apply tsum_eq_sum
  intro i hi
  simp only [Finset.mem_range, not_lt] at hi
  cases i with
  | zero => omega
  | succ i =>
    have h : height s ≤ i := hs.trans (by exact_mod_cast Nat.le_of_succ_le_succ hi)
    have h' : height s ≤ ((i + 1 : ℕ) : ℝ) := h.trans (by simp)
    rw [weight, Pi.sub_apply, plateau_one h', plateau_one h, sub_self, zero_mul]

theorem smooth_assemble {W : ℕ → V → ℝ} (hw : ∀ n, ContDiff ℝ ∞ (W n))
    {s : V} (hs : 0 < s 2) : ContDiffAt ℝ ∞ (assemble W) s := by
  obtain ⟨n, hn⟩ := exists_nat_gt (height s)
  have h (i : ℕ) : ContDiffAt ℝ ∞ (weight i) s := by
    cases i with
    | zero => exact smooth_plateau 0 hs
    | succ i => exact (smooth_plateau (i + 1) hs).sub (smooth_plateau i hs)
  have hf : ContDiffAt ℝ ∞ (fun t => ∑ i ∈ Finset.range (n + 1), weight i t * W i t) s :=
    ContDiffAt.sum fun i _ => (h i).mul (hw i).contDiffAt
  apply hf.congr_of_eventuallyEq
  filter_upwards [(smooth_height hs).continuousAt.eventually (gt_mem_nhds hn)] with t ht
  exact assemble_fin W (s := t) (n := n) (le_of_lt ht)

theorem assemble_value {W : ℕ → V → ℝ} {f : V → ℝ}
    (hw : ∀ n u, truncation f (n + 1) u = W n (elementary u))
    {u : V} (hu : u ∈ positive) : f u = assemble W (elementary u) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (height (elementary u))
  rw [assemble_fin W hn.le]
  have he (i : ℕ) : weight i (elementary u) * W i (elementary u) =
      weight i (elementary u) * f u := by
    by_cases h : weight i (elementary u) = 0
    · simp [h]
    rw [← hw, truncation, ite_eq_left hu, weight_active h, one_mul]
  simp only [he, ← Finset.sum_mul, weight_sum, plateau_one hn.le, one_mul]

theorem positive_symmetric_factor {f : V → ℝ} (hf : ContDiffOn ℝ ∞ f positive)
    (hs : PermInvariantOn positive f) :
    ∃ W : V → ℝ, IsSpatialEnergy W ∧ ∀ u ∈ positive, f u = W (elementary u) := by
  obtain ⟨W, hw⟩ := Classical.axiomOfChoice fun n : ℕ =>
    compact_symmetric_factor (smooth_truncation hf (n + 1)) (compact_truncation f _)
      (symmetric_truncation hs _)
  refine ⟨assemble W, ?_, fun u hu => assemble_value (fun n => (hw n).2) hu⟩
  refine ⟨{s | 0 < s 2}, isOpen_lt continuous_const (continuous_apply _), ?_, ?_⟩
  · intro a ha
    exact ha.det_pos
  · exact fun s hs' => (smooth_assemble (fun n => (hw n).1) hs').contDiffWithinAt

theorem smooth_isotropic_iff_representation (E : Mat → ℝ) :
    (IsIsotropic E ∧ ContDiffOn ℝ ∞ E metrics) ↔
      ∃ W : V → ℝ, IsSpatialEnergy W ∧ Represents E W := by
  constructor
  · rintro ⟨hi, he⟩
    obtain ⟨W, hw, h⟩ := positive_symmetric_factor (smooth_axes he) (axes_invariant hi)
    exact ⟨W, hw, representation_of_axes hi h⟩
  · rintro ⟨W, hw, h⟩
    exact ⟨(isotropic_iff_representation E).mpr ⟨W, h⟩, smooth_of_representation hw h⟩

theorem material_energy_representation {E : Mat → ℝ}
    (hi : IsIsotropic E) (he : ContDiffOn ℝ ∞ E metrics) :
    ∃ W : V → ℝ, IsSpatialEnergy W ∧ Represents E W ∧
      IsSmoothEnergy (W ∘ reciprocalTriple) ∧
      ∀ F : Mat, 0 < jacobian F →
        E (leftCauchyGreen F)⁻¹ = storedEnergy (W ∘ reciprocalTriple) F := by
  obtain ⟨W, hw, h⟩ := (smooth_isotropic_iff_representation E).mp ⟨hi, he⟩
  refine ⟨W, hw, h, (spatial_energy_iff W).mp hw, fun F hF => ?_⟩
  exact (h _ (leftCauchyGreen_posDef F hF.ne').inv).trans (ericksenEnergy_eq W F hF)

end LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial.Representation
