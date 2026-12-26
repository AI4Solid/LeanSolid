module

public import LeanSolid.Constitutive.Hyperelasticity.Ericksen.Spatial.Representation.Finite.Descent
import LeanSolid.ContinuumMechanics.Theorems
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Finite regularity of the spatial and material laws -/

@[expose] public section

noncomputable section
namespace LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial.Representation.Finite

open LeanSolid.Math LeanSolid.ContinuumMechanics
open LeanSolid.ContinuumMechanics.Hyperelasticity
open scoped ContDiff Matrix.Norms.Operator Topology
open Filter

theorem finite_assemble {k : ℕ} {W : ℕ → V → ℝ} (hw : ∀ n, ContDiff ℝ k (W n))
    {s : V} (hs : 0 < s 2) : ContDiffAt ℝ k (assemble W) s := by
  obtain ⟨n, hn⟩ := exists_nat_gt (height s)
  have h (i : ℕ) : ContDiffAt ℝ ∞ (weight i) s := by
    cases i with
    | zero => exact smooth_plateau 0 hs
    | succ i => exact (smooth_plateau (i + 1) hs).sub (smooth_plateau i hs)
  have hf : ContDiffAt ℝ k (fun t => ∑ i ∈ Finset.range (n + 1), weight i t * W i t) s :=
    ContDiffAt.sum fun i _ => ((h i).of_le (by simp)).mul (hw i).contDiffAt
  apply hf.congr_of_eventuallyEq
  filter_upwards [(smooth_height hs).continuousAt.eventually (gt_mem_nhds hn)] with t ht
  exact assemble_fin W (s := t) (n := n) (le_of_lt ht)

theorem positive_factor {k : ℕ} {f : V → ℝ}
    (hf : ContDiffOn ℝ ((3 * k : ℕ) : ℕ∞ω) f positive)
    (hs : PermInvariantOn positive f) :
    ∃ W : V → ℝ, ContDiffOn ℝ k W {s : V | 0 < s 2} ∧
      ∀ u ∈ positive, f u = W (elementary u) := by
  obtain ⟨W, hw⟩ := Classical.axiomOfChoice fun n : ℕ =>
    symmetric_factor (k := k) (finite_truncation hf (n + 1)) (symmetric_truncation hs _)
  exact ⟨assemble W, fun _ hx => (finite_assemble (fun n => (hw n).1) hx).contDiffWithinAt,
    fun _ hu => assemble_value (fun n => (hw n).2) hu⟩

theorem finite_representation {k : ℕ} {E : Mat → ℝ}
    (hi : IsIsotropic E) (he : ContDiffOn ℝ ((3 * k : ℕ) : ℕ∞ω) E metrics) :
    ∃ W : V → ℝ, SpatialLaw k W ∧ Represents E W := by
  obtain ⟨W, hw, h⟩ := positive_factor (k := k) (finite_axes he) (axes_invariant hi)
  exact ⟨W, ⟨{s | 0 < s 2}, isOpen_lt continuous_const (continuous_apply _),
    fun _ ha => ha.det_pos, hw⟩, representation_of_axes hi h⟩

theorem order_floor {r : ℕ} {E : Mat → ℝ}
    (hi : IsIsotropic E) (he : ContDiffOn ℝ r E metrics) :
    ∃ W : V → ℝ, SpatialLaw (r / 3) W ∧ Represents E W := by
  exact finite_representation hi (he.of_le (Nat.cast_le.mpr (by omega)))

theorem six_to_two {E : Mat → ℝ}
    (hi : IsIsotropic E) (he : ContDiffOn ℝ 6 E metrics) :
    ∃ W : V → ℝ, SpatialLaw 2 W ∧ Represents E W ∧
      MaterialLaw 2 (W ∘ reciprocalTriple) ∧
      ∀ F : Mat, 0 < jacobian F →
        E (leftCauchyGreen F)⁻¹ = storedEnergy (W ∘ reciprocalTriple) F := by
  obtain ⟨W, hw, h⟩ := finite_representation (k := 2) hi (by simpa using he)
  refine ⟨W, hw, h, (reciprocal_iff 2 W).mp hw, fun F hF => ?_⟩
  exact (h _ (leftCauchyGreen_posDef F hF.ne').inv).trans (ericksenEnergy_eq W F hF)

end LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial.Representation.Finite
