module

public import LeanSolid.Elastostatics.Sobolev.Existence
public import LeanSolid.Elastostatics.ElasticForm.Theorems
import Mathlib.Tactic.Positivity

/-!
# Clamped bodies with operator-valued stiffness

The graph uses ambient Cartesian L² components and full clamping by test-field
closure. The stiffness acts on strain fields, possibly nonlocally. Only symmetric
fields need a material lower bound. No pointwise tensor representation is asserted.
-/

public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open scoped InnerProductSpace
namespace LeanSolid.Elastostatics.Sobolev

variable {n : ℕ} {Ω : Set (Fin n → ℝ)}

/-- Korn and Poincaré combined, with a constant independent of the other directions. -/
theorem strainH_lower_slab (j : Fin n) {R : ℝ} (hΩ : Ω ⊆ {x | |x j| ≤ R})
    (U : H10 Ω) :
    (1 / 2 : ℝ) / (1 + 4 * R ^ 2) * ‖U‖ ^ 2 ≤ ‖strainH Ω U‖ ^ 2 := by
  have h := lameForm_H10_coercive (μ := 1 / 2) (lam := 0) (by norm_num)
    (by norm_num) j hΩ U
  rw [lameForm_self] at h
  norm_num at h ⊢
  exact h

variable (C : Mat n →L[ℝ] Mat n) {c : ℝ}
  (hc : 0 < c)
  (hC : ∀ E : Mat n, (∀ i j, E i j = E j i) → c * ‖E‖ ^ 2 ≤ ⟪C E, E⟫_ℝ)

include hc hC in
/-- Uniform positivity on symmetric fields suffices even on an unbounded slab. -/
theorem elasticForm_coercive_slab (j : Fin n) {R : ℝ} (hΩ : Ω ⊆ {x | |x j| ≤ R}) :
    IsCoercive (elasticForm (V := H10 Ω) (H := Mat n) (strainH Ω) C) := by
  refine ⟨c * ((1 / 2 : ℝ) / (1 + 4 * R ^ 2)), by positivity, fun U => ?_⟩
  rw [mul_assoc _ ‖U‖, ← sq, mul_assoc, elasticForm_apply]
  refine (mul_le_mul_of_nonneg_left (strainH_lower_slab j hΩ U) hc.le).trans
    (hC _ fun i k => ?_)
  rw [strainH_apply, strain_apply, strain_apply, add_comm]

include hc hC in
/-- Every continuous load has a unique fully clamped weak equilibrium. -/
theorem existsUnique_stiffness_clamped [NeZero n] (hΩ : Bornology.IsBounded Ω)
    (load : H10 Ω →L[ℝ] ℝ) :
    ∃! u : H10 Ω, IsWeakSolution (V := H10 Ω) (elasticForm (V := H10 Ω) (H := Mat n) (strainH Ω) C) load u := by
  obtain ⟨R, hR⟩ := exists_slab hΩ
  exact existsUnique_weakSolution (V := H10 Ω) _ load (elasticForm_coercive_slab C hc hC 0 hR)

end LeanSolid.Elastostatics.Sobolev

