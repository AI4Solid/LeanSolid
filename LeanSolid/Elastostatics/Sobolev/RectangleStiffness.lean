module

public import LeanSolid.Elastostatics.Sobolev.RectangleAveraging
public import LeanSolid.Elastostatics.ElasticForm.Theorems
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Operator stiffness on the bottom-fixed rectangle

Top traction uses the constructed L² trace. No lateral load term is added.
The material lower bound is needed only on symmetric strain fields.
-/

public section
open scoped InnerProductSpace
namespace LeanSolid.Elastostatics.Rectangle
variable {a b L : ℝ}

theorem bottomFixed_korn (hab : a < b) (hL : 0 < L) :
    ∃ K : ℝ, 0 < K ∧ ∀ U : bottomFixedSpace a b L,
      ‖U‖ ≤ K * ‖rectangleStrain (U : Graph a b L)‖ := by
  obtain ⟨D, hD, hd⟩ := rectangle_second_korn hab hL
  exact rectangle_korn_of_compact_displacement hD hd (rectangleDisplacement_compact hab hL)
    (rectangle_strain_kernel hab.le hL)

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
/-- Mixed equilibrium for a bounded linear strain-field law, including anisotropic laws. -/
theorem existsUnique_rectangle_stiffness (hab : a < b) (hL : 0 < L)
    (C : Strain a b L →L[ℝ] Strain a b L) {c : ℝ} (hc : 0 < c)
    (hC : ∀ E : Strain a b L, (∀ i j, E i j = E j i) → c * ‖E‖ ^ 2 ≤ ⟪C E, E⟫_ℝ)
    (t : Vec (Edge a b)) (body : bottomFixedSpace a b L →L[ℝ] ℝ) :
    ∃! U : bottomFixedSpace a b L, ∀ V : bottomFixedSpace a b L,
      ⟪C (rectangleStrain U.val), rectangleStrain V.val⟫_ℝ =
        body V + topTractionLoad hL t V := by
  let : CompleteSpace (bottomFixedSpace a b L) :=
    (Submodule.isClosed_topologicalClosure (LinearMap.range (trialGraph a b L))).completeSpace_coe
  let ε := (rectangleStrain (a := a) (b := b) (L := L)).comp (bottomFixedSpace a b L).subtypeL
  obtain ⟨K, hK, hk⟩ := bottomFixed_korn hab hL
  have hco : IsCoercive (elasticForm (V := bottomFixedSpace a b L) (H := Strain a b L) ε C) := by
    refine ⟨c / K ^ 2, by positivity, fun U => ?_⟩
    rw [mul_assoc, ← sq, elasticForm_apply]
    refine le_trans ?_ (hC (rectangleStrain U.val) fun i j => by
      rw [rectangleStrain_apply, rectangleStrain_apply, add_comm])
    have h := pow_le_pow_left₀ (norm_nonneg U) (hk U) 2
    rw [mul_pow] at h
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_right_comm c _ (K ^ 2), mul_assoc]
    exact mul_le_mul_of_nonneg_left h hc.le
  have h := existsUnique_weakSolution (V := bottomFixedSpace a b L) _
    (body + topTractionLoad hL t) hco
  simpa only [IsWeakSolution, elasticForm_apply, ε, ContinuousLinearMap.comp_apply,
    Submodule.subtypeL_apply, add_apply] using h

/-- The planar trace bound holds on the full graph, independently of boundary data. -/
theorem rectangleDiv_sq_le (U : Graph a b L) :
    ‖rectangleDiv U‖ ^ 2 ≤ 2 * ‖rectangleStrain U‖ ^ 2 := by
  have diag (i : Fin 2) : rectangleStrain U i i = derivativeEntry i i U := by
    rw [rectangleStrain_apply, ← two_smul ℝ, smul_smul]
    norm_num
  rw [rectangleDiv_apply, ← diag 0, ← diag 1]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
  simp only [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  nlinarith only [sq_nonneg (‖rectangleStrain U 0 0‖ - ‖rectangleStrain U 1 1‖),
    sq_nonneg ‖rectangleStrain U 0 1‖, sq_nonneg ‖rectangleStrain U 1 0‖]

set_option maxHeartbeats 1200000 in
/-- The entire positive planar Lamé energy range, including negative first
Lamé parameters, for the same fixed bottom and prescribed top traction. -/
theorem existsUnique_rectangle_positive_energy (hab : a < b) (hL : 0 < L)
    {μ lam : ℝ} (hμ : 0 < μ) (hbulk : 0 < lam + μ)
    (t : Vec (Edge a b)) (body : bottomFixedSpace a b L →L[ℝ] ℝ) :
    ∃! U, IsRectangleWeakSolution hL μ lam t body U := by
  by_cases hl : 0 ≤ lam
  · exact existsUnique_rectangle_weak_solution hab hL hμ hl t body
  obtain ⟨K, hK, hk⟩ := bottomFixed_korn hab hL
  let : CompleteSpace (bottomFixedSpace a b L) :=
    (Submodule.isClosed_topologicalClosure (LinearMap.range (trialGraph a b L))).completeSpace_coe
  have hcoer (U : bottomFixedSpace a b L) :
      2 * (lam + μ) / K ^ 2 * ‖U‖ ^ 2 ≤ rectangleLameForm μ lam U U := by
    rw [rectangleLameForm, Sobolev.lameForm_self]
    change _ ≤ 2 * μ * ‖rectangleStrain U.val‖ ^ 2 + lam * ‖rectangleDiv U.val‖ ^ 2
    have hs := pow_le_pow_left₀ (norm_nonneg U) (hk U) 2
    rw [mul_pow] at hs
    have h := mul_le_mul_of_nonneg_left hs (show 0 ≤ 2 * (lam + μ) / K ^ 2 by positivity)
    rw [← mul_assoc (2 * (lam + μ) / K ^ 2), div_mul_cancel₀ _ (pow_ne_zero _ hK.ne')] at h
    refine h.trans ?_
    linarith only [mul_le_mul_of_nonpos_left (rectangleDiv_sq_le U.val) (le_of_not_ge hl)]
  have h := Sobolev.existsUnique_lame (by positivity : 0 < 2 * (lam + μ) / K ^ 2) hcoer
    (body + topTractionLoad hL t)
  simpa only [IsRectangleWeakSolution, rectangleLameForm, add_apply] using h

end LeanSolid.Elastostatics.Rectangle
