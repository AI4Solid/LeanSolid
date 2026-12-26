module

public import LeanSolid.Constitutive.Hyperelasticity.Ericksen.Spatial.Representation.Finite.Chain
import LeanSolid.Math.Calculus.Theorems
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Algebra of the errors on the nonreal branch -/

@[expose] public section

noncomputable section
namespace LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial.Representation.Finite

open LeanSolid.Math LeanSolid.ContinuumMechanics
open LeanSolid.ContinuumMechanics.Hyperelasticity
open scoped ContDiff Matrix.Norms.Operator Topology
open Filter
variable {H : V → ℝ} {n N m : ℕ} {b : Fin N → ℝ}

theorem error_zero (hb : Moments m b) (H : V → ℝ) {v : V} (hv : v 2 = 0) :
    errorTerm b H v = 0 := by
  rw [errorTerm, blend_zero hb _ hv]
  simp [branch, side, hv]

theorem Joined.error_partial (h : Joined (n+3) b H) (i : Fin 3) (v : V) :
    partialDeriv (errorTerm b H) i v = partialDeriv (branch (-1) H) i v -
      blend (move b i) (partialDeriv (branch 1 H) i) v := by
  unfold errorTerm
  rw [partial_sub (h.minus.differentiable (by simp))
      ((blend_regular h.plus b).differentiable (by simp)),
    blend_partial (h.plus.differentiable (by simp))]

theorem Joined.blend_x (h : Joined (n+3) b H) {v : V} (hv : v 2 ≠ 0) :
    blend (move b 1) (partialDeriv (branch 1 H) 1) v =
      2*v 1 * blend b (quadD (branch 1 H)) v +
      (-6*v 1^2 - 2*v 2^2) * blend b (cubicD (branch 1 H)) v +
      2*v 2^2 * blend (defect b) (cubicD (branch 1 H)) v := by
  simp only [blend, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hp : 0 < scale i := Real.sqrt_pos.mpr (neg_pos.mpr (node_neg i))
  have ht : stretch (scale i) v 2 ≠ 0 := mul_ne_zero hp.ne' hv
  rw [real_tangent h.plus (even_branch 1 H) (branch_mix H) ht,
    quadD, show stretch (scale i) v 1 = v 1 from rfl,
    show stretch (scale i) v 2 = scale i * v 2 from rfl, defect]
  simp [move, factor]
  ring

theorem Joined.blend_t (h : Joined (n+3) b H) (v : V) :
    blend (move b 2) (partialDeriv (branch 1 H) 2) v =
      -2*v 2 * (blend b (quadD (branch 1 H)) v / 3 +
      2*v 1 * blend b (cubicD (branch 1 H)) v -
      blend (defect b) (normal (branch 1 H)) v) := by
  simp only [blend, div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hf : ContDiff ℝ 2 (branch 1 H) := h.plus.of_le (by norm_cast; omega)
  rw [(even_branch 1 H).normal_identity hf, quadD,
    show stretch (scale i) v 1 = v 1 from rfl,
    show stretch (scale i) v 2 = scale i * v 2 from rfl, defect]
  simp [move, factor]
  ring

theorem Joined.defect_system (h : Joined (n+3) b H) (hb : Moments m b) (hm : 1 ≤ m)
    {v : V} (hv : v 2 ≠ 0) :
    partialDeriv (errorTerm b H) 1 v =
      2*v 1 * errorTerm b (candidate H 1) v +
      (-6*v 1^2 - 2*v 2^2) * errorTerm b (candidate H 2) v -
      2*v 2^2 * blend (defect b) (cubicD (branch 1 H)) v ∧
    partialDeriv (errorTerm b H) 2 v / v 2 =
      -2 * (errorTerm b (candidate H 1) v / 3 + 2*v 1 * errorTerm b (candidate H 2) v +
        blend (defect b) (normal (branch 1 H)) v) := by
  obtain ⟨_,hx,ht⟩ := h.negative_system hb hm hv
  have hq : branch 1 (candidate H 1) = quadD (branch 1 H) := h.candidate_plus hb hm 1
  have hr : branch 1 (candidate H 2) = cubicD (branch 1 H) := h.candidate_plus hb hm 2
  rw [h.error_partial, h.error_partial, h.blend_x hv, h.blend_t, hx, ht]
  unfold errorTerm
  rw [hq, hr]
  constructor
  · ring
  · apply (div_eq_iff hv).mpr
    ring

/-- Remainder in the derivative identity for the third centered coefficient across the seam. -/
def cubicError (b : Fin N → ℝ) (H : V → ℝ) (v : V) :=
  (-1 : ℝ) * (ratioA v * blend (defect b) (cubicD (branch 1 H)) v) -
  3 * (v 1 * blend (defect b) (normal (branch 1 H)) v / radius v) -
  (1/2) * (partialDeriv (errorTerm b H) 1 v / radius v) -
  (3/2) * (v 1 * (partialDeriv (errorTerm b H) 2 v / v 2) / radius v)

theorem Joined.cubic_error (h : Joined (n+3) b H) (hb : Moments m b) (hm : 1 ≤ m)
    {v : V} (hv : v 2 ≠ 0) :
    errorTerm b (candidate H 2) v = cubicError b H v := by
  obtain ⟨hx,ht⟩ := h.defect_system hb hm hv
  rw [cubicError, hx, ht, ratioA]
  have hr := (radius_pos hv).ne'
  field_simp
  unfold radius
  ring

/-- Remainder in the derivative identity for the second centered coefficient across the seam. -/
def quadError (b : Fin N → ℝ) (H : V → ℝ) (v : V) :=
  (-3 : ℝ) * blend (defect b) (normal (branch 1 H)) v -
  (3/2) * (partialDeriv (errorTerm b H) 2 v / v 2) -
  (6*v 1) * errorTerm b (candidate H 2) v

theorem Joined.quad_error (h : Joined (n+3) b H) (hb : Moments m b) (hm : 1 ≤ m)
    {v : V} (hv : v 2 ≠ 0) :
    errorTerm b (candidate H 1) v = quadError b H v := by
  rw [quadError, (h.defect_system hb hm hv).2]
  ring

end LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial.Representation.Finite
