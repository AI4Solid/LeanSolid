module

public import LeanSolid.ContinuumMechanics.Hyperelasticity.BiotCritical
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace LeanSolid.ContinuumMechanics.Hyperelasticity
open LeanSolid.Math

/-- The membrane factor in (4.8) expressed in the positive decay ratio k.
The removable singularity of Biot's quotient at k=1 has been filled in. -/
def biotPhi (k : ℝ) : ℝ := (k^3+k^2+3*k-1) / ((k+1)*(1+k^2))

/-- Plane strain effective normal surface modulus divided by the natural
shear modulus, at positive decay ratio k equal to stretch squared. -/
def biotRigidity (k : ℝ) : ℝ := (k^3+k^2+3*k-1) / (2*k*(k+1))

theorem biot_phi_original {k : ℝ} (hk : 0 < k) (hn : k ≠ 1) :
    let z := biotZeta (k^2)
    biotPhi k = (k*(1+z)^2-1)/z := by
  have hz : biotZeta (k^2) ≠ 0 := by
    unfold biotZeta
    apply div_ne_zero _ (by positivity)
    have h := mul_ne_zero (sub_ne_zero.mpr hn) (show k+1 ≠ 0 by positivity)
    intro e
    apply h
    linarith
  dsimp only
  rw [eq_div_iff hz]
  unfold biotPhi biotZeta
  field_simp
  ring

theorem biot_phi_natural : biotPhi 1 = 1 ∧ ContinuousAt biotPhi 1 := by
  refine ⟨by norm_num [biotPhi], ?_⟩
  unfold biotPhi
  fun_prop (disch := norm_num)

theorem biot_effective_modulus {k : ℝ} (hk : 0 < k) :
    biotRigidity k = (k + 1/k)/2 * biotPhi k := by
  unfold biotRigidity biotPhi
  field_simp
  ring

theorem biot_membrane_effect {k : ℝ} (hk : 0 < k) :
    biotRigidity k - (k + 1/k)/2 = (k-1)/(k*(k+1)) ∧
      (k + 1/k)/2 - 1 = (k-1)^2/(2*k) := by
  unfold biotRigidity
  constructor <;> field_simp <;> ring

theorem biot_rigidity_strictMono : StrictMonoOn biotRigidity (Set.Ioi 0) := by
  intro x hx y hy h
  change 0 < x at hx
  change 0 < y at hy
  have hp : 0 < (y-x)*((x*y-1)^2 + x^2*y + x*y^2 + x+y) := by
    have : 0 < y-x := sub_pos.mpr h
    positivity
  unfold biotRigidity
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith

/-- The loss of surface stiffness and the incremental instability have
exactly the same onset, including exclusion of the spurious root k=1. -/
theorem biot_rigidity_zero {k : ℝ} (hk : 0 < k) :
    biotRigidity k = 0 ↔ biotCubic (biotZeta (k^2)) = 0 := by
  rw [biot_cubic_ratio (by positivity)]
  have he : (k^2)^3+5*(k^2)^2+11*k^2-1 =
      (k^3+k^2+3*k-1)*(k^3-k^2+3*k+1) := by ring
  have hp : 0 < k^3-k^2+3*k+1 := by
    nlinarith [mul_nonneg hk.le (sq_nonneg (k-1))]
  unfold biotRigidity
  rw [he, mul_eq_zero, div_eq_zero_iff]
  simp [hp.ne', hk.ne', (show k+1 ≠ 0 by positivity)]

end LeanSolid.ContinuumMechanics.Hyperelasticity
