module

public import LeanSolid.Constitutive.Hyperelasticity.Applications
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

@[expose] public section

namespace LeanSolid.ContinuumMechanics.Hyperelasticity

open LeanSolid.Math

noncomputable section

/-- The algebraic Biot condition factors into the coincident-root case and
the cubic governing the strictly compressed branch. -/
theorem biot_compressed_polynomial (stretch : ℝ) (h : stretch < 1) :
    stretch ^ 4 - 2 * stretch + 1 = 0 ↔
      stretch ^ 3 + stretch ^ 2 + stretch - 1 = 0 := by
  rw [show stretch ^ 4 - 2 * stretch + 1 =
    (stretch - 1) * (stretch ^ 3 + stretch ^ 2 + stretch - 1) by ring]
  simp only [mul_eq_zero, sub_eq_zero, h.ne, false_or]

/-- The compressed positive branch of the lecture's polynomial lies in (0.54, 0.55). -/
theorem biot_compressed_root_bounds (stretch : ℝ) (hs : 0 < stretch) (h : stretch < 1)
    (hr : stretch ^ 4 - 2 * stretch + 1 = 0) :
    (54 / 100 : ℝ) < stretch ∧ stretch < (55 / 100 : ℝ) := by
  have hc := (biot_compressed_polynomial stretch h).mp hr
  have hmono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
      x ^ 3 + x ^ 2 + x - 1 ≤ y ^ 3 + y ^ 2 + y - 1 := by
    gcongr
  constructor
  · by_contra! hn
    have he := hmono hs.le hn
    rw [hc] at he
    norm_num at he
  · by_contra! hn
    have he := hmono (by norm_num : (0 : ℝ) ≤ 55 / 100) hn
    rw [hc] at he
    norm_num at he

/-- The displayed polynomial has exactly one root in the strictly compressed
positive interval. This result concerns the polynomial itself. -/
theorem biot_existsUnique_compressed_root :
    ∃! x : ℝ, (0 < x ∧ x < 1) ∧ x ^ 4 - 2 * x + 1 = 0 := by
  let f (x : ℝ) := x ^ 3 + x ^ 2 + x - 1
  have hc : Continuous f := by dsimp [f]; fun_prop
  have hzero : (0 : ℝ) ∈ Set.Icc (f (54 / 100)) (f (55 / 100)) := by
    norm_num [f]
  obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc
    (by norm_num : (54 / 100 : ℝ) ≤ 55 / 100) hc.continuousOn hzero
  have hx₀ : 0 < x := lt_of_lt_of_le (by norm_num) hx.1
  have hx₁ : x < 1 := lt_of_le_of_lt hx.2 (by norm_num)
  refine ⟨x, ⟨⟨hx₀, hx₁⟩, (biot_compressed_polynomial x hx₁).mpr hfx⟩, ?_⟩
  have hMono : StrictMonoOn f (Set.Ici 0) := by
    intro a ha b _ hab
    have ha' : 0 ≤ a := ha
    have h₂ : a ^ 2 ≤ b ^ 2 := by gcongr
    have h₃ : a ^ 3 ≤ b ^ 3 := by gcongr
    dsimp [f]
    linarith
  intro y hy
  exact hMono.injOn hy.1.1.le hx₀.le
    (((biot_compressed_polynomial y hy.1.2).mp hy.2 : f y = 0).trans hfx.symm)

theorem biot_reported_value_not_root :
    (57 / 100 : ℝ) ^ 4 - 2 * (57 / 100) + 1 ≠ 0 := by
  norm_num

/-- A rational enclosure of width 10⁻⁵ for the strict-compression root. -/
theorem biot_compressed_root_decimal_bounds (stretch : ℝ) (hs : 0 < stretch)
    (hc : stretch < 1) (h : stretch ^ 4 - 2 * stretch + 1 = 0) :
    (54368 / 100000 : ℝ) < stretch ∧ stretch < (54369 / 100000 : ℝ) := by
  have hr := (biot_compressed_polynomial stretch hc).mp h
  have hmono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
      x ^ 3 + x ^ 2 + x - 1 ≤ y ^ 3 + y ^ 2 + y - 1 := by gcongr
  constructor
  · by_contra! hh
    have he := hmono hs.le hh
    rw [hr] at he
    norm_num at he
  · by_contra! hh
    have he := hmono (by norm_num : (0 : ℝ) ≤ 54369 / 100000) hh
    rw [hr] at he
    norm_num at he

end

end LeanSolid.ContinuumMechanics.Hyperelasticity
