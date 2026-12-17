module

public import LeanSolid.ContinuumMechanics.Hyperelasticity.BiotRigidity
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

/-- Normalized incremental and effective moduli for a specified positive
stretch x, with errors bounded by 1/10000 about the rational centers
a/10000 and b/10000. The final row uses the printed decimal literally. -/
def BiotTableRow (x a b : ℝ) : Prop :=
  |10000*((x^2+1/x^2)/2)-a| < 1 ∧ |10000*biotRigidity (x^2)-b| < 1

/-- Recalculation of Table I from (3.25) and (4.10), not an assumption
that the printed approximate entries are exact values. -/
theorem biot_table_one :
    BiotTableRow (2000/1000) 21250 (22750) ∧
    BiotTableRow (1500/1000) 13472 (15182) ∧
    BiotTableRow (1200/1000) 10672 (11924) ∧
    BiotTableRow (1000/1000) 10000 (10000) ∧
    BiotTableRow (900/1000) 10223 (8927) ∧
    BiotTableRow (800/1000) 11012 (7583) ∧
    BiotTableRow (700/1000) 12654 (5669) ∧
    BiotTableRow (600/1000) 15689 (2617) ∧
    BiotTableRow (543/1000) 18432 (-38) := by
  norm_num [BiotTableRow, biotRigidity, abs_lt]

end LeanSolid.ContinuumMechanics.Hyperelasticity
