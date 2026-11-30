module

public import LeanSolid.LinearElasticity.Plane.Definitions
public import LeanSolid.Constitutive.LinearElasticity.Lame.Definitions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-! # Plane stress and plane strain for the isotropic Lamé law -/

public section

namespace LeanSolid.LinearElasticity

open LeanSolid.Math

theorem trace_planeBlock (A : Tensor 2) (s : ℝ) : (planeBlock A s).trace = A.trace + s := by
  simp [planeBlock, Matrix.trace, Fin.sum_univ_succ, add_assoc]

/-- The complete three-dimensional stress under the plane-strain ansatz. -/
theorem stress_planeStrain (lam mu : ℝ) (A : Tensor 2) :
    stress lam mu (planeBlock A 0) = planeBlock (stress lam mu A) (lam * A.trace) := by
  ext i j
  rw [show (stress lam mu (planeBlock A 0)) i j =
      ((lam * (planeBlock A 0).trace) • (1 : Tensor 3) +
        (2 * mu) • planeBlock A 0) i j by rfl, trace_planeBlock]
  fin_cases i <;> fin_cases j <;> norm_num [planeBlock, stress, Matrix.one_apply, smul_eq_mul]

/-- Plane stress derived from the three-dimensional law by imposing zero normal stress. -/
theorem stress_planeStress (lam mu : ℝ) (A : Tensor 2) (h : lam + 2 * mu ≠ 0) :
    stress lam mu (planeBlock A (planeStressNormalStrain lam mu A.trace)) =
      planeBlock (stress (planeStressLame lam mu) mu A) 0 := by
  ext i j
  rw [show (stress lam mu (planeBlock A (planeStressNormalStrain lam mu A.trace))) i j =
      ((lam * (planeBlock A (planeStressNormalStrain lam mu A.trace)).trace) •
        (1 : Tensor 3) + (2 * mu) • planeBlock A (planeStressNormalStrain lam mu A.trace))
        i j by rfl, trace_planeBlock]
  fin_cases i <;> fin_cases j <;>
    norm_num [planeBlock, stress, planeStressNormalStrain, planeStressLame,
      Matrix.one_apply, smul_eq_mul] <;> field_simp [h] <;> ring

end LeanSolid.LinearElasticity
