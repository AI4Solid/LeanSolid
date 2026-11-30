module

public import LeanSolid.LinearElasticity.Definitions
public import LeanSolid.Constitutive.LinearElasticity.Lame
public import LeanSolid.Math.Theorems
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import LeanSolid.ContinuumMechanics.Theorems

public section

namespace LeanSolid.LinearElasticity

/-- Symmetric stress gives reciprocal normal components on two planes. -/
theorem traction_dot_comm {n : ℕ} (σ : LeanSolid.Math.Tensor n)
    (hσ : σ.transpose = σ) (a b : LeanSolid.Math.Vector n) :
    dotProduct (traction σ a) b = dotProduct (traction σ b) a := by
  unfold traction ContinuumMechanics.spatialTraction
  rw [dotProduct_comm (Matrix.mulVec σ a), dotProduct_comm (Matrix.mulVec σ b)]
  simpa only [hσ] using Matrix.dotProduct_transpose_mulVec σ b a

open LeanSolid.Math

variable {n : ℕ}

theorem strain_transpose (G : Tensor n) : (strain G).transpose = strain G :=
  symPart_transpose G

/-- Exact linear-plus-quadratic expansion about the undeformed state, stated
using the linear elasticity compatibility entry point. See
`LeanSolid.ContinuumMechanics.greenStrain_one_add` for the continuum statement. -/
theorem greenStrain_one_add (G : Tensor n) :
    greenStrain (1 + G) = strain G + (1 / 2 : ℝ) • (G.transpose * G) :=
  ContinuumMechanics.greenStrain_one_add G

end LeanSolid.LinearElasticity
