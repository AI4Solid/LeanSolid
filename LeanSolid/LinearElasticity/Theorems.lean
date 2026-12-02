module

public import LeanSolid.LinearElasticity.Definitions
public import LeanSolid.Constitutive.LinearElasticity.Lame
public import LeanSolid.Math.Theorems
public import Mathlib.Analysis.Calculus.Deriv.Basic
import LeanSolid.ContinuumMechanics.Theorems

public section

namespace LeanSolid.LinearElasticity

/-- Symmetric stress gives reciprocal normal components on two planes. -/
theorem traction_dot_comm {n : ℕ} (σ : LeanSolid.Math.Tensor n)
    (hσ : σ.transpose = σ) (a b : LeanSolid.Math.Vector n) :
    dotProduct (traction σ a) b = dotProduct (traction σ b) a :=
  ContinuumMechanics.spatialTraction_dot_comm σ hσ a b

open LeanSolid.Math

variable {n : ℕ}

/-- Exact linear-plus-quadratic expansion about the undeformed state, stated
using the linear elasticity compatibility entry point. See
`LeanSolid.ContinuumMechanics.greenStrain_one_add` for the continuum statement. -/
theorem greenStrain_one_add (G : Tensor n) :
    greenStrain (1 + G) = strain G + (1 / 2 : ℝ) • (G.transpose * G) :=
  ContinuumMechanics.greenStrain_one_add G

end LeanSolid.LinearElasticity
