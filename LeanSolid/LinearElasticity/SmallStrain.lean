module

public import LeanSolid.ContinuumMechanics.Definitions
import LeanSolid.Math.Theorems

/-! # Infinitesimal strain and displacement gradients -/

@[expose] public section

namespace LeanSolid.LinearElasticity

open LeanSolid.Math

variable {n : ℕ}

/-- Infinitesimal strain, the symmetric part of the displacement gradient.
In the Cartesian small-deformation model, reference and current axes are identified
to first order. -/
noncomputable def strain {n : ℕ} (gradient : Tensor n) : Tensor n :=
  symPart gradient

/-- Displacement gradient in the fixed Cartesian basis. -/
noncomputable def displacementGradient {n : ℕ} (u : Vector n → Vector n)
    (x : Vector n) : Tensor n :=
  ContinuumMechanics.deformationGradient u x

/-- Small strain of a displacement field. -/
noncomputable def strainField {n : ℕ} (u : Vector n → Vector n) (x : Vector n) : Tensor n :=
  strain (displacementGradient u x)

theorem strainField_apply (u : Vector n → Vector n) (x : Vector n) (i j : Fin n) :
    strainField u x i j =
      (1 / 2 : ℝ) * (partialDeriv (fun y => u y i) j x +
        partialDeriv (fun y => u y j) i x) := rfl

/-- Infinitesimal strain is symmetric for any displacement gradient. -/
theorem strain_transpose (G : Tensor n) : (strain G).transpose = strain G :=
  symPart_transpose G

theorem strainField_symm (u : Vector n → Vector n) (x : Vector n) :
    (strainField u x).transpose = strainField u x :=
  strain_transpose (displacementGradient u x)

theorem strainField_of_skew_gradient (u : Vector n → Vector n) (x : Vector n)
    (h : (displacementGradient u x).transpose = -displacementGradient u x) :
    strainField u x = 0 :=
  (symPart_eq_zero_iff _).2 h

end LeanSolid.LinearElasticity
