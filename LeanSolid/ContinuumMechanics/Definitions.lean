module

public import LeanSolid.Math.Calculus.Definitions
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

@[expose] public section

noncomputable section

namespace LeanSolid.ContinuumMechanics

open LeanSolid.Math

variable {n : ℕ}

/-- Placement associated with a displacement field in reference coordinates. -/
def placement (u : Vector n → Vector n) (X : Vector n) : Vector n := X + u X

/-- Cartesian deformation gradient. Row `i` is spatial and column `j` is material:
`F i j = ∂χᵢ/∂Xⱼ`. Derivative identities require differentiability of `χ`. -/
def deformationGradient (χ : Vector n → Vector n) (X : Vector n) : Tensor n :=
  Matrix.of fun i j => partialDeriv (fun Y => χ Y i) j X

/-- Signed local volume ratio of a deformation gradient represented in oriented
orthonormal reference and current bases. -/
def jacobian (F : Tensor n) : ℝ := F.det

/-- Right Cauchy–Green tensor in the reference basis. The spatial index of `F`
is contracted using the orthonormal spatial basis. -/
def rightCauchyGreen (F : Tensor n) : Tensor n := F.transpose * F

/-- Left Cauchy–Green tensor in the current spatial basis. The reference index
of `F` is contracted using the orthonormal reference basis. -/
def leftCauchyGreen (F : Tensor n) : Tensor n := F * F.transpose

/-- Canonical Green–Lagrange strain in reference coordinates, defined as one half
of the difference between the right Cauchy–Green tensor and the identity. -/
def greenStrain (F : Tensor n) : Tensor n := (1 / 2 : ℝ) • (rightCauchyGreen F - 1)

end LeanSolid.ContinuumMechanics
