module

public import LeanSolid.Math.Definitions

/-! # Cartesian plane elasticity reductions -/

@[expose] public section

namespace LeanSolid.LinearElasticity

open LeanSolid.Math

/-- Effective in-plane Lamé coefficient obtained by eliminating the normal strain. -/
noncomputable def planeStressLame (lam mu : ℝ) : ℝ :=
  lam * (2 * mu) / (lam + 2 * mu)

/-- Out-of-plane normal strain for zero out-of-plane normal stress. -/
noncomputable def planeStressNormalStrain (lam mu inPlaneTrace : ℝ) : ℝ :=
  -(lam * inPlaneTrace) / (lam + 2 * mu)

/-- Enlarge the in-plane tensor in Cartesian coordinates with zero transverse shear. -/
noncomputable def planeBlock (A : Tensor 2) (normal : ℝ) : Tensor 3 :=
  Matrix.of ![![A 0 0, A 0 1, 0], ![A 1 0, A 1 1, 0], ![0, 0, normal]]

end LeanSolid.LinearElasticity
