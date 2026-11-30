module

public import LeanSolid.Math.Calculus.Definitions

/-! # Spatial traction and force balance -/

@[expose] public section

namespace LeanSolid.ContinuumMechanics

open LeanSolid.Math

/-- Force per unit current area from Cauchy stress and a supplied spatial unit normal.
The caller supplies the unit-normal condition. -/
noncomputable def spatialTraction {n : ℕ} (σ : Tensor n) (normal : Vector n) : Vector n :=
  Matrix.mulVec σ normal

/-- Strong static force balance in the current configuration, with Cauchy stress
`σ` and body force `body` per unit current volume. -/
def IsSpatialEquilibriumOn {n : ℕ} (Ω : Set (Vector n)) (σ : Vector n → Tensor n)
    (body : Vector n → Vector n) : Prop :=
  IsTensorDivergenceBalancedOn Ω σ body

end LeanSolid.ContinuumMechanics
