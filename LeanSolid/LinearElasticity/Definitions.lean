module

public import LeanSolid.ContinuumMechanics.Definitions
public import LeanSolid.ContinuumMechanics.SpatialStatics
public import LeanSolid.Constitutive.LinearElasticity.Lame.Definitions
public import LeanSolid.LinearElasticity.Plane.Definitions

@[expose] public section

namespace LeanSolid.LinearElasticity

open LeanSolid.Math

/-- Infinitesimal strain, the symmetric part of the displacement gradient.
In the Cartesian small-deformation model, reference and current axes are identified
to first order. -/
noncomputable def strain {n : ℕ} (gradient : Tensor n) : Tensor n :=
  symPart gradient

/-- Compatibility entry point for `LeanSolid.ContinuumMechanics.greenStrain`.
Use the continuum definition for finite strain and `strain` for the
infinitesimal strain of a displacement gradient. -/
noncomputable def greenStrain {n : ℕ} (F : Tensor n) : Tensor n :=
  ContinuumMechanics.greenStrain F

/-- Displacement gradient in the fixed Cartesian basis. -/
noncomputable def displacementGradient {n : ℕ} (u : Vector n → Vector n)
    (x : Vector n) : Tensor n :=
  ContinuumMechanics.deformationGradient u x

/-- Small strain of a displacement field. -/
noncomputable def strainField {n : ℕ} (u : Vector n → Vector n) (x : Vector n) : Tensor n :=
  strain (displacementGradient u x)

/-- Force per unit current area from Cauchy stress and a supplied spatial unit normal.
The caller supplies the unit-normal condition. -/
noncomputable def traction {n : ℕ} (σ : Tensor n) (normal : Vector n) : Vector n :=
  ContinuumMechanics.spatialTraction σ normal

/-- Strong force balance in spatial coordinates, with Cauchy stress `σ`
and body force per unit current volume. -/
def IsEquilibriumOn {n : ℕ} (Ω : Set (Vector n)) (σ : Vector n → Tensor n)
    (body : Vector n → Vector n) : Prop :=
  ContinuumMechanics.IsSpatialEquilibriumOn Ω σ body

end LeanSolid.LinearElasticity
