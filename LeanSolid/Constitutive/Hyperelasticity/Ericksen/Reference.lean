module

public import LeanSolid.Constitutive.Hyperelasticity.Ericksen.Definitions
public import LeanSolid.Constitutive.Hyperelasticity.Ericksen.Sanity
public import LeanSolid.Constitutive.Hyperelasticity.Ericksen.Rigidity
public import LeanSolid.Constitutive.Hyperelasticity.Ericksen.Affine

/-! Universal deformations of compressible, isotropic hyperelastic bodies. -/

public section

namespace LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen

/-- Ericksen's compressible classification in the reference formulation. -/
theorem universal_iff_affine {Ω : Set V} {χ : V → V}
    (hΩ : IsBody Ω) (hχ : IsDeformationOn Ω χ) :
    IsUniversalOn Ω χ ↔ IsAffineOn Ω χ := by
  exact ⟨fun hu => hu.affine hΩ hχ, fun ha => ha.universal hΩ.1⟩

end LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen
