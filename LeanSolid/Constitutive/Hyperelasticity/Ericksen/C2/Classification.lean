module

public import LeanSolid.Constitutive.Hyperelasticity.Ericksen.C2.Charts
public import LeanSolid.Constitutive.Hyperelasticity.Ericksen.Spatial.Homogeneity

/-! # Universal C2 deformations and their spatial realizations -/

@[expose] public section

noncomputable section
namespace LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen

open LeanSolid.Math LeanSolid.ContinuumMechanics
open LeanSolid.ContinuumMechanics.Hyperelasticity
open Spatial.Representation.Finite
open Spatial Spatial.Classification Spatial.Reconstruction
open scoped ContDiff Matrix.Norms.Operator Topology Matrix
open Filter

theorem IsAffineOn.universal_c2 {Ω : Set V} {χ : V → V}
    (ha : IsAffineOn Ω χ) (ho : IsOpen Ω) :
    IsUniversalC2On Ω χ := by
  obtain ⟨A, b, _, he⟩ := ha
  intro W _
  apply equilibrium_of_constant_on ho (S := firstPiolaStress (storedEnergy W) A)
  intro X hx
  rw [piolaField, gradient_of_affine_on ho he hx]

theorem universal_c2_iff_affine {Ω : Set V} {χ : V → V}
    (hΩ : IsBody Ω) (hχ : IsDeformationOn Ω χ) :
    IsUniversalC2On Ω χ ↔ IsAffineOn Ω χ := by
  constructor
  · intro hu
    exact FiniteTests.affine_of_two_tests hΩ hχ
      (hu _ (material_finite FiniteTests.material_tests_smooth.1 2))
      (hu _ (material_finite FiniteTests.material_tests_smooth.2 2))
  · exact fun ha => ha.universal_c2 hΩ.1

namespace FiniteTests

theorem universal_c2_iff_two_tests {Ω : Set V} {χ : V → V}
    (hΩ : IsBody Ω) (hχ : IsDeformationOn Ω χ) :
    IsUniversalC2On Ω χ ↔
      IsReferenceEquilibriumOn Ω (piolaField (fun q => q 0) χ) 0 ∧
      IsReferenceEquilibriumOn Ω (piolaField (fun q => (q 0)^2 / 2) χ) 0 := by
  constructor
  · intro hu
    exact ⟨hu _ (material_finite FiniteTests.material_tests_smooth.1 2),
      hu _ (material_finite FiniteTests.material_tests_smooth.2 2)⟩
  · rintro ⟨h₁, h₂⟩
    exact (FiniteTests.affine_of_two_tests hΩ hχ h₁ h₂).universal_c2 hΩ.1

end FiniteTests

namespace Spatial.Homogeneity

theorem affine_of_universal_c2_via_spatial {Ω : Set V} {χ : V → V}
    (hΩ : IsBody Ω) (hχ : IsDeformationOn Ω χ) (hu : IsUniversalC2On Ω χ) :
    IsAffineOn Ω χ := by
  have ha := (universal_c2_iff_locally_admissible hΩ.1 hχ).mp hu
  apply (locally_constant_metric_iff_affine hΩ hχ).mp
  intro X hx
  obtain ⟨U, ψ, hs, hU, hd, hi⟩ := connected_inverse_neighborhood hΩ.1 hχ hx
  have hD := hd.image χ (restrict_deformation hχ hs).1.continuousOn
  obtain ⟨a, hp, he⟩ := (admissible_c2_iff_constant hi.2.1 hD).mp (ha.2 U hs ψ hi)
  exact ⟨U, ψ, a, hs, hU, hd, hi, hp, he⟩

end Spatial.Homogeneity

namespace Spatial.Homogeneity

theorem admissible_c2_iff_exists_universal_reconstruction
    {D : Set V} {c : V → Mat} (ho : IsOpen D) (hd : IsConnected D) :
    IsAdmissibleC2On D c ↔ ∃ (Ω : Set V) (χ ψ : V → V),
      IsReconstructionOn D c Ω χ ψ ∧ IsUniversalC2On Ω χ := by
  constructor
  · intro ha
    obtain ⟨Ω, χ, ψ, hr, hχ⟩ := (constant_iff_affine_reconstruction ho hd).mp
      ((admissible_c2_iff_constant ho hd).mp ha)
    exact ⟨Ω, χ, ψ, hr, hχ.universal_c2 hr.1.1⟩
  · rintro ⟨Ω, χ, ψ, hr, hu⟩
    exact (universal_c2_iff_admissible_reconstruction hr).mp hu

end Spatial.Homogeneity

namespace Spatial

theorem universal_c2_iff_exists_admissible_inverse {Ω : Set V} {χ : V → V}
    (hΩ : IsBody Ω) (hχ : IsDeformationOn Ω χ) :
    IsUniversalC2On Ω χ ↔
      ∃ ψ, IsInverseChart Ω χ ψ ∧ IsAdmissibleC2On (χ '' Ω) (spatialMetric ψ) := by
  constructor
  · intro hu
    have hi := affine_injOn ((universal_c2_iff_affine hΩ hχ).mp hu)
    exact ⟨Function.invFunOn χ Ω, inverse_chart_of_injOn hΩ.1 hχ hi,
      (universal_c2_iff_admissible_image hΩ.1 hχ hi).mp hu⟩
  · rintro ⟨ψ, hp, h⟩
    exact (universal_c2_iff_admissible_chart hχ hp).mpr h

end Spatial

end LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen
