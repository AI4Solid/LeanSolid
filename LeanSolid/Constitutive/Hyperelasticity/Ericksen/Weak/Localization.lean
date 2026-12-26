module

public import LeanSolid.Constitutive.Hyperelasticity.Ericksen.Weak.Charts

/-! Weak balance on all local inverse charts and on the entire injective image. -/

@[expose] public section

noncomputable section
namespace LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial

open Spatial.Representation.Finite
open scoped ContDiff

/-- Weak reference universality is equivalent to weak spatial universality on every local chart. -/
theorem weak_universal_c2_iff_locally_spatial {Ω : Set V} {χ : V → V}
    (ho : IsOpen Ω) (hχ : IsDeformationC1On Ω χ) :
    IsWeakUniversalC2On Ω χ ↔
      (∀ X ∈ Ω, ∃ (U : Set V) (ψ : V → V), U ⊆ Ω ∧ X ∈ U ∧ IsInverseChartC1 U χ ψ) ∧
      ∀ (U : Set V) (ψ : V → V), U ⊆ Ω → IsInverseChartC1 U χ ψ →
        IsWeakSpatialUniversalC2On (χ '' U) (spatialMetric ψ) := by
  have restrict {U : Set V} (hs : U ⊆ Ω) : IsDeformationC1On U χ :=
    ⟨hχ.1.mono hs, fun X hx => hχ.2 X (hs hx)⟩
  constructor
  · intro hu
    refine ⟨inverse_cover_c1 ho hχ, fun U ψ hs hp => ?_⟩
    exact (weak_universal_c2_iff_spatial_of_chart_c1 (restrict hs) hp).mp
      (fun W hw => weak_balance_mono (hu W hw) hp.1 hs)
  · rintro ⟨hcover, hl⟩ W hw
    apply weak_balance_of_open_cover ho
      (weak_stress_locallyIntegrable ho (piola_continuous_of_materialLaw_one ho hχ
        (hw.lower (by decide : 1 ≤ 2))))
    intro X hx
    obtain ⟨U, ψ, hs, hX, hp⟩ := hcover X hx
    refine ⟨U, hs, hX, ?_⟩
    exact ((weak_universal_c2_iff_spatial_of_chart_c1 (restrict hs) hp).mpr (hl U ψ hs hp)) W hw

/-- On an injective placement the weak spatial condition can be stated on the entire image. -/
theorem weak_universal_c2_iff_spatial_image {Ω : Set V} {χ : V → V}
    (ho : IsOpen Ω) (hχ : IsDeformationC1On Ω χ) (hi : Set.InjOn χ Ω) :
    IsWeakUniversalC2On Ω χ ↔
      IsWeakSpatialUniversalC2On (χ '' Ω) (spatialMetric (Function.invFunOn χ Ω)) :=
  weak_universal_c2_iff_spatial_of_chart_c1 hχ (inverse_chart_c1_of_injOn ho hχ hi)

end LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial
end
