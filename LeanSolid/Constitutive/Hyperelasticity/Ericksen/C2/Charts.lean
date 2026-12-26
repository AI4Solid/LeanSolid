module

public import LeanSolid.Constitutive.Hyperelasticity.Ericksen.C2.Admissibility

/-! # Local and global equivalence of universality and admissibility -/

@[expose] public section

noncomputable section
namespace LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen

namespace Spatial

open LeanSolid.Math LeanSolid.ContinuumMechanics
open LeanSolid.ContinuumMechanics.Hyperelasticity
open Spatial.Representation.Finite
open Spatial.Classification Spatial.Reconstruction
open scoped ContDiff Matrix.Norms.Operator Topology Matrix
open Filter

theorem universal_c2_iff_admissible_chart {U : Set V} {χ ψ : V → V}
    (hχ : IsDeformationOn U χ) (hp : IsInverseChart U χ ψ) :
    IsUniversalC2On U χ ↔ IsAdmissibleC2On (χ '' U) (spatialMetric ψ) := by
  have hc := metric_regular_flat hχ hp
  constructor
  · intro hu
    refine ⟨hc.1, hc.2, fun W hw => ?_⟩
    exact (spatial_equilibrium_iff_residual_c2 hc.1 hw).mp
      ((equilibrium_iff_c2 hχ hp hw).mp (hu _ ((reciprocal_iff 2 W).mp hw)))
  · rintro ⟨_, _, hr⟩ W hw
    have ht := (material_energy_iff_c2 W).mp hw
    exact (material_equilibrium_iff_c2 hχ hp hw).mpr
      ((spatial_equilibrium_iff_residual_c2 hc.1 ht).mpr (hr _ ht))

private theorem restrict_universal_c2 {Ω U : Set V} {χ : V → V}
    (hu : IsUniversalC2On Ω χ) (hs : U ⊆ Ω) (ho : IsOpen U) : IsUniversalC2On U χ := by
  intro W hw
  have he := hu W hw
  exact ⟨ho, fun i j => (he.2.1 i j).mono hs, fun X hx => he.2.2 X (hs hx)⟩

theorem universal_c2_of_cover {Ω : Set V} {χ : V → V} (ho : IsOpen Ω)
    (hl : ∀ X ∈ Ω, ∃ U : Set V, X ∈ U ∧ IsOpen U ∧ IsUniversalC2On U χ) :
    IsUniversalC2On Ω χ := by
  intro W hw
  refine ⟨ho, ?_, ?_⟩
  · intro i j X hx
    obtain ⟨U, hX, hU, hu⟩ := hl X hx
    exact (((hu W hw).2.1 i j).differentiableAt (hU.mem_nhds hX)).differentiableWithinAt
  · intro X hx
    obtain ⟨U, hX, _, hu⟩ := hl X hx
    exact (hu W hw).2.2 X hX

theorem universal_c2_iff_locally_admissible {Ω : Set V} {χ : V → V}
    (ho : IsOpen Ω) (hχ : IsDeformationOn Ω χ) :
    IsUniversalC2On Ω χ ↔ IsLocallyAdmissibleC2 Ω χ := by
  constructor
  · intro hu
    refine ⟨inverse_cover ho hχ, ?_⟩
    intro U hs ψ hp
    exact (universal_c2_iff_admissible_chart (restrict_deformation hχ hs) hp).mp
      (restrict_universal_c2 hu hs hp.1)
  · intro h
    apply universal_c2_of_cover ho
    intro X hx
    obtain ⟨U, hs, hX, ψ, hp⟩ := h.1 X hx
    exact ⟨U, hX, hp.1, (universal_c2_iff_admissible_chart (restrict_deformation hχ hs) hp).mpr
      (h.2 U hs ψ hp)⟩

theorem universal_c2_iff_admissible_image {Ω : Set V} {χ : V → V}
    (ho : IsOpen Ω) (hχ : IsDeformationOn Ω χ) (hi : Set.InjOn χ Ω) :
    IsUniversalC2On Ω χ ↔
      IsAdmissibleC2On (χ '' Ω) (spatialMetric (Function.invFunOn χ Ω)) := by
  exact universal_c2_iff_admissible_chart hχ (inverse_chart_of_injOn ho hχ hi)

theorem locally_admissible_c2_iff_smooth {Ω : Set V} {χ : V → V} :
    IsLocallyAdmissibleC2 Ω χ ↔ IsLocallyAdmissible Ω χ := by
  exact ⟨fun h => ⟨h.1, fun U hU ψ hp => admissible_c2_iff_smooth.mp (h.2 U hU ψ hp)⟩,
    fun h => ⟨h.1, fun U hU ψ hp => admissible_c2_iff_smooth.mpr (h.2 U hU ψ hp)⟩⟩

private theorem admissible_c2_congr {D : Set V} {c d : V → Mat} (he : Set.EqOn c d D) :
    IsAdmissibleC2On D c → IsAdmissibleC2On D d := by
  rw [admissible_c2_iff_equilibrium, admissible_c2_iff_equilibrium]
  rintro ⟨hc, hf, hb⟩
  refine ⟨⟨hc.1, fun x hx => he hx ▸ hc.2.1 x hx, ?_⟩, ?_, ?_⟩
  · intro i j
    exact (hc.2.2 i j).congr fun x hx => congrArg (fun A : Mat => A i j) (he hx).symm
  · intro x hx i j k m
    have hnear : c =ᶠ[𝓝 x] d := eventually_of_mem (hc.1.mem_nhds hx) he
    exact (curvature_congr hnear i j k m).symm.trans (hf x hx i j k m)
  · intro W hw
    exact equilibrium_congr (fun x hx => congrArg (paperStress W) (he hx)) (hb W hw)

theorem universal_c2_iff_admissible_reconstruction
    {D Ω : Set V} {c : V → Mat} {χ ψ : V → V}
    (hr : IsReconstructionOn D c Ω χ ψ) :
    IsUniversalC2On Ω χ ↔ IsAdmissibleC2On D c := by
  obtain ⟨_, hχ, hp, rfl, he⟩ := hr
  exact (universal_c2_iff_admissible_chart hχ hp).trans
    ⟨admissible_c2_congr he, admissible_c2_congr he.symm⟩

end Spatial

open Spatial Spatial.Representation.Finite in
theorem universal_c2_iff_smooth {Ω : Set V} {χ : V → V}
    (ho : IsOpen Ω) (hχ : IsDeformationOn Ω χ) :
    IsUniversalC2On Ω χ ↔ IsUniversalOn Ω χ := by
  constructor
  · intro hu W hw
    exact hu W (material_finite hw 2)
  · intro hu
    apply universal_c2_of_cover ho
    intro X hx
    obtain ⟨U, hs, hX, ψ, hp⟩ := inverse_cover ho hχ X hx
    have hl := restrict_deformation hχ hs
    have ha := (universal_iff_admissible_chart hl hp).mp (restrict_universal hu hs hp.1)
    exact ⟨U, hX, hp.1, (universal_c2_iff_admissible_chart hl hp).mpr
      (Classification.admissible_c2_iff_smooth.mpr ha)⟩

end LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen
