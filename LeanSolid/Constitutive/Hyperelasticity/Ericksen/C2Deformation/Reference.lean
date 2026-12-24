module

public import LeanSolid.Constitutive.Hyperelasticity.Ericksen.C2Deformation.HarmonicStretch
import LeanSolid.ContinuumMechanics.Theorems
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Tactic.NormNum

/-! # Rigidity in the reference configuration at second order -/

@[expose] public section

noncomputable section
namespace LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen

open LeanSolid.Math LeanSolid.ContinuumMechanics
open LeanSolid.ContinuumMechanics.Hyperelasticity
open Spatial.Representation.Finite
open scoped ContDiff Matrix.Norms.Operator Topology Matrix
open Filter

theorem div_scaled_gradient_c2 {Ω : Set V} {χ : V → V} {X : V} {q : V → ℝ}
    (ho : IsOpen Ω) (hχ : ContDiffOn ℝ 2 χ Ω)
    (hx : X ∈ Ω) (hq : DifferentiableAt ℝ q X) :
    tensorDivergence (fun Y => q Y • deformationGradient χ Y) X =
      q X • tensorDivergence (deformationGradient χ) X +
        (deformationGradient χ X).mulVec (coordinateGradient q X) := by
  funext i
  change (∑ j, partialDeriv (fun Y => q Y * entry χ (i, j) Y) j X) =
    q X * (∑ j, partialDeriv (entry χ (i, j)) j X) +
      ∑ j, entry χ (i, j) X * partialDeriv q j X
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  exact partial_mul_at hq
    ((entry_c1_of_contDiffAt (hχ.contDiffAt (ho.mem_nhds hx)) (i,j)).differentiableAt one_ne_zero) j

namespace FiniteTests

theorem stretch_constant_of_divergences_c2
    {Ω : Set V} {χ : V → V} (hΩ : IsBody Ω) (hχ : IsDeformationC2On Ω χ)
    (hF : ∀ X ∈ Ω, tensorDivergence (deformationGradient χ) X = 0)
    (hQ : ∀ X ∈ Ω, tensorDivergence (fun Y => stretchSq χ Y • deformationGradient χ Y) X = 0) :
    ∃ a : ℝ, ∀ X ∈ Ω, stretchSq χ X = a := by
  have hq (X : V) (hx : X ∈ Ω) : DifferentiableAt ℝ (stretchSq χ) X := by
    rw [show stretchSq χ = _ from funext (stretchSq_eq_sum χ)]
    exact (ContDiffAt.sum (f := fun p Y => (entry χ p Y)^2)
      (fun p _ => (entry_c1_of_contDiffAt (hχ.1.contDiffAt (hΩ.1.mem_nhds hx)) p).pow 2)
      ).differentiableAt one_ne_zero
  apply constant_of_partials hΩ hq
  intro X hx k
  have hz := hQ X hx
  rw [div_scaled_gradient_c2 hΩ.1 hχ.1 hx (hq X hx), hF X hx, smul_zero, zero_add] at hz
  have hi := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (hχ.2 X hx).ne')
  have hg : coordinateGradient (stretchSq χ) X = 0 :=
    Matrix.mulVec_injective_of_isUnit hi (hz.trans (Matrix.mulVec_zero _).symm)
  exact congrFun hg k

end FiniteTests

theorem affine_of_constant_gradient {Ω : Set V} {χ : V → V}
    (hΩ : IsBody Ω) (hχ : IsDeformationC2On Ω χ) {X : V} (hx : X ∈ Ω)
    (hF : ∀ Y ∈ Ω, deformationGradient χ Y = deformationGradient χ X) :
    IsAffineOn Ω χ := by
  let L := fderiv ℝ χ X
  have hd : DifferentiableOn ℝ χ Ω := hχ.1.differentiableOn (by norm_num)
  have he : Ω.EqOn (fderiv ℝ χ) (fderiv ℝ L) := by
    intro Y hy
    rw [L.hasFDerivAt.fderiv]
    apply ContinuousLinearMap.coe_injective
    apply LinearMap.toMatrix'.injective
    have hg := hF Y hy
    rw [deformationGradient_eq_toMatrix (hd.differentiableAt (hΩ.1.mem_nhds hy)),
      deformationGradient_eq_toMatrix (hd.differentiableAt (hΩ.1.mem_nhds hx))] at hg
    exact hg
  obtain ⟨b, hb⟩ := hΩ.1.exists_eq_add_of_fderiv_eq hΩ.2.isPreconnected hd
    L.differentiable.differentiableOn he
  refine ⟨deformationGradient χ X, b, hχ.2 X hx, ?_⟩
  intro Y hy
  rw [deformationGradient_eq_toMatrix (hd.differentiableAt (hΩ.1.mem_nhds hx)),
    LinearMap.toMatrix'_mulVec]
  exact hb hy

namespace FiniteTests

theorem affine_of_two_tests_c2 {Ω : Set V} {χ : V → V}
    (hΩ : IsBody Ω) (hχ : IsDeformationC2On Ω χ)
    (h₁ : IsReferenceEquilibriumOn Ω (piolaField (fun q => q 0) χ) 0)
    (h₂ : IsReferenceEquilibriumOn Ω (piolaField (fun q => (q 0)^2 / 2) χ) 0) :
    IsAffineOn Ω χ := by
  obtain ⟨hF, hQ⟩ := div_of_two_tests h₁ h₂
  obtain ⟨a, ha⟩ := stretch_constant_of_divergences_c2 hΩ hχ hF hQ
  have hz := gradient_partials_zero_of_harmonic_stretch hΩ.1 hχ.1 hF ha
  obtain ⟨X, hx⟩ := hΩ.2.nonempty
  apply affine_of_constant_gradient hΩ hχ hx
  intro Y hy
  ext i j
  obtain ⟨b, hb⟩ := constant_of_partials (f := entry χ (i,j)) hΩ
    (fun Z hZ => (entry_c1_of_contDiffAt (hχ.1.contDiffAt (hΩ.1.mem_nhds hZ)) (i,j)
      ).differentiableAt one_ne_zero) (fun Z hZ => hz Z hZ (i,j))
  exact (hb Y hy).trans (hb X hx).symm

end FiniteTests

namespace FiniteTests

theorem universal_c2_iff_two_tests_of_contDiff2 {Ω : Set V} {χ : V → V}
    (hΩ : IsBody Ω) (hχ : IsDeformationC2On Ω χ) :
    IsUniversalC2On Ω χ ↔
      IsReferenceEquilibriumOn Ω (piolaField (fun q => q 0) χ) 0 ∧
      IsReferenceEquilibriumOn Ω (piolaField (fun q => (q 0)^2 / 2) χ) 0 := by
  constructor
  · intro hu
    exact ⟨hu _ (material_finite material_tests_smooth.1 2),
      hu _ (material_finite material_tests_smooth.2 2)⟩
  · rintro ⟨h₁, h₂⟩
    exact (affine_of_two_tests_c2 hΩ hχ h₁ h₂).universal_c2 hΩ.1

end FiniteTests

theorem universal_c2_iff_affine_of_contDiff2 {Ω : Set V} {χ : V → V}
    (hΩ : IsBody Ω) (hχ : IsDeformationC2On Ω χ) :
    IsUniversalC2On Ω χ ↔ IsAffineOn Ω χ := by
  constructor
  · intro hu
    obtain ⟨h₁, h₂⟩ := (FiniteTests.universal_c2_iff_two_tests_of_contDiff2 hΩ hχ).mp hu
    exact FiniteTests.affine_of_two_tests_c2 hΩ hχ h₁ h₂
  · exact fun ha => ha.universal_c2 hΩ.1

theorem contDiffOn_infty_of_universal_c2 {Ω : Set V} {χ : V → V}
    (ho : IsOpen Ω) (hχ : IsDeformationC2On Ω χ) (hu : IsUniversalC2On Ω χ) :
    ContDiffOn ℝ ∞ χ Ω := by
  intro X hx
  obtain ⟨r, hr, hs⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hx)
  have hB : IsBody (Metric.ball X r) := ⟨Metric.isOpen_ball, Metric.isConnected_ball hr⟩
  have hl : IsDeformationC2On (Metric.ball X r) χ := ⟨hχ.1.mono hs, fun Y hy => hχ.2 Y (hs hy)⟩
  have hU : IsUniversalC2On (Metric.ball X r) χ := by
    intro W hw
    have h := hu W hw
    exact ⟨hB.1, fun i j => (h.2.1 i j).mono hs, fun Y hy => h.2.2 Y (hs hy)⟩
  obtain ⟨A, b, _, hAffine⟩ := (universal_c2_iff_affine_of_contDiff2 hB hl).mp hU
  let L : V →L[ℝ] V := A.toLin'.toContinuousLinearMap
  have hd : ContDiffAt ℝ ∞ (fun Y => L Y + b) X := L.contDiff.contDiffAt.add contDiffAt_const
  exact (hd.congr_of_eventuallyEq
    (eventually_of_mem (Metric.ball_mem_nhds X hr) (fun Y hY => hAffine Y hY))).contDiffWithinAt

end LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen
