module

public import LeanSolid.Constitutive.Hyperelasticity.Ericksen.C2Deformation.Reference
import LeanSolid.ContinuumMechanics.Theorems
import LeanSolid.Constitutive.Hyperelasticity.RivlinInverseStrain
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Tactic.NormNum

/-! # C2 inverse charts and the regularity of their spatial metrics -/

@[expose] public section

noncomputable section
namespace LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial

open LeanSolid.Math LeanSolid.ContinuumMechanics
open LeanSolid.ContinuumMechanics.Hyperelasticity
open Spatial.Representation.Finite
open scoped ContDiff Matrix.Norms.Operator Topology Matrix
open Filter

variable {Ω U : Set V} {χ ψ : V → V} {X : V}

private theorem derivative_equiv_c2 (ho : IsOpen Ω) (hχ : IsDeformationC2On Ω χ) (hx : X ∈ Ω) :
    ∃ L : V ≃L[ℝ] V, HasFDerivAt χ (L : V →L[ℝ] V) X := by
  have hd := (hχ.1.contDiffAt (ho.mem_nhds hx)).differentiableAt (by norm_num)
  let A := (fderiv ℝ χ X).toLinearMap
  have hF : IsUnit (deformationGradient χ X) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (hχ.2 X hx).ne')
  rw [deformationGradient_eq_toMatrix hd] at hF
  have hi : Function.Injective A := by
    intro u v he
    apply Matrix.mulVec_injective_of_isUnit hF
    simpa only [LinearMap.toMatrix'_mulVec] using he
  let L := LinearEquiv.ofBijective A ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩
  exact ⟨L.toContinuousLinearEquiv, hd.hasFDerivAt⟩

private theorem image_nhds_c2 (ho : IsOpen Ω) (hχ : IsDeformationC2On Ω χ) (hx : X ∈ Ω) :
    map χ (𝓝 X) = 𝓝 (χ X) := by
  obtain ⟨L, hL⟩ := derivative_equiv_c2 ho hχ hx
  have hd := hχ.1.contDiffAt (ho.mem_nhds hx)
  exact (hd.toOpenPartialHomeomorph χ hL (by norm_num)).map_nhds_eq
    (hd.mem_toOpenPartialHomeomorph_source hL (by norm_num))

theorem inverse_chart_c2_of_injOn {Ω : Set V} {χ : V → V}
    (ho : IsOpen Ω) (hχ : IsDeformationC2On Ω χ) (hi : Set.InjOn χ Ω) :
    IsInverseChartC2 Ω χ (Function.invFunOn χ Ω) := by
  have hi' := hi.leftInvOn_invFunOn
  refine ⟨ho, ?_, ⟨hi', ?_⟩, ?_⟩
  · apply isOpen_iff_mem_nhds.mpr
    rintro _ ⟨Y, hy, rfl⟩
    rw [← image_nhds_c2 ho hχ hy]
    exact image_mem_map (ho.mem_nhds hy)
  · rintro _ ⟨Y, hy, rfl⟩
    rw [hi' hy]
  · rintro _ ⟨Y, hy, rfl⟩
    obtain ⟨L, hL⟩ := derivative_equiv_c2 ho hχ hy
    have hd := hχ.1.contDiffAt (ho.mem_nhds hy)
    let e := hd.toOpenPartialHomeomorph χ hL (by norm_num)
    apply ContDiffAt.contDiffWithinAt
    apply (hd.to_localInverse hL (by norm_num)).congr_of_eventuallyEq
    rw [Filter.EventuallyEq, ← image_nhds_c2 ho hχ hy, eventually_map]
    have he : Y ∈ e.source := hd.mem_toOpenPartialHomeomorph_source hL (by norm_num)
    filter_upwards [ho.mem_nhds hy, e.open_source.mem_nhds he] with Z hz hez
    exact (hi' hz).trans (e.left_inv hez).symm

theorem inverse_cover_c2 {Ω : Set V} {χ : V → V}
    (ho : IsOpen Ω) (hχ : IsDeformationC2On Ω χ) :
    ∀ X ∈ Ω, ∃ (U : Set V) (ψ : V → V), U ⊆ Ω ∧ X ∈ U ∧ IsInverseChartC2 U χ ψ := by
  intro Y hy
  obtain ⟨L, hL⟩ := derivative_equiv_c2 ho hχ hy
  have hd := hχ.1.contDiffAt (ho.mem_nhds hy)
  let e := hd.toOpenPartialHomeomorph χ hL (by norm_num)
  let S := Ω ∩ e.source
  have hs : S ⊆ Ω := Set.inter_subset_left
  have hi : Set.InjOn χ S := e.injOn.mono Set.inter_subset_right
  refine ⟨S, Function.invFunOn χ S, hs, ⟨hy, hd.mem_toOpenPartialHomeomorph_source hL (by norm_num)⟩, ?_⟩
  exact inverse_chart_c2_of_injOn (ho.inter e.open_source)
    ⟨hχ.1.mono hs, fun Z hz => hχ.2 Z (hs hz)⟩ hi

theorem inverse_gradient_c2 {U : Set V} {χ ψ : V → V} {X : V}
    (hχ : IsDeformationC2On U χ) (hp : IsInverseChartC2 U χ ψ) (hx : X ∈ U) :
    deformationGradient ψ (χ X) = (deformationGradient χ X)⁻¹ := by
  have hd := (hχ.1.contDiffAt (hp.1.mem_nhds hx)).differentiableAt (by norm_num)
  have he := (hp.2.2.2.contDiffAt (hp.2.1.mem_nhds
    (Set.mem_image_of_mem χ hx))).differentiableAt (by norm_num)
  symm
  apply Matrix.inv_eq_left_inv
  rw [← deformationGradient_comp hd he, ← deformationGradient_id X]
  have heq : ψ ∘ χ =ᶠ[𝓝 X] id :=
    Filter.eventually_of_mem (hp.1.mem_nhds hx) (fun _ hy => hp.2.2.1.1 hy)
  rw [deformationGradient_eq_toMatrix (he.comp X hd),
    deformationGradient_eq_toMatrix differentiableAt_id, heq.fderiv_eq]

theorem metric_at_image_c2 (hχ : IsDeformationC2On U χ) (hp : IsInverseChartC2 U χ ψ)
    (hx : X ∈ U) :
    spatialMetric ψ (χ X) = (leftCauchyGreen (deformationGradient χ X))⁻¹ := by
  rw [spatialMetric, inverse_gradient_c2 hχ hp hx, rivlin_inverse_metric]

theorem metric_c1_of_inverse_chart_c2 {U : Set V} {χ ψ : V → V}
    (hχ : IsDeformationC2On U χ) (hp : IsInverseChartC2 U χ ψ) :
    IsMetricC1On (χ '' U) (spatialMetric ψ) := by
  refine ⟨hp.2.1, ?_, ?_⟩
  · rintro _ ⟨Y, hy, rfl⟩
    rw [metric_at_image_c2 hχ hp hy]
    exact (leftCauchyGreen_posDef _ (hχ.2 Y hy).ne').inv
  · intro i j x hx
    have he (k l : Fin 3) : ContDiffAt ℝ 1 (fun y => deformationGradient ψ y k l) x :=
      entry_c1_of_contDiffAt (hp.2.2.2.contDiffAt (hp.2.1.mem_nhds hx)) (k,l)
    apply ContDiffAt.contDiffWithinAt
    unfold spatialMetric rightCauchyGreen
    rw [show (fun y => ((deformationGradient ψ y).transpose * deformationGradient ψ y) i j) =
        fun y => ∑ k, deformationGradient ψ y k i * deformationGradient ψ y k j
      from funext fun y => by simp [Matrix.mul_apply]]
    exact ContDiffAt.sum fun k _ => (he k i).mul (he k j)

end LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial
