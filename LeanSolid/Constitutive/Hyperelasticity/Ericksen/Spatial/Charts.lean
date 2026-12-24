module

public import LeanSolid.Constitutive.Hyperelasticity.Ericksen.Spatial.Energy
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import LeanSolid.ContinuumMechanics.Theorems
import LeanSolid.Constitutive.Hyperelasticity.RivlinInverseStrain
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
namespace LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial

open LeanSolid.Math LeanSolid.ContinuumMechanics
open LeanSolid.ContinuumMechanics.Hyperelasticity
open scoped ContDiff

variable {Ω U D : Set V} {χ ψ : V → V} {X x : V}
variable {W : V → ℝ} {c : V → Mat} {F : Mat}
open Filter
open scoped Topology Matrix

theorem derivative_equiv (ho : IsOpen Ω) (hχ : IsDeformationOn Ω χ) (hx : X ∈ Ω) :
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

theorem image_nhds (ho : IsOpen Ω) (hχ : IsDeformationOn Ω χ) (hx : X ∈ Ω) :
    map χ (𝓝 X) = 𝓝 (χ X) := by
  obtain ⟨L, hL⟩ := derivative_equiv ho hχ hx
  have hd := hχ.1.contDiffAt (ho.mem_nhds hx)
  exact (hd.toOpenPartialHomeomorph χ hL (by norm_num)).map_nhds_eq
    (hd.mem_toOpenPartialHomeomorph_source hL (by norm_num))

theorem inverse_chart_of_injOn (ho : IsOpen Ω) (hχ : IsDeformationOn Ω χ)
    (hi : Set.InjOn χ Ω) :
    IsInverseChart Ω χ (Function.invFunOn χ Ω) := by
  have hi' := hi.leftInvOn_invFunOn
  refine ⟨ho, ?_, ⟨hi', ?_⟩, ?_⟩
  · apply isOpen_iff_mem_nhds.mpr
    rintro _ ⟨Y, hy, rfl⟩
    rw [← image_nhds ho hχ hy]
    exact image_mem_map (ho.mem_nhds hy)
  · rintro _ ⟨Y, hy, rfl⟩
    rw [hi' hy]
  · rintro _ ⟨Y, hy, rfl⟩
    obtain ⟨L, hL⟩ := derivative_equiv ho hχ hy
    have hd := hχ.1.contDiffAt (ho.mem_nhds hy)
    let e := hd.toOpenPartialHomeomorph χ hL (by norm_num)
    apply ContDiffAt.contDiffWithinAt
    apply (hd.to_localInverse hL (by norm_num)).congr_of_eventuallyEq
    rw [Filter.EventuallyEq, ← image_nhds ho hχ hy, eventually_map]
    have he : Y ∈ e.source := hd.mem_toOpenPartialHomeomorph_source hL (by norm_num)
    filter_upwards [ho.mem_nhds hy, e.open_source.mem_nhds he] with Z hz hez
    exact (hi' hz).trans (e.left_inv hez).symm

theorem inverse_cover (ho : IsOpen Ω) (hχ : IsDeformationOn Ω χ) :
    HasInverseCover Ω χ := by
  intro Y hy
  obtain ⟨L, hL⟩ := derivative_equiv ho hχ hy
  have hd := hχ.1.contDiffAt (ho.mem_nhds hy)
  let e := hd.toOpenPartialHomeomorph χ hL (by norm_num)
  let S := Ω ∩ e.source
  have hs : S ⊆ Ω := Set.inter_subset_left
  have hi : Set.InjOn χ S := e.injOn.mono Set.inter_subset_right
  refine ⟨S, hs, ⟨hy, hd.mem_toOpenPartialHomeomorph_source hL (by norm_num)⟩, Function.invFunOn χ S, ?_⟩
  exact inverse_chart_of_injOn (ho.inter e.open_source)
    ⟨hχ.1.mono hs, fun Z hz => hχ.2 Z (hs hz)⟩ hi

theorem inverse_gradient (hχ : IsDeformationOn U χ) (hp : IsInverseChart U χ ψ)
    (hx : X ∈ U) : deformationGradient ψ (χ X) = (deformationGradient χ X)⁻¹ := by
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

theorem metric_at_image (hχ : IsDeformationOn U χ) (hp : IsInverseChart U χ ψ)
    (hx : X ∈ U) :
    spatialMetric ψ (χ X) = (leftCauchyGreen (deformationGradient χ X))⁻¹ := by
  rw [spatialMetric, inverse_gradient hχ hp hx, rivlin_inverse_metric]

theorem density_inverse (hF : 0 < jacobian F) :
    densityRatio (leftCauchyGreen F)⁻¹ = (jacobian F)⁻¹ := by
  have hi : invariant₃ (leftCauchyGreen F)⁻¹ = 1 / jacobian F ^ 2 := by
    have ht := ericksenInvariants_eq F hF
    have h := congrFun ht 2
    change invariant₃ (leftCauchyGreen F)⁻¹ = 1 / invariant₃ (rightCauchyGreen F) at h
    rwa [invariant₃_rightCauchyGreen] at h
  rw [densityRatio, hi, one_div, Real.sqrt_inv, Real.sqrt_sq hF.le]

theorem density_at_image (hχ : IsDeformationOn U χ) (hp : IsInverseChart U χ ψ)
    (hx : X ∈ U) :
    densityRatio (spatialMetric ψ (χ X)) = (jacobian (deformationGradient χ X))⁻¹ := by
  rw [metric_at_image hχ hp hx, density_inverse (hχ.2 X hx)]

theorem metric_positive (hχ : IsDeformationOn U χ) (hp : IsInverseChart U χ ψ)
    (hx : x ∈ χ '' U) : (spatialMetric ψ x).PosDef := by
  obtain ⟨Y, hy, rfl⟩ := hx
  rw [metric_at_image hχ hp hy]
  exact (leftCauchyGreen_posDef _ (hχ.2 Y hy).ne').inv

end LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial
