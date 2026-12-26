module

public import LeanSolid.Constitutive.Hyperelasticity.Ericksen.Sobolev.Charts

/-! Correspondence of material and spatial constitutive laws on a bi-Lipschitz chart. -/

@[expose] public section

noncomputable section
namespace LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial

open LeanSolid.Math LeanSolid.ContinuumMechanics
open LeanSolid.ContinuumMechanics.Hyperelasticity
open Spatial.Representation Spatial.Representation.Finite
open MeasureTheory TopologicalSpace Set Filter
open scoped ContDiff Distributions Matrix Matrix.Norms.Operator NNReal Topology

private theorem image_inverse_eq_source {U : Set V} {χ ψ : V → V}
    (hp : IsBiLipschitzChartOn U χ ψ) : ψ '' (χ '' U) = U := by
  ext X
  constructor
  · rintro ⟨y, ⟨x, hx, rfl⟩, rfl⟩
    simpa only [hp.invOn.1 hx] using hx
  · intro hx
    exact ⟨χ X, mem_image_of_mem χ hx, hp.invOn.1 hx⟩

private theorem chart_inverse_on_image {U : Set V} {χ ψ : V → V} (hp : IsBiLipschitzChartOn U χ ψ) :
    IsBiLipschitzChartOn (χ '' U) ψ χ := by
  have hU := image_inverse_eq_source hp
  refine ⟨hp.image_open, hU.symm ▸ hp.source_open, ⟨hp.invOn.2, ?_⟩, hp.inverse_lipschitz, ?_⟩
  · simpa only [hU] using hp.invOn.1
  · simpa only [hU] using hp.forward_lipschitz

private theorem exists_compact_positive_metric_range {U : Set V} {χ ψ : V → V}
    (hp : IsBiLipschitzChartOn U χ ψ) :
    ∃ S : Set Mat, IsCompact S ∧ (∀ a ∈ S, a.PosDef) ∧
      ∀ᵐ x ∂(volume.restrict (χ '' U)), spatialMetric ψ x ∈ S := by
  let D := χ '' U
  obtain ⟨L, hL⟩ := hp.forward_lipschitz
  obtain ⟨P, hP⟩ := hp.inverse_lipschitz
  let toMat (A : V →L[ℝ] V) : Mat := LinearMap.toMatrix' A.toLinearMap
  have hm : Continuous toMat := by
    apply continuous_matrix
    intro i j
    exact (continuous_apply i).comp ((ContinuousLinearMap.apply ℝ V (Pi.single j 1 : V)).continuous)
  let B : Set ((V →L[ℝ] V) × (V →L[ℝ] V)) :=
    Metric.closedBall 0 (L : ℝ) ×ˢ Metric.closedBall 0 (P : ℝ)
  let A (p : (V →L[ℝ] V) × (V →L[ℝ] V)) := (toMat p.1, toMat p.2)
  have hB : IsCompact B := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hA : Continuous A := (hm.comp continuous_fst).prodMk (hm.comp continuous_snd)
  let Z : Set (Mat × Mat) := {p | p.1 * p.2 = 1}
  have hZ : IsClosed Z := isClosed_eq (continuous_fst.mul continuous_snd) continuous_const
  let K := A '' B ∩ Z
  have hK : IsCompact K := (hB.image hA).inter_right hZ
  let c (p : Mat × Mat) := rightCauchyGreen p.2
  have hc : Continuous c := (continuous_snd.matrix_transpose).mul continuous_snd
  let S := c '' K
  refine ⟨S, hK.image hc, ?_, ?_⟩
  · rintro _ ⟨p, hp', rfl⟩
    have h : p.1.det * p.2.det = 1 := by
      rw [← Matrix.det_mul, show p.1 * p.2 = 1 from hp'.2, Matrix.det_one]
    exact rightCauchyGreen_posDef _ (fun h0 => by
      change p.2.det = 0 at h0
      rw [h0, mul_zero] at h
      exact zero_ne_one h)
  · have hχd : ∀ᵐ X ∂(volume.restrict U), DifferentiableAt ℝ χ X := by
      filter_upwards [hL.ae_differentiableWithinAt (μ := volume) hp.source_open.measurableSet,
        ae_restrict_mem (μ := volume) hp.source_open.measurableSet] with x hx hxU
      exact hx.differentiableAt (hp.source_open.mem_nhds hxU)
    have hRev := chart_inverse_on_image hp
    have hrange := image_inverse_eq_source hp
    have hχd' : ∀ᵐ x ∂(volume.restrict D), DifferentiableAt ℝ χ (ψ x) :=
      biLipschitz_eventually_comp hRev (by simpa only [hrange] using hχd)
    filter_upwards [hχd', hP.ae_differentiableWithinAt (μ := volume) hp.image_open.measurableSet,
      ae_restrict_mem (μ := volume) hp.image_open.measurableSet] with x hx hd hxD
    have hψd := hd.differentiableAt (hp.image_open.mem_nhds hxD)
    have hxU : ψ x ∈ U := by
      rcases hxD with ⟨y, hy, rfl⟩
      simpa only [hp.invOn.1 hy] using hy
    let F := deformationGradient χ (ψ x)
    let G := deformationGradient ψ x
    have hFG : F * G = 1 := by
      have he : (χ ∘ ψ) =ᶠ[𝓝 x] id :=
        eventually_of_mem (hp.image_open.mem_nhds hxD) fun _ hy => hp.invOn.2 hy
      exact (deformationGradient_comp hψd hx).symm.trans ((gradient_congr he).trans (deformationGradient_id x))
    refine ⟨(F, G), ⟨?_, hFG⟩, rfl⟩
    refine ⟨(fderiv ℝ χ (ψ x), fderiv ℝ ψ x), ⟨?_, ?_⟩, ?_⟩
    · simpa [Metric.mem_closedBall, dist_zero_right] using
        norm_fderiv_le_of_lipschitzOn ℝ (hp.source_open.mem_nhds hxU) hL
    · simpa [Metric.mem_closedBall, dist_zero_right] using
        norm_fderiv_le_of_lipschitzOn ℝ (hp.image_open.mem_nhds hxD) hP
    · simp only [A, F, G, toMat, deformationGradient_eq_toMatrix hx, deformationGradient_eq_toMatrix hψd]

private theorem locallyIntegrable_spatialStress_of_biLipschitz_chart {U : Set V} {χ ψ : V → V}
    {W : V → ℝ} (hp : IsBiLipschitzChartOn U χ ψ) (hw : SpatialLaw 1 W) :
    ∀ i j, LocallyIntegrableOn (fun x => spatialStress W (spatialMetric ψ) x i j) (χ '' U) volume := by
  classical
  let : MeasurableSpace Mat := borel Mat
  let : BorelSpace Mat := ⟨rfl⟩
  obtain ⟨S, hS, hP, hmem⟩ := exists_compact_positive_metric_range hp
  let s := S.piecewise (paperStress W) (fun _ => (0 : Mat))
  have hSσ : ContinuousOn (paperStress W) S :=
    paperStress_continuousOn_of_spatialLaw_one hP hw
  have hs : Measurable s :=
    hSσ.measurable_piecewise continuousOn_const hS.isClosed.measurableSet
  let asMat : (Fin 3 → Fin 3 → ℝ) → Mat := Matrix.of
  have ha : Continuous asMat := continuous_matrix fun i j => (continuous_apply j).comp (continuous_apply i)
  have hdata : Measurable (fun (x : V) (i j : Fin 3) => deformationGradient ψ x i j) :=
    Measurable.of_eval fun i => Measurable.of_eval fun j => measurable_gradient_entry ψ i j
  have hd : Measurable (deformationGradient ψ) := ha.measurable.comp hdata
  have hm : Measurable (spatialMetric ψ) :=
    (show Continuous (rightCauchyGreen : Mat → Mat) from
      continuous_id.matrix_transpose.mul continuous_id).measurable.comp hd
  intro i j
  let q (x : V) := s (spatialMetric ψ x) i j
  have hq : Measurable q :=
    (Reconstruction.entry i j).continuous.measurable.comp (hs.comp hm)
  have he (x : V) (hx : spatialMetric ψ x ∈ S) :
      q x = spatialStress W (spatialMetric ψ) x i j := by
    simp [q, s, spatialStress, hx]
  apply LocallyIntegrableOn.congr (hmem.mono he)
  apply (locallyIntegrableOn_iff hp.image_open.isLocallyClosed).2
  intro T hTD hT
  have hC : ContinuousOn (fun a => paperStress W a i j) S :=
    (Reconstruction.entry i j).continuous.comp_continuousOn hSσ
  obtain ⟨B, hBpos, hB⟩ := (hS.image_of_continuousOn hC).isBounded.exists_pos_norm_le
  apply Integrable.mono (integrableOn_const (C := B) (μ := volume) hT.measure_ne_top)
    hq.aestronglyMeasurable
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hTD hmem] with x hx
  change ‖q x‖ ≤ ‖B‖
  rw [Real.norm_of_nonneg hBpos.le, he x hx]
  exact hB _ ⟨spatialMetric ψ x, hx, rfl⟩

private theorem weak_equilibrium_of_spatialLaw_iff_on_biLipschitz_chart
    {U : Set V} {χ ψ : V → V} {F : V → Mat} {W : V → ℝ}
    (hp : IsBiLipschitzChartOn U χ ψ) (hF : HasSobolevGradientOn U χ F)
    (hJ : ∀ᵐ X ∂(volume.restrict U), 0 < jacobian (F X)) (hw : SpatialLaw 2 W) :
    IsWeakBalanceOn U (sobolevPiolaField (W ∘ reciprocalTriple) F) ↔
      IsWeakBalanceOn (χ '' U) (spatialStress W (spatialMetric ψ)) := by
  have h₁ := hw.lower (by decide : 1 ≤ 2)
  have he : sobolevPiolaField (W ∘ reciprocalTriple) F =ᵐ[volume.restrict U]
      fun X => firstPiola (F X) (spatialStress W (spatialMetric ψ) (χ X)) := by
    filter_upwards [ae_inverse_gradient_of_biLipschitz_chart hp hF, hJ] with X hFInv hX
    rw [spatialStress, spatialMetric, hFInv, ← rivlin_inverse_metric, stress_transform_c1 hX h₁,
      sobolevPiolaField, firstPiola, cauchyFromPiola, Matrix.smul_mul, Matrix.mul_assoc,
      ← Matrix.transpose_mul, Matrix.adjugate_mul, Matrix.transpose_smul, Matrix.transpose_one,
      Matrix.mul_smul, mul_one, smul_smul, show (F X).det = jacobian (F X) by rfl,
      inv_mul_cancel₀ hX.ne', one_smul]
  exact (weak_balance_congr_ae he).trans
    (weak_piola_iff_of_biLipschitz_chart hp hF hJ (locallyIntegrable_spatialStress_of_biLipschitz_chart hp h₁))

/-- Distributional balance for a material law agrees with balance for the reciprocal spatial law. -/
theorem sobolev_weak_material_equilibrium_iff_of_biLipschitz_chart
    {U : Set V} {χ ψ : V → V} {F : V → Mat} {W : V → ℝ}
    (hp : IsBiLipschitzChartOn U χ ψ) (hF : HasSobolevGradientOn U χ F)
    (hJ : ∀ᵐ X ∂(volume.restrict U), 0 < jacobian (F X)) (hw : MaterialLaw 2 W) :
    IsWeakBalanceOn U (sobolevPiolaField W F) ↔
      IsWeakBalanceOn (χ '' U) (spatialStress (W ∘ reciprocalTriple) (spatialMetric ψ)) := by
  have hs : sobolevPiolaField ((W ∘ reciprocalTriple) ∘ reciprocalTriple) F
      =ᵐ[volume.restrict U] sobolevPiolaField W F :=
    hJ.mono fun _ hX => piola_twice W hX
  exact (weak_balance_congr_ae hs).symm.trans
    (weak_equilibrium_of_spatialLaw_iff_on_biLipschitz_chart hp hF hJ ((material_energy_iff_c2 W).mp hw))

/-- Reference and spatial universality agree on each orientation-preserving bi-Lipschitz chart. -/
theorem sobolev_weak_universal_c2_iff_spatial_of_biLipschitz_chart
    {U : Set V} {χ ψ : V → V} {F : V → Mat}
    (hp : IsBiLipschitzChartOn U χ ψ) (hF : HasSobolevGradientOn U χ F)
    (hJ : ∀ᵐ X ∂(volume.restrict U), 0 < jacobian (F X)) :
    IsSobolevWeakUniversalC2On U F ↔
      IsWeakSpatialUniversalC2On (χ '' U) (spatialMetric ψ) := by
  constructor
  · intro hu W hw
    exact (weak_equilibrium_of_spatialLaw_iff_on_biLipschitz_chart hp hF hJ hw).mp
      (hu _ ((reciprocal_iff 2 W).mp hw))
  · intro hu W hw
    exact (sobolev_weak_material_equilibrium_iff_of_biLipschitz_chart hp hF hJ hw).mpr
      (hu _ ((material_energy_iff_c2 W).mp hw))

end LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial
end
