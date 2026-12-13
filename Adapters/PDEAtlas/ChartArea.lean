import Adapters.PDEAtlas.AreaPieces
import Adapters.PDEAtlas.LipschitzTrace
import PDE.Spaces.Sobolev.Boundary.Flux.Graph.Geometry

open MeasureTheory Set SobolevSpace.Trace.HalfSpace SobolevSpace.Boundary.Flux.Graph
noncomputable section
namespace LeanSolid.PDEAtlas
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
variable {m : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin (m+1))
local notation "Y" => EuclideanSpace ℝ (Fin m)

def chartMatrix (e : X ≃L[ℝ] (Y × ℝ)) : X ≃L[ℝ] X :=
  e.trans tangentialNormalContinuousLinearEquiv.symm

theorem chartBase_det (e : X ≃L[ℝ] (Y × ℝ)) :
    chartBase e = ENNReal.ofReal |(chartMatrix e).symm.toLinearMap.det| • (volume : Measure Y) := by
  let S := tangentialNormalContinuousLinearEquiv (n := m)
  let A := chartMatrix e
  apply Measure.ext
  intro s hs
  let T : Set (Y × ℝ) := s ×ˢ Ioc (0 : ℝ) 1
  have ht : MeasurableSet T := hs.prod measurableSet_Ioc
  have hp : e ⁻¹' T = A.symm '' (S ⁻¹' T) := by
    rw [ContinuousLinearEquiv.image_eq_preimage_symm]
    ext x
    simp [A, chartMatrix, S]
  have hv : volume (S ⁻¹' T) = (volume : Measure Y).prod volume T := by
    have h := (measurePreserving_tangentialNormalMeasurableEquiv (n := m)).measure_preimage
      (s := T) ht.nullMeasurableSet
    have eq : ⇑S = ⇑(tangentialNormalMeasurableEquiv (n := m)) :=
      funext fun x => (tangentialNormalMeasurableEquiv_apply x).symm
    rw [eq]
    simpa only [Measure.volume_eq_prod] using h
  have h := congrArg (fun μ : Measure (Y × ℝ) => μ T) (chartBase_prod e)
  have hh : (chartBase e).prod volume T =
      ENNReal.ofReal |A.symm.toLinearMap.det| * (volume : Measure Y).prod volume T := by
    refine h.trans ((Measure.map_apply e.continuous.measurable ht).trans ?_)
    rw [hp, Measure.addHaar_image_continuousLinearEquiv, hv]
  simpa [T, Measure.prod_prod, smul_apply, A] using hh

variable {Ω : Set (EuclideanSpace ℝ (Fin (m+1)))} (p : LeanSolid.Math.LipschitzPatch Ω)

def graphPoint (y : Y) : X := p.coord.symm (y, p.height y)

theorem graphPoint_jacobian (y : Y) (hy : DifferentiableAt ℝ p.height y) :
    (fderiv ℝ (graphPoint p) y).toLinearMap.normDet =
      |(chartMatrix p.coord).symm.toLinearMap.det| * ‖p.fluxVector y‖ := by
  let A := chartMatrix p.coord
  let S := tangentialNormalContinuousLinearEquiv (n := m)
  have ht : linearGraphTangent A p.height y = p.coord.symm.toContinuousLinearMap.comp
      ((ContinuousLinearMap.id ℝ _).prod (fderiv ℝ p.height y)) := by
    apply ContinuousLinearMap.ext
    intro v
    simp [linearGraphTangent, A, chartMatrix]
  have hf : HasFDerivAt (graphPoint p) (linearGraphTangent A p.height y) y := by
    rw [ht]
    exact p.coord.symm.hasFDerivAt.comp y ((hasFDerivAt_id y).prodMk hy.hasFDerivAt)
  have he : linearGraphCovector A p.height y = -p.conormal y := by
    apply ContinuousLinearMap.ext
    intro v
    change (S (A v)).2 - fderiv ℝ p.height y (S (A v)).1 = -p.conormal y v
    rw [show S (A v) = p.coord v from S.apply_symm_apply _, p.conormal_apply]
    ring
  rw [hf.fderiv, normDet_linearGraphTangent]
  simp [linearGraphConormal, he, LeanSolid.Math.LipschitzPatch.fluxVector, A]

theorem graphArea_hausdorff :
    graphArea p = (Measure.euclideanHausdorffMeasure m).restrict (range (graphPoint p)) := by
  let L := (ContinuousLinearMap.fst ℝ Y ℝ).comp p.coord.toContinuousLinearMap
  have hleft : L ∘ graphPoint p = id := by
    funext y
    exact congrArg Prod.fst (p.coord.apply_symm_apply (y, p.height y))
  have hi : Function.Injective (graphPoint p) :=
    Function.LeftInverse.injective (g := L) (fun y => congrFun hleft y)
  have hd (x : Y) (hx : DifferentiableAt ℝ (graphPoint p) x) :
      Function.Injective (fderiv ℝ (graphPoint p) x) := by
    have h := (L.hasFDerivAt.comp x hx.hasFDerivAt).fderiv
    rw [hleft, fderiv_id] at h
    exact Function.LeftInverse.injective (g := L) (fun v => DFunLike.congr_fun h.symm v)
  have hp := p.coord.symm.toContinuousLinearMap.lipschitzWith.comp (LipschitzWith.id.prodMk p.lip)
  change LipschitzWith _ (graphPoint p) at hp
  ext t ht
  change ((chartBase p.coord).withDensity (fun y => ENNReal.ofReal ‖p.fluxVector y‖)).map
    (graphPoint p) t = _
  rw [Measure.map_apply hp.continuous.measurable ht, Measure.restrict_apply ht,
    ← image_preimage_eq_inter_range, withDensity_apply _ (hp.continuous.measurable ht),
    chartBase_det, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have h := lipschitz_image_area hp (hp.continuous.measurable ht) hi.injOn (fun x _ => hd x)
  rw [finrank_euclideanSpace_fin] at h
  rw [h]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae (p.lip.ae_differentiableAt_of_real (μ := volume))] with y hy
  rw [graphPoint_jacobian p y hy, ENNReal.ofReal_mul (abs_nonneg _)]

theorem patch_area_frontier (ho : IsOpen Ω) :
    (graphArea p).restrict p.region =
      ((Measure.euclideanHausdorffMeasure m).restrict (frontier Ω)).restrict p.region := by
  rw [graphArea_hausdorff, Measure.restrict_restrict p.isOpen.measurableSet,
    Measure.restrict_restrict p.isOpen.measurableSet]
  congr 1
  ext x
  constructor
  · rintro ⟨hx,y,rfl⟩
    exact ⟨hx,(p.frontier_iff ho hx).mpr (by unfold graphPoint; rw [p.coord.apply_symm_apply])⟩
  · rintro ⟨hx,hy⟩
    refine ⟨hx,(p.coord x).1,?_⟩
    unfold graphPoint
    have h := (p.frontier_iff ho hx).mp hy
    apply p.coord.injective
    rw [p.coord.apply_symm_apply]
    exact Prod.ext rfl h

theorem surface_identification (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {μ : Measure X} (hs : ∀ᵐ x ∂μ, x ∈ frontier Ω)
    (hl : ∀ x ∈ frontier Ω, ∃ q : LeanSolid.Math.LipschitzPatch Ω, x ∈ q.region ∧
      μ.restrict q.region = (graphArea q).restrict q.region) :
    μ = (Measure.euclideanHausdorffMeasure m).restrict (frontier Ω) := by
  choose q hx he using (fun x : frontier Ω => hl x x.property)
  have hc := hb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨s,hcover⟩ := hc.elim_finite_subcover (fun x => (q x).region) (fun x => (q x).isOpen)
    (fun x h => mem_iUnion.mpr ⟨⟨x,h⟩,hx _⟩)
  have h := Measure.restrict_congr_mono hcover
    (Measure.restrict_biUnion_finset_congr.mpr (fun i _ => (he i).trans (patch_area_frontier (q i) ho)))
  rwa [Measure.restrict_eq_self_of_ae_mem hs, Measure.restrict_restrict measurableSet_frontier,
    inter_self] at h

theorem lipschitz_surface_eq_hausdorff (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : LeanSolid.Math.HasLipschitzGraphBoundary Ω) :
    (lipschitz_boundary ho hb hg).surface =
      (Measure.euclideanHausdorffMeasure m).restrict (frontier Ω) :=
  surface_identification ho hb (lipschitz_boundary ho hb hg).onFrontier
    (lipschitz_boundary ho hb hg).localArea

end LeanSolid.PDEAtlas
