import Adapters.PDEAtlas.GraphEnergy
import Adapters.PDEAtlas.LipschitzGeometry
import LeanSolid.Math.Calculus.FaceTrace
import LeanSolid.Elastostatics.Betti

open MeasureTheory Set LeanSolid.Elastostatics.Sobolev.Domain
noncomputable section
namespace LeanSolid.PDEAtlas
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
  {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsFiniteMeasure μ]
  {N : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}

theorem lipschitz_trace_exists (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hm : Measurable N) (hs : ∀ᵐ x ∂μ, x ∈ frontier Ω ∧ ‖N x‖ = 1)
    (hl : ∀ x ∈ frontier Ω, ∃ p : LeanSolid.Math.LipschitzPatch Ω, x ∈ p.region ∧
      μ.restrict p.region = (graphArea p).restrict p.region ∧
      N =ᵐ[μ.restrict p.region] graphNormal p) :
    Nonempty (BoundaryTrace (coordinates_image_isBounded hb) (cartesianSurface μ)) := by
  let b := coordinates_image_isBounded hb
  have mem (i : Fin n) (w : smoothFields n) : MemLp (w.val i ∘ coordinates) 2 μ := by
    have hc := (w.property i).continuous.comp coordinates.continuous
    rw [memLp_two_iff_integrable_sq hc.aestronglyMeasurable]
    exact surface_integrable hb hs (hc.pow 2)
  let ev (i : Fin n) : smoothFields n →ₗ[ℝ] Lp ℝ 2 μ :=
    { toFun := fun w => (mem i w).toLp _
      map_add' := fun w u => MemLp.toLp_add (mem i w) (mem i u)
      map_smul' := fun a w => MemLp.toLp_const_smul a (mem i w) }
  have extend (i : Fin n) : ∃ T : H1 b →L[ℝ] Lp ℝ 2 μ, ∀ w, T (smoothInH1 b w) = ev i w := by
    apply ExistsUnique.exists
    apply LeanSolid.Math.existsUnique_continuous_trace _ _ (denseRange_smoothInH1 b)
    obtain ⟨C,hC,h⟩ := smooth_trace_sq Ω b ho hb hm hs hl i
    refine ⟨Real.sqrt C, fun w => ?_⟩
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt hC, ← row_sq (ev i w) (mem i w).coeFn_toLp]
    exact h w
  choose T hT using extend
  have e : MeasurePreserving coordinates.symm
      ((cartesianSurface μ).restrict (frontier (coordinates '' Ω))) μ := by
    have h := MeasurePreserving.symm coordinates.toHomeomorph.toMeasurableEquiv
      (coordinates_surface_preserving Ω μ)
    rwa [Measure.restrict_eq_self_of_ae_mem (hs.mono fun _ h => h.1)] at h
  let pull := (Lp.compMeasurePreservingₗᵢ ℝ coordinates.symm e (p := 2) (E := ℝ)).toContinuousLinearMap
  refine ⟨⟨(PiLp.continuousLinearEquiv 2 ℝ
    (fun _ : Fin n => Lp ℝ 2 ((cartesianSurface μ).restrict
      (frontier (coordinates '' Ω))))).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi (fun i => pull.comp (T i))), ?_⟩⟩
  intro w i
  change (pull (T i (smoothInH1 b w)) : (Fin n → ℝ) → ℝ) =ᵐ[_] _
  rw [hT]
  refine (Lp.coeFn_compMeasurePreserving _ e).trans ?_
  filter_upwards [e.quasiMeasurePreserving.ae (mem i w).coeFn_toLp] with x hx
  exact hx.trans (by simp)

/-- Both constructions share the very same physical boundary measure. -/
structure LipschitzBoundaryData (hb : Bornology.IsBounded Ω) where
  surface : Measure (EuclideanSpace ℝ (Fin n))
  finite : IsFiniteMeasure surface
  onFrontier : ∀ᵐ x ∂surface, x ∈ frontier Ω
  localArea : ∀ x ∈ frontier Ω, ∃ p : LeanSolid.Math.LipschitzPatch Ω, x ∈ p.region ∧
    surface.restrict p.region = (graphArea p).restrict p.region
  geometry : LeanSolid.Math.GaussBoundary (coordinates '' Ω) (cartesianSurface surface)
  trace : BoundaryTrace (coordinates_image_isBounded hb) (cartesianSurface surface)

def lipschitz_boundary (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : LeanSolid.Math.HasLipschitzGraphBoundary Ω) : LipschitzBoundaryData hb :=
  Classical.choice (by
    obtain ⟨s,N,hi,hm,hs,hl⟩ := lipschitz_surface ho hb hg
    obtain ⟨T⟩ := lipschitz_trace_exists ho hb hm hs hl
    refine ⟨⟨s,hi,hs.mono (fun _ hx => hx.1),?_,gaussOfMeasurableNormal Ω s N hm hs
      (fun _ hf => global_flux ho hb hm hs hl hf),T⟩⟩
    intro x hx
    obtain ⟨p,hp,he,_⟩ := hl x hx
    exact ⟨p,hp,he⟩)

end LeanSolid.PDEAtlas
