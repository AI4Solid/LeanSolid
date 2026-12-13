module

public import Adapters.PDEAtlas.Graph
public import Adapters.PDEAtlas.Geometry
public import PDE.Spaces.Sobolev.Boundary.Trace.C1.Operator

/-! # Vector trace on the LeanSolid graph of a bounded C¹ body -/
@[expose] public section
open MeasureTheory Set SobolevSpace.Boundary SobolevSpace.Trace.C1
open SobolevSpace.Boundary.Geometry.SurfaceMeasure
open LeanSolid.Elastostatics.Sobolev.Domain
noncomputable section
namespace LeanSolid.PDEAtlas
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 250000
set_option backward.isDefEq.respectTransparency false

variable {m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}

theorem inverseSurface (Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))) :
    MeasurePreserving coordinates.symm
      ((cartesianSurface (surfaceMeasure Ω)).restrict (frontier (coordinates '' Ω)))
      (surfaceMeasure Ω) := by
  have he := MeasurePreserving.symm coordinates.toHomeomorph.toMeasurableEquiv
    (coordinates_surface_preserving Ω (surfaceMeasure Ω))
  unfold surfaceMeasure at he ⊢
  rw [Measure.restrict_restrict measurableSet_frontier, inter_self] at he
  exact he

/-- Construct the continuous trace and verify its action on all smooth fields. -/
def boundaryTrace (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) (h : HasC1GraphBoundary Ω) :
    BoundaryTrace (coordinates_image_isBounded hb) (cartesianSurface (surfaceMeasure Ω)) := by
  let := h.c1ExtensionAtlas ho hb
  let e := inverseSurface Ω
  let pull := (Lp.compMeasurePreservingₗᵢ ℝ coordinates.symm e
    (p := 2) (E := ℝ)).toContinuousLinearMap
  let T := fun i => pull.comp ((SobolevSpace.Trace.C1.trace (Ω := Ω)).comp
    (componentW12 Ω (coordinates_image_isBounded hb) i))
  refine ⟨(PiLp.continuousLinearEquiv 2 ℝ
    (fun _ : Fin (m + 1) => Lp ℝ 2 ((cartesianSurface (surfaceMeasure Ω)).restrict
      (frontier (coordinates '' Ω))))).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi T), ?_⟩
  intro w i
  change (T i (smoothInH1 _ w) : (Fin (m + 1) → ℝ) → ℝ) =ᵐ[_] _
  obtain ⟨φ, hφ, eq⟩ := compact_representative Ω (coordinates_image_isBounded hb) ho hb w i
  rw [← globalTestFunctionToDomainW1pLinear_eq_mk (Ω := Ω) 2 φ] at eq
  unfold T
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, eq, trace_classical]
  refine (Lp.coeFn_compMeasurePreserving _ e).trans ?_
  have hφ' := globalTestFunctionBoundaryLpLinear_apply_ae (Ω := Ω) 2 φ
  filter_upwards [e.quasiMeasurePreserving.ae hφ', ae_restrict_mem measurableSet_frontier]
    with x hx hx'
  rw [← coordinates_frontier] at hx'
  obtain ⟨y, hy, rfl⟩ := hx'
  refine hx.trans ?_
  rw [ContinuousLinearEquiv.symm_apply_apply]
  exact hφ y hy

end LeanSolid.PDEAtlas
