module

public import LeanSolid.Math.LipschitzGraph
public import LeanSolid.Elastostatics.Sobolev.BoundaryCoordinates
public import LeanSolid.Elastostatics.StrongEquilibrium
public import PDE.Spaces.Sobolev.Boundary.Atlas.Geometric.GraphConstruction
public import PDE.Spaces.Sobolev.Boundary.Flux.GaussGreen.Scalar
public import PDE.Spaces.Sobolev.Boundary.Trace.C1.Normal.Continuity

/-! # C¹ graph domains via the directional Gauss–Green theorem of PDEAtlas -/
@[expose] public section
open MeasureTheory Set
open SobolevSpace.Boundary SobolevSpace.Boundary.Geometry.SurfaceMeasure
open SobolevSpace.Trace.C1
open LeanSolid.Elastostatics.Sobolev.Domain
open scoped InnerProductSpace
noncomputable section
namespace LeanSolid.PDEAtlas

variable {m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}

/-- The C¹ charts yield a special case of the Lipschitz interface. -/
theorem lipschitz_of_c1 (h : HasC1GraphBoundary Ω) :
    LeanSolid.Math.HasLipschitzGraphBoundary Ω := by
  intro x hx
  obtain ⟨e, g, hg, he, hp⟩ := h x hx
  exact ⟨e, g, hg.exists_lipschitzOnWith, he, hp⟩

section
variable [C1ExtensionAtlas (m + 1) Ω]

open Classical in
def normal (Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))) [C1ExtensionAtlas (m + 1) Ω]
    (x : EuclideanSpace ℝ (Fin (m + 1))) : EuclideanSpace ℝ (Fin (m + 1)) :=
  if hx : x ∈ frontier Ω then outwardUnitNormal (Ω := Ω) ⟨x, hx⟩ else 0

theorem normal_on {x : EuclideanSpace ℝ (Fin (m + 1))} (hx : x ∈ frontier Ω) :
    normal Ω x = outwardUnitNormal (Ω := Ω) ⟨x, hx⟩ := by
  simp [normal, hx]

theorem normal_continuous : ContinuousOn (normal Ω) (frontier Ω) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact (continuous_outwardUnitNormal (Ω := Ω)).congr fun x => (normal_on x.property).symm

theorem flux (h : HasC1GraphBoundary Ω) (j : Fin (m + 1))
    (f : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) (hf : ContDiff ℝ 1 f) :
    (∫ x in Ω, fderiv ℝ f x (EuclideanSpace.single j 1)) =
      ∫ y in frontier Ω, ⟪f y • EuclideanSpace.single j 1, normal Ω y⟫_ℝ ∂surfaceMeasure Ω := by
  rw [Flux.integral_fderiv_eq_normalFlux h hf]
  unfold surfaceMeasure
  rw [Measure.restrict_restrict measurableSet_frontier, inter_self]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_frontier] with x hx
  rw [normalFlux_eq_inner _ hx, normal_on hx]

end

/-- The atlas is constructed from local graph data. No integration formula is supplied. -/
def geometry (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) (h : HasC1GraphBoundary Ω) :
    LeanSolid.Math.GaussBoundary (coordinates '' Ω) (cartesianSurface (surfaceMeasure Ω)) := by
  let := h.c1ExtensionAtlas ho hb
  exact gaussOfContinuousNormal Ω (surfaceMeasure Ω) (normal Ω) normal_continuous
    (fun x hx => by rw [normal_on hx, norm_outwardUnitNormal]) (flux h)

end LeanSolid.PDEAtlas
