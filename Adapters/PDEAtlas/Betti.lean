module

public import Adapters.PDEAtlas.Trace
public import LeanSolid.Elastostatics.SupportKernel

/-! # Betti from a bounded open body with local C¹ boundary graphs -/
@[expose] public section
open MeasureTheory Set SobolevSpace.Boundary SobolevSpace.Boundary.Geometry.SurfaceMeasure
open LeanSolid.Math LeanSolid.Elastostatics LeanSolid.Elastostatics.Sobolev.Domain
noncomputable section
namespace LeanSolid.PDEAtlas

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false
variable {m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
  (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) (h : HasC1GraphBoundary Ω)

variable {σ ρ : LeanSolid.Math.Vector (m+1) → Tensor (m+1)}
  {C : VirtualWork.TensorField (m+1) (volume.restrict (coordinates '' Ω))}
  {t r : VirtualWork.Field (m+1) (((cartesianSurface (surfaceMeasure Ω))).restrict (frontier (coordinates '' Ω)))}

/-- Surface loading and body forces. Both full-space weak equations are derived
using the constructed trace and density of the smooth displacement graph. -/
theorem betti_body_surface {u v : (⊤ : Submodule ℝ (H1 (coordinates_image_isBounded hb)))} {b g : VectorL2 (coordinates '' Ω)}
    (major : VirtualWork.MajorSymmetric C)
    (H : CauchyState (geometry ho hb h) univ σ b t)
    (K : CauchyState (geometry ho hb h) univ ρ g r)
    (hu : RepresentsStress C (⊤ : Submodule ℝ (H1 (coordinates_image_isBounded hb))) u σ) (hv : RepresentsStress C (⊤ : Submodule ℝ (H1 (coordinates_image_isBounded hb))) v ρ) :
    (∑ i, ∫ x in (coordinates '' Ω), displacementOn (⊤ : Submodule ℝ (H1 (coordinates_image_isBounded hb))) v i x * b i x) +
      (∑ i, ∫ y in frontier (coordinates '' Ω), (boundaryTrace ho hb h).toMap v.val i y * t i y ∂(cartesianSurface (surfaceMeasure Ω))) =
    (∑ i, ∫ x in (coordinates '' Ω), displacementOn (⊤ : Submodule ℝ (H1 (coordinates_image_isBounded hb))) u i x * g i x) +
      (∑ i, ∫ y in frontier (coordinates '' Ω), (boundaryTrace ho hb h).toMap u.val i y * r i y ∂(cartesianSurface (surfaceMeasure Ω))) := by
  exact betti_from_cauchy (boundaryTrace ho hb h) (dense_free_tests _ _) major H K hu hv

/-- Betti (35) on a C¹ graph domain with no body forces. -/
theorem betti_surface_smooth {u v : (⊤ : Submodule ℝ (H1 (coordinates_image_isBounded hb)))}
    (major : VirtualWork.MajorSymmetric C)
    (H : CauchyState (geometry ho hb h) univ σ 0 t)
    (K : CauchyState (geometry ho hb h) univ ρ 0 r)
    (hu : RepresentsStress C (⊤ : Submodule ℝ (H1 (coordinates_image_isBounded hb))) u σ) (hv : RepresentsStress C (⊤ : Submodule ℝ (H1 (coordinates_image_isBounded hb))) v ρ)
    (f g : smoothFields (m+1))
    (hf : u.val = smoothInH1 (coordinates_image_isBounded hb) f)
    (hg : v.val = smoothInH1 (coordinates_image_isBounded hb) g) :
    (∑ i, ∫ y in frontier (coordinates '' Ω), g.val i y * t i y ∂(cartesianSurface (surfaceMeasure Ω))) =
      ∑ i, ∫ y in frontier (coordinates '' Ω), f.val i y * r i y ∂(cartesianSurface (surfaceMeasure Ω)) := by
  exact betti_classical major H K hu hv f g hf hg

/-- Mixed loading with actual vanishing trace on the complement of Γ. -/
theorem betti_supported (Γ : Set (LeanSolid.Math.Vector (m+1))) (hm : MeasurableSet Γ) {u v : (supportKernel (boundaryTrace ho hb h) Γ)} {b g : VectorL2 (coordinates '' Ω)}
    (major : VirtualWork.MajorSymmetric C)
    (H : CauchyState (geometry ho hb h) Γ σ b t)
    (K : CauchyState (geometry ho hb h) Γ ρ g r)
    (hu : RepresentsStress C (supportKernel (boundaryTrace ho hb h) Γ) u σ) (hv : RepresentsStress C (supportKernel (boundaryTrace ho hb h) Γ) v ρ) :
    (∑ i, ∫ x in (coordinates '' Ω), displacementOn (supportKernel (boundaryTrace ho hb h) Γ) v i x * b i x) +
      (∑ i, ∫ y in frontier (coordinates '' Ω), (boundaryTrace ho hb h).toMap v.val i y * t i y ∂(cartesianSurface (surfaceMeasure Ω))) =
    (∑ i, ∫ x in (coordinates '' Ω), displacementOn (supportKernel (boundaryTrace ho hb h) Γ) u i x * g i x) +
      (∑ i, ∫ y in frontier (coordinates '' Ω), (boundaryTrace ho hb h).toMap u.val i y * r i y ∂(cartesianSurface (surfaceMeasure Ω))) := by
  exact betti_mixed (boundaryTrace ho hb h) Γ hm major H K hu hv

end LeanSolid.PDEAtlas
