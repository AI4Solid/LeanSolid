import Adapters.PDEAtlas.LipschitzTrace
import LeanSolid.Elastostatics.SupportKernel

/-! # Betti from a bounded open body with local Lipschitz boundary graphs -/

open MeasureTheory Set
open LeanSolid.Math LeanSolid.Elastostatics LeanSolid.Elastostatics.Sobolev.Domain
noncomputable section
namespace LeanSolid.PDEAtlas.Lipschitz

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
  (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) (h : HasLipschitzGraphBoundary Ω)

variable {σ ρ : LeanSolid.Math.Vector n → Tensor n}
  {C : VirtualWork.TensorField n (volume.restrict (coordinates '' Ω))}
  {t r : VirtualWork.Field n (((cartesianSurface (lipschitz_boundary ho hb h).surface)).restrict (frontier (coordinates '' Ω)))}

/-- Surface loading and body forces. Both full-space weak equations are derived
using the constructed trace and density of the smooth displacement graph. -/
theorem betti_body_surface {u v : (⊤ : Submodule ℝ (H1 (coordinates_image_isBounded hb)))} {b g : VectorL2 (coordinates '' Ω)}
    (major : VirtualWork.MajorSymmetric C)
    (H : CauchyState (lipschitz_boundary ho hb h).geometry univ σ b t)
    (K : CauchyState (lipschitz_boundary ho hb h).geometry univ ρ g r)
    (hu : RepresentsStress C (⊤ : Submodule ℝ (H1 (coordinates_image_isBounded hb))) u σ) (hv : RepresentsStress C (⊤ : Submodule ℝ (H1 (coordinates_image_isBounded hb))) v ρ) :
    (∑ i, ∫ x in (coordinates '' Ω), displacementOn (⊤ : Submodule ℝ (H1 (coordinates_image_isBounded hb))) v i x * b i x) +
      (∑ i, ∫ y in frontier (coordinates '' Ω), (lipschitz_boundary ho hb h).trace.toMap v.val i y * t i y ∂(cartesianSurface (lipschitz_boundary ho hb h).surface)) =
    (∑ i, ∫ x in (coordinates '' Ω), displacementOn (⊤ : Submodule ℝ (H1 (coordinates_image_isBounded hb))) u i x * g i x) +
      (∑ i, ∫ y in frontier (coordinates '' Ω), (lipschitz_boundary ho hb h).trace.toMap u.val i y * r i y ∂(cartesianSurface (lipschitz_boundary ho hb h).surface)) := by
  exact betti_from_cauchy (lipschitz_boundary ho hb h).trace (dense_free_tests _ _) major H K hu hv

/-- Betti (35) on a Lipschitz graph domain with no body forces. -/
theorem betti_surface_smooth {u v : (⊤ : Submodule ℝ (H1 (coordinates_image_isBounded hb)))}
    (major : VirtualWork.MajorSymmetric C)
    (H : CauchyState (lipschitz_boundary ho hb h).geometry univ σ 0 t)
    (K : CauchyState (lipschitz_boundary ho hb h).geometry univ ρ 0 r)
    (hu : RepresentsStress C (⊤ : Submodule ℝ (H1 (coordinates_image_isBounded hb))) u σ) (hv : RepresentsStress C (⊤ : Submodule ℝ (H1 (coordinates_image_isBounded hb))) v ρ)
    (f g : smoothFields n)
    (hf : u.val = smoothInH1 (coordinates_image_isBounded hb) f)
    (hg : v.val = smoothInH1 (coordinates_image_isBounded hb) g) :
    (∑ i, ∫ y in frontier (coordinates '' Ω), g.val i y * t i y ∂(cartesianSurface (lipschitz_boundary ho hb h).surface)) =
      ∑ i, ∫ y in frontier (coordinates '' Ω), f.val i y * r i y ∂(cartesianSurface (lipschitz_boundary ho hb h).surface) := by
  exact betti_classical major H K hu hv f g hf hg

/-- Mixed loading with actual vanishing trace on the complement of Γ. -/
theorem betti_supported (Γ : Set (LeanSolid.Math.Vector n)) (hm : MeasurableSet Γ) {u v : (supportKernel (lipschitz_boundary ho hb h).trace Γ)} {b g : VectorL2 (coordinates '' Ω)}
    (major : VirtualWork.MajorSymmetric C)
    (H : CauchyState (lipschitz_boundary ho hb h).geometry Γ σ b t)
    (K : CauchyState (lipschitz_boundary ho hb h).geometry Γ ρ g r)
    (hu : RepresentsStress C (supportKernel (lipschitz_boundary ho hb h).trace Γ) u σ) (hv : RepresentsStress C (supportKernel (lipschitz_boundary ho hb h).trace Γ) v ρ) :
    (∑ i, ∫ x in (coordinates '' Ω), displacementOn (supportKernel (lipschitz_boundary ho hb h).trace Γ) v i x * b i x) +
      (∑ i, ∫ y in frontier (coordinates '' Ω), (lipschitz_boundary ho hb h).trace.toMap v.val i y * t i y ∂(cartesianSurface (lipschitz_boundary ho hb h).surface)) =
    (∑ i, ∫ x in (coordinates '' Ω), displacementOn (supportKernel (lipschitz_boundary ho hb h).trace Γ) u i x * g i x) +
      (∑ i, ∫ y in frontier (coordinates '' Ω), (lipschitz_boundary ho hb h).trace.toMap u.val i y * r i y ∂(cartesianSurface (lipschitz_boundary ho hb h).surface)) := by
  exact betti_mixed (lipschitz_boundary ho hb h).trace Γ hm major H K hu hv

end LeanSolid.PDEAtlas.Lipschitz

