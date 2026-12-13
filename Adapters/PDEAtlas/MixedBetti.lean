import Adapters.PDEAtlas.FiniteStrips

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

/-- Mixed reciprocity obtained by density in the true zero-trace space.
The traction patch is the complement of the closed displacement part
when restricted to the frontier. -/
theorem betti_mixed_by_density {D : Set (EuclideanSpace ℝ (Fin n))}
    (hd : IsClosed D) (hD : D ⊆ frontier Ω) (hq : QuadraticInterface Ω D)
    {u v : (supportKernel (lipschitz_boundary ho hb h).trace (coordinates '' D)ᶜ)} {b g : VectorL2 (coordinates '' Ω)}
    (major : VirtualWork.MajorSymmetric C)
    (H : CauchyState (lipschitz_boundary ho hb h).geometry (coordinates '' D)ᶜ σ b t)
    (K : CauchyState (lipschitz_boundary ho hb h).geometry (coordinates '' D)ᶜ ρ g r)
    (hu : RepresentsStress C (supportKernel (lipschitz_boundary ho hb h).trace (coordinates '' D)ᶜ) u σ) (hv : RepresentsStress C (supportKernel (lipschitz_boundary ho hb h).trace (coordinates '' D)ᶜ) v ρ) :
    (∑ i, ∫ x in (coordinates '' Ω), displacementOn (supportKernel (lipschitz_boundary ho hb h).trace (coordinates '' D)ᶜ) v i x * b i x) +
      (∑ i, ∫ y in frontier (coordinates '' Ω), (lipschitz_boundary ho hb h).trace.toMap v.val i y * t i y ∂(cartesianSurface (lipschitz_boundary ho hb h).surface)) =
    (∑ i, ∫ x in (coordinates '' Ω), displacementOn (supportKernel (lipschitz_boundary ho hb h).trace (coordinates '' D)ᶜ) u i x * g i x) +
      (∑ i, ∫ y in frontier (coordinates '' Ω), (lipschitz_boundary ho hb h).trace.toMap u.val i y * r i y ∂(cartesianSurface (lipschitz_boundary ho hb h).surface)) := by
  exact betti_from_cauchy (lipschitz_boundary ho hb h).trace
    (lipschitz_mixed_density ho hb h hd hD hq) major H K hu hv

end LeanSolid.PDEAtlas.Lipschitz
