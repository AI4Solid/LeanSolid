module

public import LeanSolid.Math.GaussBoundary
public import LeanSolid.Elastostatics.Sobolev.EuclideanCoordinates

/-! Transport Euclidean surface measures and directional derivatives without
identifying the Euclidean and Cartesian norms. -/

@[expose] public section
open MeasureTheory Set
open scoped InnerProductSpace
noncomputable section
namespace LeanSolid.Elastostatics.Sobolev.Domain

variable {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
  (s : Measure (EuclideanSpace ℝ (Fin n)))

theorem coordinates_frontier :
    coordinates '' frontier Ω = frontier (coordinates '' Ω) :=
  coordinates.toHomeomorph.image_frontier Ω

def cartesianSurface : Measure (Fin n → ℝ) := s.map coordinates

theorem coordinates_surface_preserving :
    MeasurePreserving coordinates (s.restrict (frontier Ω))
      ((cartesianSurface s).restrict (frontier (coordinates '' Ω))) := by
  rw [← coordinates_frontier]
  exact (show MeasurePreserving coordinates s (cartesianSurface s) from
    ⟨coordinates.continuous.measurable, rfl⟩).restrict_image_emb
      coordinates.toHomeomorph.toMeasurableEquiv.measurableEmbedding _

theorem coordinates_surface_integral (f : (Fin n → ℝ) → ℝ) :
    (∫ x in frontier (coordinates '' Ω), f x ∂cartesianSurface s) =
      ∫ y in frontier Ω, f (coordinates y) ∂s :=
  ((coordinates_surface_preserving Ω s).integral_comp
    coordinates.toHomeomorph.toMeasurableEquiv.measurableEmbedding f).symm

theorem coordinates_partial (f : (Fin n → ℝ) → ℝ) (x : EuclideanSpace ℝ (Fin n))
    (hf : DifferentiableAt ℝ f (coordinates x)) (j : Fin n) :
    fderiv ℝ (f ∘ coordinates) x (EuclideanSpace.single j 1) =
      LeanSolid.Math.partialDeriv f j (coordinates x) := by
  rw [fderiv_comp x hf coordinates.differentiable.differentiableAt,
    ContinuousLinearEquiv.fderiv, ContinuousLinearMap.comp_apply]
  have e : coordinates (EuclideanSpace.single j (1 : ℝ)) = Pi.single j 1 := by
    ext i
    simp [coordinates_apply, PiLp.single_apply, Pi.single_apply]
  exact congrArg (fderiv ℝ f (coordinates x)) e

def cartesianNormal (N : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : Fin n → ℝ) : Fin n → ℝ := coordinates (N (coordinates.symm x))

theorem coordinates_normal_flux (N : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (j : Fin n) (a : ℝ) :
    ⟪a • EuclideanSpace.single j 1, N x⟫_ℝ =
      a * cartesianNormal N (coordinates x) j := by
  simp [real_inner_smul_left, EuclideanSpace.inner_single_left,
    cartesianNormal, coordinates_apply, coordinates_symm_apply]

/-- Transport a Euclidean directional flux identity to one Cartesian component. -/
theorem coordinates_gauss (N : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (j : Fin n) (f : (Fin n → ℝ) → ℝ) (hf : ContDiff ℝ 1 f)
    (h : (∫ x in Ω, fderiv ℝ (f ∘ coordinates) x (EuclideanSpace.single j 1)) =
      ∫ y in frontier Ω, ⟪f (coordinates y) • EuclideanSpace.single j 1, N y⟫_ℝ ∂s) :
    (∫ x in coordinates '' Ω, LeanSolid.Math.partialDeriv f j x) =
      ∫ y in frontier (coordinates '' Ω),
        f y * cartesianNormal N y j ∂cartesianSurface s := by
  rw [coordinates_surface_integral, ← (coordinates_measurePreservingOn Ω).integral_comp
    coordinates.toHomeomorph.toMeasurableEquiv.measurableEmbedding]
  simpa only [coordinates_partial f _ (hf.differentiable one_ne_zero _),
    coordinates_normal_flux] using h

/-- Transport Euclidean unit normals and directional flux to the common geometry API.
Continuity is only required on the boundary. -/
def gaussOfContinuousNormal [IsFiniteMeasure s]
    (N : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hn : ContinuousOn N (frontier Ω))
    (hu : ∀ x ∈ frontier Ω, ‖N x‖ = 1)
    (hg : ∀ (j : Fin n) (f : EuclideanSpace ℝ (Fin n) → ℝ), ContDiff ℝ 1 f →
      (∫ x in Ω, fderiv ℝ f x (EuclideanSpace.single j 1)) =
      ∫ y in frontier Ω, ⟪f y • EuclideanSpace.single j 1, N y⟫_ℝ ∂s) :
    LeanSolid.Math.GaussBoundary (coordinates '' Ω) (cartesianSurface s) where
  normal := cartesianNormal N
  gauss j f hf := coordinates_gauss Ω s N j f hf
    (hg j (f ∘ coordinates) (hf.comp coordinates.contDiff))
  finite := by unfold cartesianSurface; infer_instance
  boundedNormal j := by
    filter_upwards [ae_restrict_mem measurableSet_frontier] with x hx
    rw [← coordinates_frontier] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    unfold cartesianNormal
    rw [ContinuousLinearEquiv.symm_apply_apply, coordinates_apply]
    exact (PiLp.norm_apply_le (N y) j).trans (hu y hy).le
  measurableNormal j := by
    apply ContinuousOn.aestronglyMeasurable _ measurableSet_frontier
    have hm : MapsTo coordinates.symm (frontier (coordinates '' Ω)) (frontier Ω) := by
      rw [← coordinates_frontier]
      rintro _ ⟨x,hx,rfl⟩
      simpa using hx
    exact (continuous_apply j).comp_continuousOn
      (coordinates.continuous.comp_continuousOn
        (hn.comp coordinates.symm.continuous.continuousOn hm))

end LeanSolid.Elastostatics.Sobolev.Domain
