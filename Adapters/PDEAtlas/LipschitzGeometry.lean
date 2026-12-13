import Adapters.PDEAtlas.GlobalFlux
import LeanSolid.Elastostatics.Sobolev.BoundaryCoordinates

open MeasureTheory Set LeanSolid.Elastostatics.Sobolev.Domain
open scoped RealInnerProductSpace
noncomputable section
namespace LeanSolid.PDEAtlas

variable {n : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin n)

def gaussOfMeasurableNormal (Ω : Set X) (s : Measure X) [IsFiniteMeasure s]
    (N : X → X) (hm : Measurable N)
    (hs : ∀ᵐ x ∂s, x ∈ frontier Ω ∧ ‖N x‖ = 1)
    (hg : ∀ f : X → ℝ, ContDiff ℝ 1 f → ∀ v : X,
        (∫ x in Ω, fderiv ℝ f x v) = ∫ x, ⟪N x, v⟫ * f x ∂s) :
    LeanSolid.Math.GaussBoundary (coordinates '' Ω) (cartesianSurface s) where
  normal := cartesianNormal N
  gauss j f hf := by
    apply coordinates_gauss Ω s N j f hf
    rw [hg _ (hf.comp coordinates.contDiff)]
    rw [Measure.restrict_eq_self_of_ae_mem (hs.mono fun _ h => h.1)]
    apply integral_congr_ae
    filter_upwards with y
    rw [real_inner_smul_left, real_inner_comm, mul_comm]
    rfl
  finite := by unfold cartesianSurface; infer_instance
  boundedNormal j := by
    apply ae_restrict_of_ae
    have h : Measurable (fun x => cartesianNormal N x j) :=
      (measurable_pi_apply j).comp (coordinates.continuous.measurable.comp
        (hm.comp coordinates.symm.continuous.measurable))
    apply (ae_map_iff coordinates.continuous.measurable.aemeasurable
      (measurableSet_le h.norm measurable_const)).mpr
    filter_upwards [hs] with x hx
    unfold cartesianNormal
    rw [ContinuousLinearEquiv.symm_apply_apply, coordinates_apply]
    exact (PiLp.norm_apply_le (N x) j).trans hx.2.le
  measurableNormal j := by
    exact ((measurable_pi_apply j).comp (coordinates.continuous.measurable.comp
      (hm.comp coordinates.symm.continuous.measurable))).aestronglyMeasurable

theorem lipschitz_geometry {Ω : Set X} (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : LeanSolid.Math.HasLipschitzGraphBoundary Ω) :
    ∃ s : Measure X, IsFiniteMeasure s ∧
      Nonempty (LeanSolid.Math.GaussBoundary (coordinates '' Ω) (cartesianSurface s)) := by
  obtain ⟨s,N,hi,hm,hs,h⟩ := lipschitz_gauss_green ho hb hg
  exact ⟨s,hi,⟨gaussOfMeasurableNormal Ω s N hm hs h⟩⟩

end LeanSolid.PDEAtlas
