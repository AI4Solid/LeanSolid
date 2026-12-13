import Adapters.PDEAtlas.Chart
import LeanSolid.Math.LipschitzNormal
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

open MeasureTheory Set
open scoped RealInnerProductSpace
noncomputable section
namespace LeanSolid.PDEAtlas

variable {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} (p : LeanSolid.Math.LipschitzPatch Ω)

/-- Measure on the extended graph. Only its restriction to the patch describes Ω. -/
def graphArea : Measure (EuclideanSpace ℝ (Fin n)) :=
  ((chartBase p.coord).withDensity (fun y => ENNReal.ofReal ‖p.fluxVector y‖)).map
    (fun y => p.coord.symm (y, p.height y))

def graphNormal (x : EuclideanSpace ℝ (Fin n)) := p.unitNormal (p.coord x).1

theorem graphNormal_measurable : Measurable (graphNormal p) :=
  p.measurable_unitNormal.comp p.coord.continuous.fst.measurable

theorem integral_graphArea {F : EuclideanSpace ℝ (Fin n) → ℝ} (hF : Measurable F) :
    ∫ x, F x ∂graphArea p =
      ∫ y, ‖p.fluxVector y‖ * F (p.coord.symm (y, p.height y)) ∂chartBase p.coord := by
  unfold graphArea
  have hm : Continuous (fun y => p.coord.symm (y, p.height y)) :=
    p.coord.symm.continuous.comp (continuous_id.prodMk p.lip.continuous)
  rw [integral_map hm.measurable.aemeasurable
    hF.aestronglyMeasurable, integral_withDensity_eq_integral_toReal_smul
      p.measurable_fluxVector.norm.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp [smul_eq_mul]

theorem integral_patch_flux (ho : IsOpen Ω)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 1 f)
    (hc : HasCompactSupport f) (hs : tsupport f ⊆ p.region)
    (v : EuclideanSpace ℝ (Fin n)) :
    ∫ x in Ω, fderiv ℝ f x v = ∫ x, ⟪graphNormal p x, v⟫ * f x ∂graphArea p := by
  have hm : Measurable (fun x => ⟪graphNormal p x, v⟫ * f x) :=
    ((show Continuous (fun z => ⟪z, v⟫) from continuous_id.inner continuous_const).measurable.comp (graphNormal_measurable p)).mul hf.continuous.measurable
  rw [integral_graphArea p hm, integral_local_chart ho p.coord p.lip hf hc
    (fun x hx => p.agrees x (hs hx))]
  apply integral_congr_ae
  filter_upwards with y
  simp only [graphNormal, p.coord.apply_symm_apply, ← mul_assoc, p.flux_factor, p.conormal_apply]

theorem graphArea_on_frontier (ho : IsOpen Ω) :
    ∀ᵐ x ∂graphArea p, x ∈ p.region → x ∈ frontier Ω := by
  have hm : Continuous (fun y => p.coord.symm (y, p.height y)) :=
    p.coord.symm.continuous.comp (continuous_id.prodMk p.lip.continuous)
  unfold graphArea
  apply (ae_map_iff hm.measurable.aemeasurable
    (show MeasurableSet {x | x ∈ p.region → x ∈ frontier Ω} by
      simp only [imp_iff_not_or]
      exact p.isOpen.measurableSet.compl.union isClosed_frontier.measurableSet)).mpr
  filter_upwards with y hy
  exact (p.frontier_iff ho hy).mpr (by simp)

end LeanSolid.PDEAtlas
