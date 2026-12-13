import Adapters.PDEAtlas.PatchArea
import LeanSolid.Math.OrientedMeasure

open MeasureTheory Set
open scoped RealInnerProductSpace
namespace LeanSolid.PDEAtlas

variable {n : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin n)
variable {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (p q : LeanSolid.Math.LipschitzPatch Ω)

theorem graphArea_compact {s : Set X} (hs : IsCompact s) : graphArea p s < ⊤ := by
  let T := (fun x => (p.coord x).1) '' s
  have ht : IsCompact T := hs.image p.coord.continuous.fst
  have hm : Continuous (fun y => p.coord.symm (y, p.height y)) :=
    p.coord.symm.continuous.comp (continuous_id.prodMk p.lip.continuous)
  unfold graphArea
  rw [Measure.map_apply hm.measurable hs.measurableSet]
  have hsub : (fun y => p.coord.symm (y, p.height y)) ⁻¹' s ⊆ T := by
    intro y hy
    exact ⟨_, hy, by simp⟩
  apply lt_of_le_of_lt (measure_mono hsub)
  rw [withDensity_apply _ ht.measurableSet]
  apply lt_of_le_of_lt (lintegral_mono (fun y => ENNReal.ofReal_le_ofReal (p.fluxVector_bound y)))
  rw [setLIntegral_const]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ht.measure_lt_top

theorem graphArea_finite_on (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {U : Set X} (hu : U ⊆ p.region) : IsFiniteMeasure ((graphArea p).restrict U) := by
  apply isFiniteMeasure_restrict.mpr
  apply ne_of_lt
  apply lt_of_le_of_lt _ (graphArea_compact p hb.isCompact_closure)
  apply measure_mono_ae
  filter_upwards [graphArea_on_frontier p ho] with x hx
  exact fun h => frontier_subset_closure (hx (hu h))

theorem patch_agreement (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {U : Set X} (hu : IsOpen U) (hp : U ⊆ p.region) (hq : U ⊆ q.region) :
    (graphArea p).restrict U = (graphArea q).restrict U ∧
      graphNormal p =ᵐ[(graphArea p).restrict U] graphNormal q := by
  let := graphArea_finite_on p ho hb hp
  let := graphArea_finite_on q ho hb hq
  apply LeanSolid.Math.oriented_measure_unique hu (ae_restrict_mem hu.measurableSet)
    (ae_restrict_mem hu.measurableSet) (graphNormal_measurable p) (graphNormal_measurable q)
    (fun _ => p.unitNormal_norm _) (fun _ => q.unitNormal_norm _)
  intro f hf hc hs v
  have h (r : LeanSolid.Math.LipschitzPatch Ω) (hr : U ⊆ r.region) :
      ∫ x in U, ⟪graphNormal r x, v⟫ * f x ∂graphArea r =
        ∫ x in Ω, fderiv ℝ f x v := by
    rw [integral_patch_flux r ho (hf.of_le (by simp)) hc (hs.trans hr)]
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hz : f x = 0 := by
      by_contra hn
      exact hx (hs (subset_tsupport f hn))
    simp [hz]
  exact (h p hp).trans (h q hq).symm

end LeanSolid.PDEAtlas
