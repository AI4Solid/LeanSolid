module

public import LeanSolid.Elastostatics.Eshelby.WeakInterface
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving

/-! # Continuity of the Kelvin displacement across arbitrary bounded inclusions -/

@[expose] public section
namespace LeanSolid.Elastostatics.Eshelby
open LeanSolid.Math MeasureTheory Filter Metric
open scoped Topology
local notation "E" => EuclideanSpace ℝ (Fin 3)

private theorem continuous_integral_translate {f : E → ℝ} (hf : Integrable f)
    (s : Set E) : Continuous (fun x : E => ∫ y in s, f (x - y)) := by
  let g : C(E, C(E, E)) :=
    ContinuousMap.curry (⟨fun p : E × E => p.1 - p.2, by fun_prop⟩ : C(E × E, E))
  have hg (x : E) : MeasurePreserving (g x) volume volume :=
    volume.measurePreserving_sub_left x
  have hc := (continuous_const (X := E) (y := hf.toL1 f)).compMeasurePreservingLp
    g.continuous hg (by simp)
  refine ((continuous_setIntegral s).comp hc).congr fun x => ?_
  apply integral_congr_ae
  exact ae_restrict_of_ae ((Lp.coeFn_compMeasurePreserving (hf.toL1 f) (hg x)).trans
    ((hg x).quasiMeasurePreserving.ae_eq_comp hf.coeFn_toL1))

/-- Local integrability is enough on a bounded source. For nearby observers
the translated kernels only sample one compact set. -/
theorem continuous_region_integral_sub {f : E → ℝ} (hf : LocallyIntegrable f volume)
    {s : Set E} (hs : Bornology.IsBounded s) :
    Continuous (fun x : E => ∫ y in s, f (x - y)) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  let K := (fun p : E × E => p.1 - p.2) '' (closedBall x 1 ×ˢ closure s)
  have hk : IsCompact K := ((isCompact_closedBall x 1).prod
    (isCompact_of_isClosed_isBounded isClosed_closure hs.closure)).image
      (continuous_fst.sub continuous_snd)
  have hi := (integrable_indicator_iff hk.measurableSet).mpr (hf.integrableOn_isCompact hk)
  apply (continuous_integral_translate hi s).continuousAt.congr_of_eventuallyEq
  filter_upwards [closedBall_mem_nhds x zero_lt_one] with z hz
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) (s := closure s) isClosed_closure.measurableSet
    |>.filter_mono (ae_mono (Measure.restrict_mono subset_closure le_rfl))] with y hy
  simp only [Set.indicator_of_mem (show z - y ∈ K from ⟨(z,y), ⟨hz, hy⟩, rfl⟩)]

theorem continuous_kelvinVolumeDisplacement {s : Set E} (hs : Bornology.IsBounded s)
    (lam mu : ℝ) (τ : Tensor 3) (j : Fin 3) :
    Continuous (fun x => kelvinVolumeDisplacement s lam mu τ x j) := by
  apply Continuous.neg
  refine continuous_region_integral_sub (f := fun z => ∑ k, ∑ l, τ k l * kelvinPartial lam mu z j k l) ?_ hs
  exact locallyIntegrable_finsetSum _ fun k _ => locallyIntegrable_finsetSum _ fun l _ =>
    LocallyIntegrable.continuous_smul (continuous_const (y := τ k l))
      (locallyIntegrable_kelvinPartial lam mu j k l)

theorem continuous_kelvinRegionField {s : Set (Vector 3)} (hs : Bornology.IsBounded s)
    (lam mu : ℝ) (ε : Tensor 3) : Continuous (kelvinRegionField s lam mu ε) := by
  have hb : Bornology.IsBounded (Sobolev.Domain.coordinates ⁻¹' s) := by
    rw [← ContinuousLinearEquiv.image_symm_eq_preimage]
    exact ((isCompact_of_isClosed_isBounded isClosed_closure hs.closure).image
      Sobolev.Domain.coordinates.symm.continuous).isBounded.subset (Set.image_mono subset_closure)
  exact continuous_pi fun j =>
    (continuous_kelvinVolumeDisplacement hb lam mu (LinearElasticity.stress lam mu ε) j).comp
      Sobolev.Domain.coordinates.symm.continuous

/-- The weak displacement has exactly one continuous representative, including
on the interface, and its values there are fixed by the Kelvin integral. -/
theorem fourierRegion_unique_continuous {s : Set (Vector 3)} (hs : MeasurableSet s)
    (hb : Bornology.IsBounded s) (hf : volume s ≠ ⊤) (lam mu : ℝ)
    (ε : Tensor 3) (hm : mu ≠ 0) (hl : lam + 2 * mu ≠ 0) :
    let U : Sobolev.G 3 := fourierRegionEigenstrainDisplacement hs hf lam mu ε hm hl
    ∀ u : Vector 3 → Vector 3, (Continuous u ∧
      ∀ j, (fun x => u x j) =ᵐ[volume] ⇑(U.ofLp.1 j)) ↔ u = kelvinRegionField s lam mu ε := by
  intro U u
  have hk (j : Fin 3) : (fun x => kelvinRegionField s lam mu ε x j) =ᵐ[volume]
      ⇑(U.ofLp.1 j) := by
    simp only [kelvinRegionField, Sobolev.Domain.coordinates_symm_apply]
    exact (PiLp.volume_preserving_toLp (Fin 3)).quasiMeasurePreserving.ae_eq_comp
        (kelvinVolume_ae_eq_fourierRegion hs hf lam mu ε hm hl j)
  have hc := continuous_kelvinRegionField hb lam mu ε
  constructor
  · rintro ⟨hu, ha⟩
    funext x j
    exact congrFun (Measure.eq_of_ae_eq ((ha j).trans (hk j).symm)
      ((continuous_apply j).comp hu) ((continuous_apply j).comp hc)) x
  · rintro rfl
    exact ⟨hc, hk⟩

end LeanSolid.Elastostatics.Eshelby
