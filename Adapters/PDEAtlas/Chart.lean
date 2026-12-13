import Adapters.PDEAtlas.Lipschitz
import LeanSolid.Math.LipschitzGraph
import Mathlib.MeasureTheory.Measure.Haar.Unique

open MeasureTheory Measure Set
noncomputable section
namespace LeanSolid.PDEAtlas

variable {n : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin n)
local notation "Y" => EuclideanSpace ℝ (Fin (n - 1))

/-- The linear chart's volume factor is absorbed into its base Haar measure. -/
def chartBase (e : X ≃L[ℝ] (Y × ℝ)) : Measure Y :=
  addHaarScalarFactor (volume.map e) ((volume : Measure Y).prod (volume : Measure ℝ)) • volume

instance chartBase_haar (e : X ≃L[ℝ] (Y × ℝ)) : IsAddHaarMeasure (chartBase e) := by
  unfold chartBase
  apply IsAddHaarMeasure.nnreal_smul
  exact (addHaarScalarFactor_pos_of_isAddHaarMeasure _ _).ne'

theorem chartBase_prod (e : X ≃L[ℝ] (Y × ℝ)) :
    (chartBase e).prod (volume : Measure ℝ) = volume.map e := by
  unfold chartBase
  rw [Measure.prod_smul_left]
  exact (isAddLeftInvariant_eq_smul _ _).symm

theorem integral_chart_lipschitz (e : X ≃L[ℝ] (Y × ℝ)) {g : Y → ℝ}
    {K : NNReal} (hg : LipschitzWith K g) {f : X → ℝ} (hf : ContDiff ℝ 1 f)
    (hc : HasCompactSupport f) (v : X) :
    ∫ x in {x | g (e x).1 < (e x).2}, fderiv ℝ f x v =
      ∫ y, (fderiv ℝ g y (e v).1 - (e v).2) * f (e.symm (y, g y)) ∂chartBase e := by
  let U : Set (Y × ℝ) := {z | g z.1 < z.2}
  have hp : MeasurePreserving e volume ((chartBase e).prod volume) :=
    ⟨e.continuous.measurable, (chartBase_prod e).symm⟩
  have h := integral_epigraph_lipschitz (μ := chartBase e) hg (hf.comp e.symm.contDiff)
    (hc.comp_isClosedEmbedding e.symm.toHomeomorph.isClosedEmbedding) (e v).1 (e v).2
  rw [Prod.mk.eta] at h
  have he := hp.setIntegral_preimage_emb e.toHomeomorph.measurableEmbedding
    (fun z => fderiv ℝ (f ∘ e.symm) z (e v)) U
  refine Eq.trans ?_ (he.trans h)
  apply setIntegral_congr_fun (isOpen_lt (hg.continuous.comp e.continuous.fst)
    e.continuous.snd).measurableSet
  intro x _
  dsimp only
  rw [fderiv_comp _ (hf.differentiable one_ne_zero _) e.symm.differentiableAt]
  rw [e.symm.hasFDerivAt.fderiv]
  simp

/-- Patch formula on the body itself. Only the support of the test needs
to see the chart's epigraph. -/
theorem integral_local_chart {Ω : Set X} (ho : IsOpen Ω)
    (e : X ≃L[ℝ] (Y × ℝ)) {g : Y → ℝ} {K : NNReal} (hg : LipschitzWith K g)
    {f : X → ℝ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (hl : ∀ x ∈ tsupport f, x ∈ Ω ↔ g (e x).1 < (e x).2) (v : X) :
    ∫ x in Ω, fderiv ℝ f x v =
      ∫ y, (fderiv ℝ g y (e v).1 - (e v).2) * f (e.symm (y, g y)) ∂chartBase e := by
  rw [← integral_chart_lipschitz e hg hf hc v, ← integral_indicator ho.measurableSet,
    ← integral_indicator (show MeasurableSet {x | g (e x).1 < (e x).2} from (isOpen_lt (hg.continuous.comp e.continuous.fst)
      e.continuous.snd).measurableSet)]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ tsupport f
  · simp [Set.indicator, hl x hx]
  · simp [Set.indicator, fderiv_of_notMem_tsupport ℝ hx]

theorem integral_local_trace_sq {Ω : Set X} (ho : IsOpen Ω)
    (e : X ≃L[ℝ] (Y × ℝ)) {g : Y → ℝ} {K : NNReal} (hg : LipschitzWith K g)
    {f : X → ℝ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (hl : ∀ x ∈ tsupport f, x ∈ Ω ↔ g (e x).1 < (e x).2) :
    (∫ y, f (e.symm (y, g y)) ^ 2 ∂chartBase e) ≤
      ∫ x in Ω, f x ^ 2 + (fderiv ℝ f x (e.symm (0, -1))) ^ 2 := by
  let v := e.symm (0, -1)
  have hl' : ∀ x ∈ tsupport (fun x => f x * f x), x ∈ Ω ↔ g (e x).1 < (e x).2 := by
    intro x hx
    apply hl
    refine closure_mono (s := Function.support (fun y => f y * f y)) ?_ hx
    intro y hy
    exact fun h => hy (by simp [h])
  have h := integral_local_chart ho e hg (hf.mul hf) hc.mul_left hl' v
  simp only [v, e.apply_symm_apply, map_zero, zero_sub, neg_neg, one_mul] at h
  simp only [sq]
  rw [← h]
  have hd := (hf.continuous_fderiv one_ne_zero).clm_apply (continuous_const (y := v))
  have hdc := hc.fderiv_apply ℝ v
  apply integral_mono
  · exact (((hf.mul hf).continuous_fderiv one_ne_zero).clm_apply
      continuous_const).integrable_of_hasCompactSupport
        ((show HasCompactSupport (fun x => f x * f x) from hc.mul_left).fderiv_apply ℝ _)
  · exact ((hf.continuous.mul hf.continuous).add (hd.mul hd)).integrable_of_hasCompactSupport
      (hc.mul_left.add hdc.mul_left)
  intro x
  have d := (hf.differentiable one_ne_zero x).hasFDerivAt
  change fderiv ℝ (f * f) x v ≤ f x * f x + fderiv ℝ f x v * fderiv ℝ f x v
  rw [(d.mul d).fderiv]
  simp [smul_eq_mul]
  nlinarith [sq_nonneg (f x - fderiv ℝ f x v)]

end LeanSolid.PDEAtlas
