import Adapters.PDEAtlas.Chart
import LeanSolid.Math.StripMass

open MeasureTheory Set
noncomputable section
namespace LeanSolid.PDEAtlas
variable {n : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin n)
local notation "Y" => EuclideanSpace ℝ (Fin (n-1))

def stripChart (e : X ≃L[ℝ] (Y × ℝ)) (g : Y → ℝ) (hg : Continuous g) :
    Y × ℝ ≃ₜ X := (Homeomorph.graphShear g hg).trans e.symm.toHomeomorph

theorem stripChart_preserving (e : X ≃L[ℝ] (Y × ℝ)) (g : Y → ℝ) (hg : Continuous g) :
    MeasurePreserving (stripChart e g hg) ((chartBase e).prod volume) volume := by
  have hp : MeasurePreserving e volume ((chartBase e).prod volume) :=
    ⟨e.continuous.measurable, (chartBase_prod e).symm⟩
  exact (MeasurePreserving.symm e.toHomeomorph.toMeasurableEquiv hp).comp
    (Homeomorph.measurePreserving_graphShear g hg)

/-- The base can be any bounded subset of the displacement patch. The
height need only be continuous because differentiation is vertical. -/
theorem stripChart_mass (e : X ≃L[ℝ] (Y × ℝ)) {g : Y → ℝ} (hg : Continuous g)
    {B : Set Y} (hb : Bornology.IsBounded B) {L : ℝ} (hL : 0 ≤ L)
    {f : X → ℝ} (hf : ContDiff ℝ 1 f) :
    (∫ x in stripChart e g hg '' (B ×ˢ Ioc 0 L), f x ^ 2) ≤
      2 * L * (∫ y in B, f (e.symm (y,g y)) ^ 2 ∂chartBase e) +
      4 * L ^ 2 * ∫ x in stripChart e g hg '' (B ×ˢ Ioc 0 L),
        fderiv ℝ f x (e.symm (0,1)) ^ 2 := by
  let S := stripChart e g hg
  let u := fun (y : Y) (t : ℝ) => f (e.symm (y,t + g y))
  have hu (y : Y) : ContDiff ℝ 1 (u y) :=
    hf.comp (e.symm.contDiff.comp (contDiff_const.prodMk (contDiff_id.add contDiff_const)))
  have hd (y : Y) (t : ℝ) :
      deriv (u y) t = fderiv ℝ f (S (y,t)) (e.symm (0,1)) :=
    ((hf.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t
      (e.symm.hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_const t y).prodMk ((hasDerivAt_id t).add_const (g y))))).deriv
  have hi {a : X → ℝ} (ha : Continuous a) :
      Integrable (fun z => a (S z) ^ 2)
        (((chartBase e).restrict B).prod (volume.restrict (Ioc 0 L))) := by
    rw [Measure.prod_restrict]
    exact ((((ha.comp S.continuous).pow 2).continuousOn.integrableOn_compact
      (hb.isCompact_closure.prod isCompact_Icc))).mono_set
        (prod_mono subset_closure Ioc_subset_Icc_self)
  have h0 : Integrable (fun y => u y 0 ^ 2) ((chartBase e).restrict B) := by
    have hc : Continuous (fun y => u y 0) :=
      (hf.continuous.comp S.continuous).comp (continuous_id.prodMk continuous_const)
    exact ((hc.pow 2).continuousOn.integrableOn_compact hb.isCompact_closure).mono_set subset_closure
  have hd' : Integrable (fun z : Y × ℝ => deriv (u z.1) z.2 ^ 2)
      (((chartBase e).restrict B).prod (volume.restrict (Ioc 0 L))) := by
    simp_rw [hd]
    exact hi ((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  have h := LeanSolid.Math.strip_mass_prod hL u hu h0 (hi hf.continuous) hd'
  simp only [hd, Measure.prod_restrict] at h
  have hp := (stripChart_preserving e g hg).setIntegral_image_emb (E := ℝ) S.measurableEmbedding
  rw [hp, hp]
  simp only [u, zero_add, Prod.mk.eta] at h
  exact h

end LeanSolid.PDEAtlas
