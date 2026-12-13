import Adapters.PDEAtlas.StripChart
import Adapters.PDEAtlas.GraphEnergy

open MeasureTheory Set LeanSolid.Elastostatics.Sobolev.Domain
open scoped RealInnerProductSpace
noncomputable section
namespace LeanSolid.PDEAtlas
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} (p : LeanSolid.Math.LipschitzPatch Ω)
local notation "X" => EuclideanSpace ℝ (Fin n)
local notation "Y" => EuclideanSpace ℝ (Fin (n-1))

def stripFoot (y : Y) : X := p.coord.symm (y,p.height y)

theorem stripFoot_continuous : Continuous (stripFoot p) :=
  p.coord.symm.continuous.comp (continuous_id.prodMk p.lip.continuous)

theorem stripFoot_injective : Function.Injective (stripFoot p) := by
  intro a b he
  exact congrArg Prod.fst (p.coord.symm.injective he)

theorem flux_lower (y : Y) :
    1 ≤ ‖p.coord.symm (0,-1)‖ * ‖p.fluxVector y‖ := by
  let v := p.coord.symm (0,-1)
  have h := p.flux_factor y v
  rw [p.conormal_apply, show p.coord v = (0,-1) from p.coord.apply_symm_apply _,
    map_zero, zero_sub, neg_neg] at h
  have le := real_inner_le_norm (p.unitNormal y) v
  rw [p.unitNormal_norm,one_mul] at le
  rw [mul_comm]
  refine h.symm.trans_le ?_
  exact mul_le_mul_of_nonneg_left le (norm_nonneg _)

/-- Control horizontal base mass by the true surface integral on the
corresponding graph subset, allowing non-isometric chart coordinates. -/
theorem base_mass_le_surface {μ : Measure X}
    (hl : μ.restrict p.region = (graphArea p).restrict p.region)
    {B : Set Y} (hb : IsCompact B) (hr : stripFoot p '' B ⊆ p.region)
    {f : X → ℝ} (hf : Continuous f) :
    (∫ y in B, f (stripFoot p y)^2 ∂chartBase p.coord) ≤
      ‖p.coord.symm (0,-1)‖ * ∫ x in stripFoot p '' B, f x ^ 2 ∂μ := by
  let G := stripFoot p '' B
  have hm : MeasurableSet G := (hb.image (stripFoot_continuous p)).measurableSet
  have he : μ.restrict G = (graphArea p).restrict G := by
    have h := congrArg (fun ν : Measure X => ν.restrict G) hl
    simpa only [Measure.restrict_restrict hm, inter_eq_left.mpr (show G ⊆ p.region from hr)] using h
  let g := fun y => ‖p.fluxVector y‖ * f (stripFoot p y)^2
  have eq : (∫ x in G, f x ^ 2 ∂μ) = ∫ y in B, g y ∂chartBase p.coord := by
    rw [he, ← integral_indicator hm, integral_graphArea p
      ((hf.measurable.pow_const 2).indicator hm), ← integral_indicator hb.measurableSet]
    apply integral_congr_ae
    filter_upwards with y
    change ‖p.fluxVector y‖ * G.indicator (fun x => f x ^ 2) (stripFoot p y) =
      B.indicator g y
    by_cases hy : y ∈ B
    · rw [indicator_of_mem (mem_image_of_mem _ hy), indicator_of_mem hy]
    have hn : stripFoot p y ∉ G := fun ⟨a,ha,ha'⟩ => hy (stripFoot_injective p ha' ▸ ha)
    rw [indicator_of_notMem hn, indicator_of_notMem hy, mul_zero]
  have hi : IntegrableOn g B (chartBase p.coord) := by
    have hc : Continuous (fun y => f (stripFoot p y)^2) :=
      (hf.comp (stripFoot_continuous p)).pow 2
    apply ((hc.continuousOn.integrableOn_compact hb (μ := chartBase p.coord)).const_mul
      (((p.bound : ℝ) + 1) * ‖p.coord.toContinuousLinearMap‖)).mono'
      (p.measurable_fluxVector.norm.mul hc.measurable).aestronglyMeasurable
    filter_upwards with y
    rw [Real.norm_eq_abs, Pi.mul_apply, abs_of_nonneg (mul_nonneg (norm_nonneg _) (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_right (p.fluxVector_bound y) (sq_nonneg _)
  rw [eq, ← integral_const_mul]
  apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _) (hi.const_mul _)
  filter_upwards with y
  change _ ≤ _ * (‖p.fluxVector y‖ * f (stripFoot p y)^2)
  rw [← mul_assoc]
  exact le_mul_of_one_le_left (sq_nonneg _) (flux_lower p y)

def patchStrip (B : Set Y) (t : ℝ) : Set X :=
  stripChart p.coord p.height p.lip.continuous '' (B ×ˢ Ioc 0 t)

/-- A small surface trace on the supported graph gives quadratic mass
in the adjacent strip, uniformly over all displacement components. -/
theorem patchStrip_bound {μ : Measure X}
    (hl : μ.restrict p.region = (graphArea p).restrict p.region)
    {B : Set Y} (hb : IsCompact B) (hr : stripFoot p '' B ⊆ p.region)
    (hΩ : Bornology.IsBounded Ω) (b : Bornology.IsBounded (coordinates '' Ω))
    (R : ℝ) {L : ℝ} (hL : 0 ≤ L) :
    ∃ A : ℝ, ∀ r : ℝ, 0 < r → patchStrip p B (L*r) ⊆ Ω →
      ∀ w : smoothFields n, ‖smoothGraph b w‖ ≤ R → ∀ i,
      (∫ x in stripFoot p '' B, (w.val i (coordinates x))^2 ∂μ) ≤ r →
      (∫ x in patchStrip p B (L*r), (w.val i (coordinates x))^2) ≤ A*r^2 := by
  let v := p.coord.symm (0,1)
  choose E hE hbound using fun i => graph_energy Ω b hΩ i v
  obtain ⟨M,hM⟩ := (finite_range E).bddAbove
  refine ⟨2*L*‖p.coord.symm (0,-1)‖ + 4*L^2*(M*R^2),?_⟩
  intro r hrs hsub w hw i htrace
  let f := w.val i ∘ coordinates
  have hf : ContDiff ℝ 1 f := ((w.property i).of_le (by simp)).comp coordinates.contDiff
  have ht := (base_mass_le_surface p hl hb hr hf.continuous).trans
    (mul_le_mul_of_nonneg_left htrace (norm_nonneg _))
  let g := fun x => (fderiv ℝ f x v)^2
  have hg : Continuous g :=
    ((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const).pow 2
  have hi : IntegrableOn g Ω :=
    (hg.continuousOn.integrableOn_compact hΩ.isCompact_closure).mono_set subset_closure
  have hi' : IntegrableOn (fun x => f x ^ 2) Ω :=
    ((hf.continuous.pow 2).continuousOn.integrableOn_compact hΩ.isCompact_closure).mono_set
      subset_closure
  have hg' : (∫ x in patchStrip p B (L*r), g x) ≤ M*R^2 := by
    refine (setIntegral_mono_set hi (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      (Filter.Eventually.of_forall hsub)).trans ?_
    have he := hbound i w
    rw [integral_add hi' hi] at he
    exact (le_add_of_nonneg_left (integral_nonneg fun _ => sq_nonneg _)).trans
      (he.trans (mul_le_mul (hM (mem_range_self i)) (pow_le_pow_left₀ (norm_nonneg _) hw 2)
        (sq_nonneg _) ((hE i).trans (hM (mem_range_self i)))))
  refine (stripChart_mass p.coord p.lip.continuous hb.isBounded (mul_nonneg hL hrs.le) hf).trans ?_
  refine (add_le_add (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 2*(L*r)))
    (mul_le_mul_of_nonneg_left hg' (by positivity : 0 ≤ 4*(L*r)^2))).trans_eq ?_
  ring

end LeanSolid.PDEAtlas
