import Adapters.PDEAtlas.Glue
import PDE.DistributionTheory.TestFunction.CompactCutoff

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology
namespace LeanSolid.PDEAtlas

variable {n : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin n)

/-- Localize an additive identity on a compact set by removing one patch
at a time. The original function need not have compact support. -/
theorem localize_identity {K : Set X} (hk : IsCompact K)
    (P : (X → ℝ) → Prop)
    (hzero : ∀ f, ContDiff ℝ 1 f → (∀ x ∈ K, x ∉ tsupport f) → P f)
    (hadd : ∀ f g, ContDiff ℝ 1 f → ContDiff ℝ 1 g → P f → P g → P (f + g))
    (hl : ∀ x ∈ K, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      ∀ f, ContDiff ℝ 1 f → HasCompactSupport f → tsupport f ⊆ U → P f)
    (f : X → ℝ) (hf : ContDiff ℝ 1 f) : P f := by
  classical
  choose U ho hx ht using (fun x : K => hl x x.property)
  obtain ⟨s, hs⟩ := hk.elim_finite_subcover U ho (fun x h => mem_iUnion.mpr ⟨⟨x,h⟩, hx _⟩)
  suffices aux : ∀ t : Finset K, ∀ g : X → ℝ, ContDiff ℝ 1 g →
      K ∩ tsupport g ⊆ ⋃ i ∈ t, U i → P g from
    aux s f hf (inter_subset_left.trans hs)
  intro t
  induction t using Finset.induction_on with
  | empty =>
    intro g hg h
    apply hzero g hg
    intro x hK hg'
    simpa using h (show x ∈ K ∩ tsupport g from ⟨hK,hg'⟩)
  | @insert i t _ ih =>
    intro g hg h
    let V := ⋃ j ∈ t, U j
    have hv : IsOpen V := isOpen_biUnion fun j _ => ho j
    have hc := (hk.inter_right (isClosed_tsupport g)).diff hv
    have hsub : (K ∩ tsupport g) \ V ⊆ U i := by
      intro x hx'
      have hu := h hx'.1
      rw [Finset.set_biUnion_insert] at hu
      exact hu.resolve_right hx'.2
    obtain ⟨ψ, hψ, _, he, _⟩ :=
      TestFunction.exists_eq_one_on_compact_finiteDimensional (ho i) hc hsub
    let a := ψ.toFun * g
    have ha : ContDiff ℝ 1 a := (ψ.contDiff.of_le (by simp)).mul hg
    have hpa : P a := ht i a ha ψ.hasCompactSupport.mul_right
      (tsupport_mul_subset_left.trans hψ)
    have hb : P (g - a) := by
      apply ih _ (hg.sub ha)
      rintro x ⟨hxK,hxg⟩
      by_contra hn
      have hx' : x ∈ tsupport g := by
        refine closure_mono (s := Function.support (g - a)) ?_ hxg
        intro y hy hy'
        exact hy (by simp [a, hy'])
      apply mem_closure_iff_frequently.mp hxg
      filter_upwards [he x ⟨⟨hxK, hx'⟩, hn⟩] with y hy
      change ψ y = 1 at hy
      simp [Function.mem_support, a, hy]
    simpa using hadd (g - a) a (hg.sub ha) ha hb hpa

theorem global_flux {Ω : Set X} (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {μ : Measure X} [IsFiniteMeasure μ] {N : X → X} (hm : Measurable N)
    (hs : ∀ᵐ x ∂μ, x ∈ frontier Ω ∧ ‖N x‖ = 1)
    (hl : ∀ x ∈ frontier Ω, ∃ p : LeanSolid.Math.LipschitzPatch Ω, x ∈ p.region ∧
      μ.restrict p.region = (graphArea p).restrict p.region ∧
      N =ᵐ[μ.restrict p.region] graphNormal p)
    {f : X → ℝ} (hf : ContDiff ℝ 1 f) (v : X) :
    ∫ x in Ω, fderiv ℝ f x v = ∫ x, ⟪N x, v⟫ * f x ∂μ := by
  have hi (g : X → ℝ) (hg : ContDiff ℝ 1 g) :
      IntegrableOn (fun x => fderiv ℝ g x v) Ω :=
    (((hg.continuous_fderiv one_ne_zero).clm_apply continuous_const).continuousOn.integrableOn_compact
      hb.isCompact_closure).mono_set subset_closure
  have hj (g : X → ℝ) (hg : ContDiff ℝ 1 g) :
      Integrable (fun x => ⟪N x, v⟫ * g x) μ := by
    obtain ⟨C,hC⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hg.continuous.continuousOn
    apply (integrable_const (‖v‖ * C)).mono'
    · exact (((show Continuous (fun z => ⟪z, v⟫) from continuous_id.inner continuous_const).measurable.comp
        hm).mul hg.continuous.measurable).aestronglyMeasurable
    filter_upwards [hs] with x hx
    rw [norm_mul]
    exact mul_le_mul (by simpa [hx.2] using norm_inner_le_norm (𝕜 := ℝ) (N x) v)
      (hC x (frontier_subset_closure hx.1)) (norm_nonneg _) (norm_nonneg _)
  apply localize_identity hb.isCompact_closure (fun g =>
    (∫ x in Ω, fderiv ℝ g x v) = ∫ x, ⟪N x, v⟫ * g x ∂μ) _ _ _ f hf
  · intro g _ hz
    have h : ∀ᵐ x ∂μ, g x = 0 := by
      filter_upwards [hs] with x hx
      exact image_eq_zero_of_notMem_tsupport (hz x (frontier_subset_closure hx.1))
    rw [show (∫ x in Ω, fderiv ℝ g x v) = 0 from setIntegral_eq_zero_of_forall_eq_zero
      (fun x hx => by simp [fderiv_of_notMem_tsupport ℝ (hz x (subset_closure hx))])]
    symm
    exact integral_eq_zero_of_ae (h.mono fun x hx => by simp [hx])
  · intro g k hg hk eg ek
    simp only [fderiv_add (hg.differentiable one_ne_zero _) (hk.differentiable one_ne_zero _),
      add_apply, Pi.add_apply, mul_add]
    rw [integral_add (hi g hg) (hi k hk), integral_add (hj g hg) (hj k hk), eg, ek]
  · intro x hx
    by_cases hxΩ : x ∈ Ω
    · refine ⟨Ω, ho, hxΩ, ?_⟩
      intro g hg hc ht
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by
        simp [fderiv_of_notMem_tsupport ℝ (show y ∉ tsupport g from fun h => hy (ht h))]),
        PDE.integral_fderiv_eq_zero_of_hasCompactSupport hg hc]
      symm
      apply integral_eq_zero_of_ae
      filter_upwards [hs] with y hy
      have hn : y ∉ Ω := by simpa [frontier, ho.interior_eq] using hy.1.2
      simp [image_eq_zero_of_notMem_tsupport (show y ∉ tsupport g from fun h => hn (ht h))]
    obtain ⟨p, hp, he, hn⟩ := hl x ⟨hx, by rwa [ho.interior_eq]⟩
    refine ⟨p.region, p.isOpen, hp, ?_⟩
    intro g hg hc ht
    rw [integral_patch_flux p ho hg hc ht]
    have restrict (ν : Measure X) (M : X → X) :
        (∫ y in p.region, ⟪M y, v⟫ * g y ∂ν) = ∫ y, ⟪M y, v⟫ * g y ∂ν := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro y hy
      simp [image_eq_zero_of_notMem_tsupport (show y ∉ tsupport g from fun h => hy (ht h))]
    rw [← restrict (graphArea p) (graphNormal p), ← restrict μ N, ← he]
    exact integral_congr_ae (hn.mono fun y hy => by simp only [hy])

/-- Global directional Gauss–Green for bounded open Lipschitz bodies.
The surface and normal work simultaneously for all C¹ tests and directions. -/
theorem lipschitz_gauss_green {Ω : Set X} (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : LeanSolid.Math.HasLipschitzGraphBoundary Ω) :
    ∃ (μ : Measure X) (N : X → X), IsFiniteMeasure μ ∧ Measurable N ∧
      (∀ᵐ x ∂μ, x ∈ frontier Ω ∧ ‖N x‖ = 1) ∧
      ∀ f : X → ℝ, ContDiff ℝ 1 f → ∀ v : X,
        (∫ x in Ω, fderiv ℝ f x v) = ∫ x, ⟪N x, v⟫ * f x ∂μ := by
  obtain ⟨μ,N,hi,hm,hs,hl⟩ := lipschitz_surface ho hb hg
  exact ⟨μ,N,hi,hm,hs,fun _ hf => global_flux ho hb hm hs hl hf⟩

end LeanSolid.PDEAtlas
