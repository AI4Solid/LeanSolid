module

public import LeanSolid.Elastostatics.Sobolev.RectangleDomain
import LeanSolid.Math.Calculus.Mollifier
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Tactic.Positivity

/-! # Smooth approximation with the rectangular bottom condition -/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter ContinuousLinearMap
open scoped ContDiff Convolution ENNReal Topology

namespace LeanSolid.Elastostatics.Rectangle

private theorem exists_smooth_c1_approximation {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 1 f) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : ℝ × ℝ → ℝ, ContDiff ℝ ∞ g ∧
      ∀ x ∈ K, ‖g x - f x‖ ≤ ε ∧ ‖fderiv ℝ g x - fderiv ℝ f x‖ ≤ ε := by
  obtain ⟨R, hR, hKR⟩ := hK.isBounded.subset_ball_lt 0 (0 : ℝ × ℝ)
  let χ : ContDiffBump (0 : ℝ × ℝ) := ⟨R, R + 1, hR, by linarith⟩
  let F : ℝ × ℝ → ℝ := fun x => χ x * f x
  have hF : ContDiff ℝ 1 F := χ.contDiff.mul hf
  have hFc : HasCompactSupport F := χ.hasCompactSupport.mul_right
  have hcD := hF.continuous_fderiv one_ne_zero
  obtain ⟨δ₀, hd₀, h₀⟩ := Metric.uniformContinuous_iff.mp
    (hFc.uniformContinuous_of_continuous hF.continuous) ε hε
  obtain ⟨δ₁, hd₁, h₁⟩ := Metric.uniformContinuous_iff.mp
    ((hFc.fderiv ℝ).uniformContinuous_of_continuous hcD) ε hε
  let r := min δ₀ δ₁
  have hr : 0 < r := lt_min hd₀ hd₁
  let φ : ContDiffBump (0 : ℝ × ℝ) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  let m : Measure (ℝ × ℝ) := (volume : Measure ℝ).prod volume
  let g := φ.normed m ⋆[lsmul ℝ ℝ, m] F
  have hg : ContDiff ℝ ∞ g :=
    φ.hasCompactSupport_normed.contDiff_convolution_left _ φ.contDiff_normed
      hF.continuous.locallyIntegrable
  refine ⟨g, hg, ?_⟩
  intro x hx
  have he : F =ᶠ[𝓝 x] f := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (hKR hx)] with y hy
    change χ y * f y = f y
    rw [χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy), one_mul]
  have hv := φ.dist_normed_convolution_le (μ := m)
    (x₀ := x) hF.continuous.aestronglyMeasurable
    (fun y hy => (h₀ (hy.trans_le (min_le_left δ₀ δ₁))).le)
  have hd := φ.dist_normed_convolution_le (μ := m)
    (x₀ := x) hcD.aestronglyMeasurable
    (fun y hy => (h₁ (hy.trans_le (min_le_right δ₀ δ₁))).le)
  constructor
  · rw [← he.eq_of_nhds]
    simpa only [g, dist_eq_norm] using hv
  · rw [← he.fderiv_eq, show fderiv ℝ g x = _ from
      LeanSolid.Math.fderiv_normed_convolution hF hFc φ x]
    simpa only [dist_eq_norm] using hd

private theorem bottom_tangential_zero {a b : ℝ} (hab : a < b) (f : smoothFixed a b)
    {x : ℝ} (hx : x ∈ Icc a b) :
    fderiv ℝ f.val (x, 0) (1, 0) = 0 := by
  have hpath : HasDerivAt (fun t : ℝ => (t, (0 : ℝ))) (1, 0) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x (0 : ℝ))
  have hf := (f.property.1.differentiable one_ne_zero (x, 0)).hasFDerivAt
  have hd : HasDerivWithinAt (fun t : ℝ => f.val (t, 0))
      (fderiv ℝ f.val (x, 0) (1, 0)) (Icc a b) x :=
    (hf.comp_hasDerivAt x hpath).hasDerivWithinAt
  have hz : HasDerivWithinAt (fun _ : ℝ => (0 : ℝ)) 0 (Icc a b) x :=
    (hasDerivAt_const x (0 : ℝ)).hasDerivWithinAt
  have hz' := hz.congr (fun y hy => f.property.2 y hy) (f.property.2 x hx)
  have huniq := uniqueDiffOn_Icc hab x hx
  exact (hd.derivWithin huniq).symm.trans (hz'.derivWithin huniq)

private theorem exists_smooth_fixed_c1_approximation {a b L : ℝ} (hab : a < b)
    (f : smoothFixed a b) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : smoothFixed a b, ContDiff ℝ ∞ g.val ∧ ∀ p ∈ Icc a b ×ˢ Ioc 0 L,
      ‖g.val p - f.val p‖ ≤ 2 * ε ∧
      ‖fderiv ℝ g.val p (1, 0) - fderiv ℝ f.val p (1, 0)‖ ≤ 2 * ε ∧
      ‖fderiv ℝ g.val p (0, 1) - fderiv ℝ f.val p (0, 1)‖ ≤ 2 * ε := by
  let K := (Icc a b ×ˢ Icc 0 L) ∪ (Icc a b ×ˢ ({0} : Set ℝ))
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).union
    (isCompact_Icc.prod isCompact_singleton)
  obtain ⟨g, hg, hclose⟩ := exists_smooth_c1_approximation hK f.property.1 hε
  let bottom : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (0 : ℝ × ℝ →L[ℝ] ℝ)
  have hb (p : ℝ × ℝ) : bottom p = (p.1, 0) := rfl
  let G : ℝ × ℝ → ℝ := fun p => g p - g (bottom p)
  have hG : ContDiff ℝ ∞ G := hg.sub (hg.comp bottom.contDiff)
  refine ⟨⟨G, hG.of_le (by simp), ?_⟩, hG, ?_⟩
  · intro x _
    simp [G, hb]
  intro p hp
  have hpK : p ∈ K := Or.inl ⟨hp.1, Ioc_subset_Icc_self hp.2⟩
  have hbK : bottom p ∈ K := Or.inr ⟨hp.1, Set.mem_singleton _⟩
  have hbottom : f.val (bottom p) = 0 := f.property.2 p.1 hp.1
  have hd (v : ℝ × ℝ) : fderiv ℝ G p v =
      fderiv ℝ g p v - fderiv ℝ g (bottom p) (bottom v) := by
    have hgd (p' : ℝ × ℝ) := (hg.differentiable (by simp) p').hasFDerivAt
    exact congrArg (fun A : ℝ × ℝ →L[ℝ] ℝ => A v)
      ((hgd p).sub ((hgd (bottom p)).comp p bottom.hasFDerivAt)).fderiv
  have happly (q : ℝ × ℝ) (hq : q ∈ K) (v : ℝ × ℝ) (hv : ‖v‖ ≤ 1) :
      ‖fderiv ℝ g q v - fderiv ℝ f.val q v‖ ≤ ε := by
    calc
      _ = ‖(fderiv ℝ g q - fderiv ℝ f.val q) v‖ := rfl
      _ ≤ ‖fderiv ℝ g q - fderiv ℝ f.val q‖ * ‖v‖ := le_opNorm _ _
      _ ≤ ε * 1 := mul_le_mul (hclose q hq).2 hv (norm_nonneg _) hε.le
      _ = ε := mul_one _
  refine ⟨?_, ?_, ?_⟩
  · change ‖G p - f.val p‖ ≤ _
    have h := (hclose (bottom p) hbK).1
    rw [hbottom, sub_zero] at h
    calc
      ‖G p - f.val p‖ = ‖(g p - f.val p) - g (bottom p)‖ := by
        congr 1
        dsimp [G]
        ring
      _ ≤ ‖g p - f.val p‖ + ‖g (bottom p)‖ := norm_sub_le _ _
      _ ≤ 2 * ε := by linarith [(hclose p hpK).1]
  · change ‖fderiv ℝ G p (1, 0) - fderiv ℝ f.val p (1, 0)‖ ≤ _
    have ht := happly (bottom p) hbK (1, 0) (by simp)
    rw [show fderiv ℝ f.val (bottom p) (1, 0) = 0 from
      bottom_tangential_zero hab f hp.1, sub_zero] at ht
    rw [hd, show bottom (1, 0) = (1, 0) from rfl]
    calc
      _ = ‖(fderiv ℝ g p (1, 0) - fderiv ℝ f.val p (1, 0)) -
          fderiv ℝ g (bottom p) (1, 0)‖ := by congr 1; ring
      _ ≤ ‖fderiv ℝ g p (1, 0) - fderiv ℝ f.val p (1, 0)‖ +
          ‖fderiv ℝ g (bottom p) (1, 0)‖ := norm_sub_le _ _
      _ ≤ 2 * ε := by linarith [happly p hpK (1, 0) (by simp)]
  · change ‖fderiv ℝ G p (0, 1) - fderiv ℝ f.val p (0, 1)‖ ≤ _
    rw [hd, show bottom (0, 1) = 0 from rfl, map_zero, sub_zero]
    exact (happly p hpK (0, 1) (by simp)).trans (by linarith)

private theorem bulk_norm_sub_le {a b L ε : ℝ} (hε : 0 ≤ ε)
    (u v : Interior a b L) {f g : ℝ × ℝ → ℝ}
    (hu : ⇑u =ᵐ[bulkMeasure a b L] f) (hv : ⇑v =ᵐ[bulkMeasure a b L] g)
    (h : ∀ x ∈ Icc a b ×ˢ Ioc 0 L, ‖f x - g x‖ ≤ ε) :
    ‖u - v‖ ≤ (measureUnivNNReal (bulkMeasure a b L) : ℝ) ^ ((2 : ℝ≥0∞).toReal)⁻¹ * ε := by
  let : IsFiniteMeasure (bulkMeasure a b L) := by unfold bulkMeasure; infer_instance
  have hmem : ∀ᵐ x ∂bulkMeasure a b L, x ∈ Icc a b ×ˢ Ioc 0 L := by
    rw [bulkMeasure, Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Icc.prod measurableSet_Ioc)
  exact Lp.norm_le_of_ae_bound hε (by
    filter_upwards [Lp.coeFn_sub u v, hu, hv, hmem] with x hx hux hvx hm
    rw [hx]
    change ‖u x - v x‖ ≤ ε
    rw [hux, hvx]
    exact h x hm)

private theorem trialGraph_mem_closure_smooth {a b L : ℝ} (hab : a < b) (u : Trials a b) :
    trialGraph a b L u ∈ closure (Set.range fun v : {v : Trials a b // ∀ i, ContDiff ℝ ∞ (v i).val} =>
      trialGraph a b L v.val) := by
  rw [Metric.mem_closure_iff]
  intro δ hδ
  let M : ℝ := (measureUnivNNReal (bulkMeasure a b L) : ℝ) ^ ((2 : ℝ≥0∞).toReal)⁻¹
  have hM : 0 ≤ M := by positivity
  let ε := δ / (6 * (M + 1))
  have hε : 0 < ε := by positivity
  choose v hv hvclose using fun i => exists_smooth_fixed_c1_approximation (L := L) hab (u i) hε
  refine ⟨trialGraph a b L v, ⟨⟨v, hv⟩, rfl⟩, ?_⟩
  have hscale : M * (2 * ε) ≤ δ / 3 := by
    have heq : ε * (6 * (M + 1)) = δ := div_mul_cancel₀ _ (by positivity)
    nlinarith
  have hval (i : Fin 2) :
      ‖valueMap a b L (v i) - valueMap a b L (u i)‖ ≤ δ / 3 :=
    (bulk_norm_sub_le (by positivity) _ _ (valueMap_ae (v i)) (valueMap_ae (u i))
      (fun x hx => (hvclose i x hx).1)).trans hscale
  have ht (i : Fin 2) :
      ‖derivativeMap a b L (1, 0) (v i) - derivativeMap a b L (1, 0) (u i)‖ ≤ δ / 3 :=
    (bulk_norm_sub_le (by positivity) _ _ (derivativeMap_ae (v i) (1, 0))
      (derivativeMap_ae (u i) (1, 0)) (fun x hx => (hvclose i x hx).2.1)).trans hscale
  have hn (i : Fin 2) :
      ‖derivativeMap a b L (0, 1) (v i) - derivativeMap a b L (0, 1) (u i)‖ ≤ δ / 3 :=
    (bulk_norm_sub_le (by positivity) _ _ (derivativeMap_ae (v i) (0, 1))
      (derivativeMap_ae (u i) (0, 1)) (fun x hx => (hvclose i x hx).2.2)).trans hscale
  rw [dist_comm, dist_eq_norm, ← map_sub]
  apply (sq_lt_sq₀ (norm_nonneg _) hδ.le).mp
  simp only [WithLp.prod_norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  let W := trialGraph a b L (v - u)
  change (‖W.fst 0‖ ^ 2 + ‖W.fst 1‖ ^ 2) +
    ((‖W.snd.fst 0‖ ^ 2 + ‖W.snd.fst 1‖ ^ 2) +
      (‖W.snd.snd 0‖ ^ 2 + ‖W.snd.snd 1‖ ^ 2)) < δ ^ 2
  have hW := trialGraph_components a b L (v - u)
  have hv' (i : Fin 2) : ‖W.fst i‖ ≤ δ / 3 := by
    change ‖(trialGraph a b L (v - u)).fst i‖ ≤ _
    rw [(hW i).1, Pi.sub_apply, map_sub]
    exact hval i
  have ht' (i : Fin 2) : ‖W.snd.fst i‖ ≤ δ / 3 := by
    change ‖(trialGraph a b L (v - u)).snd.fst i‖ ≤ _
    rw [(hW i).2.1, Pi.sub_apply, map_sub]
    exact ht i
  have hn' (i : Fin 2) : ‖W.snd.snd i‖ ≤ δ / 3 := by
    change ‖(trialGraph a b L (v - u)).snd.snd i‖ ≤ _
    rw [(hW i).2.2, Pi.sub_apply, map_sub]
    exact hn i
  have sq_le {t : ℝ} (ht₀ : 0 ≤ t) (ht : t ≤ δ / 3) : t ^ 2 ≤ (δ / 3) ^ 2 :=
    (sq_le_sq₀ ht₀ (by positivity)).mpr ht
  nlinarith [sq_le (norm_nonneg _) (hv' 0), sq_le (norm_nonneg _) (hv' 1),
    sq_le (norm_nonneg _) (ht' 0), sq_le (norm_nonneg _) (ht' 1),
    sq_le (norm_nonneg _) (hn' 0), sq_le (norm_nonneg _) (hn' 1)]

/-- Smooth bottom-fixed trials are dense in the completed rectangle graph for a rectangle of positive width. -/
theorem closure_smooth_trialGraph_eq {a b L : ℝ} (hab : a < b) :
    closure (Set.range fun v : {v : Trials a b // ∀ i, ContDiff ℝ ∞ (v i).val} =>
      trialGraph a b L v.val) = (bottomFixedSpace a b L : Set (Graph a b L)) := by
  change _ = closure (LinearMap.range (trialGraph a b L) : Set (Graph a b L))
  apply le_antisymm
  · apply closure_mono
    rintro _ ⟨v, rfl⟩
    exact ⟨v.val, rfl⟩
  · apply closure_minimal _ isClosed_closure
    rintro _ ⟨u, rfl⟩
    exact trialGraph_mem_closure_smooth hab u

/-- The rectangular completed space maps into the domain's completed H¹ graph. -/
theorem toDomainJet_mem_H1 {a b L : ℝ} (hab : a < b) (u : bottomFixedSpace a b L) :
    toDomainJet a b L u.val ∈
      LeanSolid.Elastostatics.Sobolev.Domain.H1 (coordinateBody_isBounded a b L) :=
  toDomainJet_mem_H1_of_mem_closure (by rw [closure_smooth_trialGraph_eq hab]; exact u.property)

/-- The bottom-fixed rectangular space embeds linearly and isometrically in domain H¹. -/
def bottomFixedToH1 {a b L : ℝ} (hab : a < b) :
    bottomFixedSpace a b L →ₗᵢ[ℝ]
      LeanSolid.Elastostatics.Sobolev.Domain.H1 (coordinateBody_isBounded a b L) where
  toLinearMap := ((toDomainJet a b L).toLinearMap.comp (bottomFixedSpace a b L).subtype).codRestrict
    _ (toDomainJet_mem_H1 hab)
  norm_map' u := (toDomainJet a b L).norm_map u.val

/-- The completed-space embedding agrees with the domain embedding on smooth trials. -/
theorem bottomFixedToH1_smoothTrial {a b L : ℝ} (hab : a < b) (u : Trials a b)
    (hu : ∀ i, ContDiff ℝ ∞ (u i).val) :
    bottomFixedToH1 hab (bottomFixedTrial a b L u) =
      LeanSolid.Elastostatics.Sobolev.Domain.smoothInH1
        (coordinateBody_isBounded a b L) (toDomainSmooth u hu) := by
  apply Subtype.ext
  exact toDomainJet_trialGraph u hu

end LeanSolid.Elastostatics.Rectangle
