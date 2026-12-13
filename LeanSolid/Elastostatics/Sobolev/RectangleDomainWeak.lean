module

public import LeanSolid.Elastostatics.Sobolev.RectangleH1Trace
public import LeanSolid.Elastostatics.Sobolev.RectangleStiffness

/-! # The rectangular mixed Lamé problem in domain coordinates -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ContDiff

namespace LeanSolid.Elastostatics.Rectangle

open LeanSolid.Elastostatics.Sobolev

/-- The closed image of the bottom-fixed rectangle space in domain H¹. -/
abbrev embeddedBottomFixedSpace {a b : ℝ} (L : ℝ) (hab : a < b) :=
  (bottomFixedToH1 (L := L) hab).toLinearMap.range

/-- Smooth indexed-coordinate fields that vanish pointwise along the bottom
belong to the embedded rectangle space. -/
theorem smoothGraph_mem_embeddedBottomFixedSpace {a b L : ℝ} (hab : a < b)
    (w : Domain.smoothFields 2)
    (hw : ∀ i x, x ∈ Icc a b →
      w.val i ((ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm (x, 0)) = 0) :
    (⟨Domain.smoothGraph (coordinateBody_isBounded a b L) w,
      Submodule.le_topologicalClosure _ (LinearMap.mem_range_self _ w)⟩ :
      Domain.H1 (coordinateBody_isBounded a b L)) ∈ embeddedBottomFixedSpace L hab := by
  let e := ContinuousLinearEquiv.finTwoArrow ℝ ℝ
  let u : Trials a b := fun i =>
    ⟨w.val i ∘ e.symm, ((w.property i).comp e.symm.contDiff).of_le (by simp), hw i⟩
  have hu (i : Fin 2) : ContDiff ℝ ∞ (u i).val := (w.property i).comp e.symm.contDiff
  have he : toDomainSmooth u hu = w := by
    apply Subtype.ext
    funext i x
    change w.val i (e.symm (e x)) = w.val i x
    rw [e.symm_apply_apply]
  refine ⟨bottomFixedTrial a b L u, Subtype.ext ?_⟩
  change toDomainJet a b L (trialGraph a b L u) =
    Domain.smoothGraph (coordinateBody_isBounded a b L) w
  rw [toDomainJet_trialGraph u hu, he]

/-- For smooth domain graphs, zero bottom trace characterizes membership in
the embedded bottom-fixed rectangle space. -/
theorem smoothGraph_mem_embeddedBottomFixedSpace_iff {a b L : ℝ} (hab : a < b)
    (hL : 0 < L) (w : Domain.smoothFields 2) :
    let U : Domain.H1 (coordinateBody_isBounded a b L) :=
      ⟨Domain.smoothGraph (coordinateBody_isBounded a b L) w,
        Submodule.le_topologicalClosure _ (LinearMap.mem_range_self _ w)⟩
    U ∈ embeddedBottomFixedSpace L hab ↔ domainBottomTrace hL U = 0 := by
  dsimp only
  constructor
  · rintro ⟨u, hu⟩
    rw [← hu]
    exact domainBottomTrace_bottomFixedToH1 hab hL u
  · intro h
    apply smoothGraph_mem_embeddedBottomFixedSpace hab w
    intro i
    let f (x : ℝ) := w.val i ((ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm (x, 0))
    have hf : Continuous f := (w.property i).continuous.comp
      ((ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm.continuous.comp
        (continuous_id.prodMk continuous_const))
    have ha := domainBottomTrace_smooth_ae (a := a) (b := b) hL w i
    rw [h] at ha
    change ⇑(0 : Edge a b) =ᵐ[volume.restrict (Icc a b)] f at ha
    have hz : ⇑(0 : Edge a b) =ᵐ[volume.restrict (Icc a b)] (0 : ℝ → ℝ) :=
      Lp.coeFn_zero ℝ 2 (volume.restrict (Icc a b))
    exact Measure.eqOn_Icc_of_ae_eq volume hab.ne (ha.symm.trans hz) hf.continuousOn
      continuous_zero.continuousOn

/-- The constant-coefficient planar Lamé pairing of indexed displacement-gradient graphs. -/
def domainPlanarLamePairing {Ω : Set (Fin 2 → ℝ)} (μ lam : ℝ) (U V : Domain.Jet Ω) : ℝ :=
  let ε (W : Domain.Jet Ω) (i j : Fin 2) : Domain.Scalar Ω :=
    (1 / 2 : ℝ) • (W.snd i j + W.snd j i)
  let d (W : Domain.Jet Ω) : Domain.Scalar Ω := W.snd 0 0 + W.snd 1 1
  2 * μ * (∑ i, ∑ j, ∫ x in Ω, ε U i j x * ε V i j x) +
    lam * (∫ x in Ω, d U x * d V x)

set_option maxHeartbeats 1000000 in
/-- The mixed rectangle problem in indexed domain coordinates has a unique
weak solution in the embedded bottom-fixed space. -/
theorem existsUnique_embeddedRectangle_positive_energy {a b L μ lam : ℝ}
    (hab : a < b) (hL : 0 < L) (hμ : 0 < μ) (hbulk : 0 < lam + μ)
    (t : Vec (Edge a b)) (body : embeddedBottomFixedSpace L hab →L[ℝ] ℝ) :
    ∃! U : embeddedBottomFixedSpace L hab, ∀ V : embeddedBottomFixedSpace L hab,
      domainPlanarLamePairing μ lam U.val.val V.val.val =
        body V + domainTopTractionLoad hL t V.val := by
  let F := bottomFixedToH1 (L := L) hab
  let e : bottomFixedSpace a b L →ₗᵢ[ℝ] embeddedBottomFixedSpace L hab :=
    { toLinearMap := F.toLinearMap.codRestrict _ (fun u => LinearMap.mem_range_self _ u)
      norm_map' := F.norm_map }
  have hs : Function.Surjective e := by
    rintro ⟨_, u, rfl⟩
    exact ⟨u, rfl⟩
  let E := LinearIsometryEquiv.ofSurjective e hs
  let oldBody := body.comp E.toContinuousLinearEquiv.toContinuousLinearMap
  let P (U : embeddedBottomFixedSpace L hab) := ∀ V : embeddedBottomFixedSpace L hab,
    domainPlanarLamePairing μ lam U.val.val V.val.val =
      body V + domainTopTractionLoad hL t V.val
  change ∃! U, P U
  have hpair (u v : bottomFixedSpace a b L) :
      domainPlanarLamePairing μ lam (E u).val.val (E v).val.val =
        rectangleLameForm μ lam u v :=
    (rectangleLameForm_toDomainJet_integral μ lam u v).symm
  have hload (v : bottomFixedSpace a b L) :
      domainTopTractionLoad hL t (E v).val = topTractionLoad hL t v :=
    domainTopTractionLoad_bottomFixedToH1 hab hL t v
  have hiff (u : bottomFixedSpace a b L) :
      P (E u) ↔ IsRectangleWeakSolution hL μ lam t oldBody u := by
    constructor
    · intro h v
      have hv := h (E v)
      rw [hpair u v, hload v] at hv
      exact hv
    · intro h V
      obtain ⟨v, rfl⟩ := E.surjective V
      rw [hpair u v, hload v]
      exact h v
  obtain ⟨u, hu, huniq⟩ :=
    existsUnique_rectangle_positive_energy hab hL hμ hbulk t oldBody
  refine ⟨E u, (hiff u).2 hu, ?_⟩
  intro V hV
  obtain ⟨v, rfl⟩ := E.surjective V
  exact congrArg E (huniq v ((hiff v).1 hV))

/-- The original nonnegative first Lamé parameter case. -/
theorem existsUnique_embeddedRectangleWeakSolution {a b L μ lam : ℝ}
    (hab : a < b) (hL : 0 < L) (hμ : 0 < μ) (hlam : 0 ≤ lam)
    (t : Vec (Edge a b)) (body : embeddedBottomFixedSpace L hab →L[ℝ] ℝ) :
    ∃! U : embeddedBottomFixedSpace L hab, ∀ V : embeddedBottomFixedSpace L hab,
      domainPlanarLamePairing μ lam U.val.val V.val.val =
        body V + domainTopTractionLoad hL t V.val :=
  existsUnique_embeddedRectangle_positive_energy hab hL hμ (add_pos_of_nonneg_of_pos hlam hμ) t body

end LeanSolid.Elastostatics.Rectangle
