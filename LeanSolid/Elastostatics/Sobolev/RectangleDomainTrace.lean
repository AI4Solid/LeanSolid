module

public import LeanSolid.Elastostatics.Sobolev.RectangleDensity

/-! # Compatibility of the rectangle top trace with the domain variational trace -/

@[expose] public section

noncomputable section

open Set
open scoped ContDiff

namespace LeanSolid.Elastostatics.Rectangle

open LeanSolid.Elastostatics.Sobolev

private theorem test_pullback_eq_zero {a b L : ℝ}
    (w : testFields (coordinateBody a b L)) (i : Fin 2) (x y : ℝ)
    (hy : y ∉ Ioc 0 L) :
    w.val i ((ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm (x, y)) = 0 := by
  let e := ContinuousLinearEquiv.finTwoArrow ℝ ℝ
  apply image_eq_zero_of_notMem_tsupport
  intro hs
  have hm := (w.property i).2.2 hs
  change e (e.symm (x, y)) ∈ Icc a b ×ˢ Ioc 0 L at hm
  rw [e.apply_symm_apply] at hm
  exact hy hm.2

/-- Domain test fields vanish on the top edge after the change to rectangle coordinates. -/
theorem test_pullback_top_eq_zero {a b L : ℝ}
    (w : testFields (coordinateBody a b L)) (i : Fin 2) (x : ℝ) :
    w.val i ((ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm (x, L)) = 0 := by
  let e := ContinuousLinearEquiv.finTwoArrow ℝ ℝ
  let f (y : ℝ) := w.val i (e.symm (x, y))
  have hf : Continuous f := (w.property i).1.continuous.comp
    (e.symm.continuous.comp (continuous_const.prodMk continuous_id))
  have hclosed : IsClosed {y : ℝ | f y = 0} := isClosed_eq hf continuous_const
  have hzero : Ioi L ⊆ {y : ℝ | f y = 0} := by
    intro y hy
    exact test_pullback_eq_zero w i x y (fun h => (not_le_of_gt hy) h.2)
  have hL : L ∈ closure (Ioi L) := by
    rw [closure_Ioi]
    exact le_rfl
  exact closure_minimal hzero hclosed hL

private def testTrial {a b L : ℝ} (w : testFields (coordinateBody a b L)) : Trials a b :=
  fun i => ⟨w.val i ∘ (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm,
    ((w.property i).1.comp (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm.contDiff).of_le
      (by simp), fun x _ => test_pullback_eq_zero w i x 0 (by simp)⟩

private theorem testTrial_smooth {a b L : ℝ} (w : testFields (coordinateBody a b L))
    (i : Fin 2) : ContDiff ℝ ∞ (testTrial w i).val :=
  (w.property i).1.comp (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm.contDiff

private theorem testTrial_domain {a b L : ℝ} (w : testFields (coordinateBody a b L)) :
    toDomainSmooth (testTrial w) (testTrial_smooth w) =
      Domain.testInclusion (coordinateBody a b L) w := by
  apply Subtype.ext
  funext i x
  change w.val i ((ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm
    (ContinuousLinearEquiv.finTwoArrow ℝ ℝ x)) = w.val i x
  rw [ContinuousLinearEquiv.symm_apply_apply]

/-- A rectangular displacement whose transported graph has zero variational
trace on the whole domain has zero rectangular top trace. -/
theorem topTrace_eq_zero_of_domainZeroTrace {a b L : ℝ} (hL : 0 < L)
    (u : bottomFixedSpace a b L)
    (hu : toDomainJet a b L u.val ∈ Domain.zeroTrace (coordinateBody_isBounded a b L)) :
    topTrace hL u = 0 := by
  let K := (topTrace (a := a) (b := b) hL).toLinearMap.ker
  let : CompleteSpace (bottomFixedSpace a b L) :=
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let : CompleteSpace K := (topTrace (a := a) (b := b) hL).isClosed_ker.completeSpace_coe
  let e := (toDomainJet a b L).comp ((bottomFixedSpace a b L).subtypeₗᵢ.comp K.subtypeₗᵢ)
  have hc : IsClosed (range e) := e.isometry.isClosedEmbedding.isClosed_range
  have hgenerators :
      (LinearMap.range ((Domain.smoothGraph (coordinateBody_isBounded a b L)).comp
        (Domain.testInclusion (coordinateBody a b L))) : Set _) ⊆ range e := by
    rintro _ ⟨w, rfl⟩
    let v := bottomFixedTrial a b L (testTrial w)
    have hv : v ∈ K := by
      change topTrace hL v = 0
      rw [show topTrace hL v = topEvaluation a b L (testTrial w) from
        topTrace_trialGraph hL (testTrial w)]
      exact topEvaluation_eq_zero _ (test_pullback_top_eq_zero w)
    refine ⟨⟨v, hv⟩, ?_⟩
    change toDomainJet a b L (trialGraph a b L (testTrial w)) = _
    rw [toDomainJet_trialGraph (testTrial w) (testTrial_smooth w), testTrial_domain w]
    rfl
  have he : toDomainJet a b L u.val ∈ range e := closure_minimal hgenerators hc hu
  obtain ⟨v, hv⟩ := he
  have hvu : v.val = u := Subtype.ext ((toDomainJet a b L).injective hv)
  exact hvu ▸ v.property

/-- Equal variational traces of two embedded rectangle displacements give
equal top-edge traces. -/
theorem topTrace_eq_of_domainTrace_eq {a b L : ℝ} (hab : a < b) (hL : 0 < L)
    (u v : bottomFixedSpace a b L)
    (h : Domain.traceOf (coordinateBody_isBounded a b L) (bottomFixedToH1 hab u) =
      Domain.traceOf (coordinateBody_isBounded a b L) (bottomFixedToH1 hab v)) :
    topTrace hL u = topTrace hL v := by
  have hz := (Domain.traceOf_eq_iff (coordinateBody_isBounded a b L) _ _).mp h
  rw [← map_sub] at hz
  have hv : toDomainJet a b L (u - v).val ∈
      Domain.zeroTrace (coordinateBody_isBounded a b L) := by
    exact hz
  exact sub_eq_zero.mp (by
    rw [← map_sub]
    exact topTrace_eq_zero_of_domainZeroTrace hL (u - v) hv)

/-- A top traction does the same work on embedded displacements with equal
domain variational traces. -/
theorem topTractionLoad_eq_of_domainTrace_eq {a b L : ℝ} (hab : a < b) (hL : 0 < L)
    (t : Vec (Edge a b)) (u v : bottomFixedSpace a b L)
    (h : Domain.traceOf (coordinateBody_isBounded a b L) (bottomFixedToH1 hab u) =
      Domain.traceOf (coordinateBody_isBounded a b L) (bottomFixedToH1 hab v)) :
    topTractionLoad hL t u = topTractionLoad hL t v := by
  rw [topTractionLoad_apply, topTractionLoad_apply, topTrace_eq_of_domainTrace_eq hab hL u v h]

end LeanSolid.Elastostatics.Rectangle
