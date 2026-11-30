module

public import LeanSolid.Elastostatics.Sobolev.RectangleDomainTrace
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! # Continuous top trace on the rectangular domain H¹ graph -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ContDiff InnerProductSpace Interval

namespace LeanSolid.Elastostatics.Rectangle

open LeanSolid.Math LeanSolid.Elastostatics.Sobolev

private def faceValues (z : ℝ) (w : Domain.smoothFields 2) (i : Fin 2) (x : ℝ) : ℝ :=
  w.val i ((ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm (x, z))

private theorem faceValues_memLp (a b z : ℝ) (w : Domain.smoothFields 2) (i : Fin 2) :
    MemLp (faceValues z w i) 2 (volume.restrict (Icc a b)) := by
  have hc : Continuous (faceValues z w i) := (w.property i).continuous.comp
    ((ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm.continuous.comp
      (continuous_id.prodMk continuous_const))
  exact (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).2
    ((hc.pow 2).continuousOn.integrableOn_compact isCompact_Icc)

private def domainFaceEvaluation (a b z : ℝ) : Domain.smoothFields 2 →ₗ[ℝ] Vec (Edge a b) where
  toFun w := WithLp.toLp 2 fun i => (faceValues_memLp a b z w i).toLp (faceValues z w i)
  map_add' u v := by
    apply PiLp.ext
    intro i
    change (faceValues_memLp a b z (u + v) i).toLp
        (faceValues z u i + faceValues z v i) = _
    exact MemLp.toLp_add (faceValues_memLp a b z u i) (faceValues_memLp a b z v i)
  map_smul' c u := by
    apply PiLp.ext
    intro i
    change (faceValues_memLp a b z (c • u) i).toLp (c • faceValues z u i) = _
    exact MemLp.toLp_const_smul c (faceValues_memLp a b z u i)

private theorem domainFaceEvaluation_ae (a b z : ℝ) (w : Domain.smoothFields 2) (i : Fin 2) :
    ⇑(domainFaceEvaluation a b z w i) =ᵐ[volume.restrict (Icc a b)] faceValues z w i :=
  (faceValues_memLp a b z w i).coeFn_toLp

private theorem domainFaceEvaluation_transport {a b L z : ℝ} {P : ℝ → ℝ → ℝ → Prop}
    (h : ∀ {u : ℝ → ℝ → ℝ}, (∀ x, ContDiff ℝ 1 (u x)) →
      (ht : MemLp (fun x => u x z) 2 (volume.restrict (Icc a b))) →
      (hv : MemLp (Function.uncurry u) 2 (bulkMeasure a b L)) →
      (hd : MemLp (fun p : ℝ × ℝ => deriv (u p.1) p.2) 2 (bulkMeasure a b L)) →
      P ‖ht.toLp _‖ ‖hv.toLp _‖ ‖hd.toLp _‖)
    (w : Domain.smoothFields 2) (i : Fin 2) :
    let G := Domain.smoothGraph (coordinateBody_isBounded a b L) w
    P ‖domainFaceEvaluation a b z w i‖ ‖G.fst i‖ ‖G.snd i 1‖ := by
  let hB := coordinateBody_isBounded a b L
  let e := ContinuousLinearEquiv.finTwoArrow ℝ ℝ
  let f : ℝ × ℝ → ℝ := w.val i ∘ e.symm
  let u (x y : ℝ) := f (x, y)
  have hf : ContDiff ℝ 1 f := ((w.property i).of_le (by simp)).comp e.symm.contDiff
  obtain ⟨_, hv, hd⟩ := rectangle_top_memLp_of_contDiff (a := a) (b := b) (L := L)
    (u := u) hf
  have hl (x : ℝ) : ContDiff ℝ 1 (u x) := hf.comp (contDiff_const.prodMk contDiff_id)
  have ht : MemLp (fun x => u x z) 2 (volume.restrict (Icc a b)) :=
    faceValues_memLp a b z w i
  have hb := h hl ht hv hd
  let V : Interior a b L := hv.toLp (Function.uncurry u)
  let D : Interior a b L := hd.toLp (fun p : ℝ × ℝ => deriv (u p.1) p.2)
  have hval : toDomainScalar a b L V = (Domain.smoothGraph hB w).fst i := by
    apply toDomainScalar_eq_of_ae _ hv.coeFn_toLp
    refine (Domain.smoothComponent hB w i).coeFn_toLp.trans ?_
    exact Filter.Eventually.of_forall fun x => (congrArg (w.val i) (e.symm_apply_apply x)).symm
  have hder : toDomainScalar a b L D = (Domain.smoothGraph hB w).snd i 1 := by
    apply toDomainScalar_eq_of_ae _ hd.coeFn_toLp
    refine (Domain.smoothDerivative hB w i 1).coeFn_toLp.trans ?_
    apply Filter.Eventually.of_forall
    intro x
    have hfe : f ∘ e = w.val i := funext fun y => congrArg (w.val i) (e.symm_apply_apply y)
    have hp := partialDeriv_finTwoArrow (hf.differentiable one_ne_zero) 1 x
    rw [hfe] at hp
    let p := e x
    have hline : HasDerivAt (fun t : ℝ => (p.1, t)) (0, 1) p.2 :=
      (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2)
    have hslice : deriv (u p.1) p.2 = fderiv ℝ f p (0, 1) :=
      ((hf.differentiable one_ne_zero p).hasFDerivAt.comp_hasDerivAt p.2 hline).deriv
    change partialDeriv (w.val i) 1 x = deriv (u p.1) p.2
    rw [hslice]
    have hdir : (if (1 : Fin 2) = 0 then ((1, 0) : ℝ × ℝ) else (0, 1)) = (0, 1) := by
      simp
    rw [hdir] at hp
    exact hp
  have htop : domainFaceEvaluation a b z w i = ht.toLp (fun x => u x z) :=
    Lp.ext ((domainFaceEvaluation_ae a b z w i).trans ht.coeFn_toLp.symm)
  have hV := (toDomainScalar a b L).norm_map V
  have hD := (toDomainScalar a b L).norm_map D
  rw [hval] at hV
  rw [hder] at hD
  change P ‖ht.toLp (fun x => u x z)‖ ‖V‖ ‖D‖ at hb
  change P ‖domainFaceEvaluation a b z w i‖ ‖(Domain.smoothGraph hB w).fst i‖
    ‖(Domain.smoothGraph hB w).snd i 1‖
  rw [hV, hD, htop]
  exact hb


private theorem domainFaceEvaluation_component_bound {a b L : ℝ} (hL : 0 < L) (z : ℝ)
    (hslice : ∀ {u : ℝ → ℝ}, ContDiff ℝ 1 u →
      L * u z ^ 2 ≤ ∫ x in (0 : ℝ)..L, (1 + L) * u x ^ 2 + L * deriv u x ^ 2)
    (w : Domain.smoothFields 2) (i : Fin 2) :
    let G := Domain.smoothGraph (coordinateBody_isBounded a b L) w
    L * ‖domainFaceEvaluation a b z w i‖ ^ 2 ≤
      (1 + L) * ‖G.fst i‖ ^ 2 + L * ‖G.snd i 1‖ ^ 2 :=
  domainFaceEvaluation_transport (P := fun t v d => L * t ^ 2 ≤ (1 + L) * v ^ 2 + L * d ^ 2)
    (fun hl ht hv hd => face_norm_sq_bound_of_slice_bound hL z
      (fun x => hslice (hl x)) ht hv hd) w i

private theorem existsUnique_domainFaceTrace {a b L : ℝ} (hL : 0 < L) (z : ℝ)
    (hslice : ∀ {u : ℝ → ℝ}, ContDiff ℝ 1 u →
      L * u z ^ 2 ≤ ∫ x in (0 : ℝ)..L, (1 + L) * u x ^ 2 + L * deriv u x ^ 2) :
    ∃! T : Domain.H1 (coordinateBody_isBounded a b L) →L[ℝ] Vec (Edge a b),
      ∀ w : Domain.smoothFields 2,
        T ⟨Domain.smoothGraph (coordinateBody_isBounded a b L) w,
          Submodule.le_topologicalClosure _ (LinearMap.mem_range_self _ w)⟩ =
          domainFaceEvaluation a b z w := by
  let G := Domain.smoothGraph (coordinateBody_isBounded a b L)
  let normal (w : Domain.smoothFields 2) := WithLp.toLp 2 fun i => (G w).snd i 1
  apply existsUnique_vector_top_trace_on_graph_closure hL G
    (domainFaceEvaluation a b z) (fun w => (G w).fst) normal
  · intro w
    rw [WithLp.prod_norm_sq_eq_of_L2]
    apply add_le_add le_rfl
    simp only [PiLp.norm_sq_eq_of_L2]
    apply Finset.sum_le_sum
    intro i _
    change ‖(G w).snd i 1‖ ^ 2 ≤ ∑ j, ‖(G w).snd i j‖ ^ 2
    rw [Fin.sum_univ_two]
    exact le_add_of_nonneg_left (sq_nonneg _)
  · exact domainFaceEvaluation_component_bound hL z hslice

/-- The continuous L² trace on the top edge of the rectangle, for all
displacements in the domain H¹ graph. -/
@[no_expose] def domainTopTrace {a b L : ℝ} (hL : 0 < L) :
    Domain.H1 (coordinateBody_isBounded a b L) →L[ℝ] Vec (Edge a b) :=
  (existsUnique_domainFaceTrace (a := a) (b := b) hL L (endpoint_trace_bound hL)).exists.choose

/-- On smooth domain fields the trace is represented by evaluation at the top. -/
theorem domainTopTrace_smooth_ae {a b L : ℝ} (hL : 0 < L)
    (w : Domain.smoothFields 2) (i : Fin 2) :
    ⇑(domainTopTrace hL ⟨Domain.smoothGraph (coordinateBody_isBounded a b L) w,
      Submodule.le_topologicalClosure _ (LinearMap.mem_range_self _ w)⟩ i) =ᵐ[
      volume.restrict (Icc a b)] fun x =>
        w.val i ((ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm (x, L)) := by
  rw [show domainTopTrace hL ⟨Domain.smoothGraph (coordinateBody_isBounded a b L) w,
      Submodule.le_topologicalClosure _ (LinearMap.mem_range_self _ w)⟩ =
      domainFaceEvaluation a b L w by
    unfold domainTopTrace
    exact (existsUnique_domainFaceTrace (a := a) (b := b) hL L (endpoint_trace_bound hL)).exists.choose_spec w]
  exact domainFaceEvaluation_ae a b L w i

private theorem bottom_slice_bound {L : ℝ} (hL : 0 < L) {u : ℝ → ℝ}
    (hu : ContDiff ℝ 1 u) :
    L * u 0 ^ 2 ≤ ∫ x in (0 : ℝ)..L, (1 + L) * u x ^ 2 + L * deriv u x ^ 2 := by
  have hv : ContDiff ℝ 1 (fun x => u (L - x)) := hu.comp (contDiff_const.sub contDiff_id)
  have hd (x : ℝ) : deriv (fun y => u (L - y)) x = -deriv u (L - x) := by
    have h : HasDerivAt (fun y : ℝ => L - y) (-1) x := by
      rw [show (fun y : ℝ => L - y) = (fun _ : ℝ => L) - (fun y : ℝ => y) by rfl]
      simpa only [zero_sub] using (hasDerivAt_const x L).sub (hasDerivAt_id' x)
    simpa only [Function.comp_def, mul_neg, mul_one] using
      (((hu.differentiable one_ne_zero (L - x)).hasDerivAt).comp x h).deriv
  let F (x : ℝ) := (1 + L) * u x ^ 2 + L * deriv u x ^ 2
  have hb := endpoint_trace_bound hL hv
  simp only [hd, neg_sq, sub_self] at hb
  change L * u 0 ^ 2 ≤ ∫ x in (0 : ℝ)..L, F (L - x) at hb
  rwa [intervalIntegral.integral_comp_sub_left, sub_self, sub_zero] at hb

/-- Continuous L² trace on the bottom edge of the rectangle's domain H¹ graph. -/
@[no_expose] def domainBottomTrace {a b L : ℝ} (hL : 0 < L) :
    Domain.H1 (coordinateBody_isBounded a b L) →L[ℝ] Vec (Edge a b) :=
  (existsUnique_domainFaceTrace (a := a) (b := b) hL 0 (bottom_slice_bound hL)).exists.choose

/-- On smooth fields the bottom trace is represented by the pointwise bottom values. -/
theorem domainBottomTrace_smooth_ae {a b L : ℝ} (hL : 0 < L)
    (w : Domain.smoothFields 2) (i : Fin 2) :
    ⇑(domainBottomTrace hL ⟨Domain.smoothGraph (coordinateBody_isBounded a b L) w,
      Submodule.le_topologicalClosure _ (LinearMap.mem_range_self _ w)⟩ i) =ᵐ[
      volume.restrict (Icc a b)] fun x =>
        w.val i ((ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm (x, 0)) := by
  rw [show domainBottomTrace hL ⟨Domain.smoothGraph (coordinateBody_isBounded a b L) w,
      Submodule.le_topologicalClosure _ (LinearMap.mem_range_self _ w)⟩ =
      domainFaceEvaluation a b 0 w by
    unfold domainBottomTrace
    exact (existsUnique_domainFaceTrace (a := a) (b := b) hL 0
      (bottom_slice_bound hL)).exists.choose_spec w]
  exact domainFaceEvaluation_ae a b 0 w i

/-- The bottom strip estimate in indexed coordinates on smooth graphs. -/
theorem smoothGraph_bottom_layer_bound {a b L : ℝ} (hL : 0 < L)
    (w : Domain.smoothFields 2) (i : Fin 2) :
    let G := Domain.smoothGraph (coordinateBody_isBounded a b L) w
    let U : Domain.H1 (coordinateBody_isBounded a b L) :=
      ⟨G, Submodule.le_topologicalClosure _ (LinearMap.mem_range_self _ w)⟩
    ‖G.fst i‖ ^ 2 ≤ 2 * L * ‖domainBottomTrace hL U i‖ ^ 2 + 8 * L ^ 2 * ‖G.snd i 1‖ ^ 2 := by
  dsimp only
  unfold domainBottomTrace
  rw [(existsUnique_domainFaceTrace (a := a) (b := b) hL 0 (bottom_slice_bound hL)).exists.choose_spec w]
  exact domainFaceEvaluation_transport (P := fun t v d =>
    v ^ 2 ≤ 2 * L * t ^ 2 + 8 * L ^ 2 * d ^ 2)
    (fun hl ht hv hd => bottom_face_layer_norm_sq_bound hL hl ht hv hd) w i

private theorem denseRange_smoothBottomFixedTrials {a b L : ℝ} (hab : a < b) :
    DenseRange (fun v : {v : Trials a b // ∀ i, ContDiff ℝ ∞ (v i).val} =>
      bottomFixedTrial a b L v.val) := by
  intro u
  rw [closure_subtype, ← Set.range_comp]
  change u.val ∈ closure (Set.range fun v : {v : Trials a b // ∀ i, ContDiff ℝ ∞ (v i).val} =>
    trialGraph a b L v.val)
  rw [closure_smooth_trialGraph_eq hab]
  exact u.property

/-- Every displacement from the rectangle's completed bottom-fixed space has
zero bottom trace in the domain H¹ graph. -/
theorem domainBottomTrace_bottomFixedToH1 {a b L : ℝ} (hab : a < b) (hL : 0 < L)
    (u : bottomFixedSpace a b L) :
    domainBottomTrace hL (bottomFixedToH1 hab u) = 0 := by
  let trial (v : {v : Trials a b // ∀ i, ContDiff ℝ ∞ (v i).val}) :=
    bottomFixedTrial a b L v.val
  have hc : IsClosed {v : bottomFixedSpace a b L |
      domainBottomTrace hL (bottomFixedToH1 hab v) = 0} :=
    isClosed_eq ((domainBottomTrace hL).continuous.comp (bottomFixedToH1 hab).continuous)
      continuous_const
  apply closure_minimal ?_ hc (denseRange_smoothBottomFixedTrials hab u)
  rintro _ ⟨v, rfl⟩
  let w := toDomainSmooth v.val v.property
  let H := Domain.smoothInH1 (coordinateBody_isBounded a b L) w
  have hH : bottomFixedToH1 hab (trial v) = H :=
    bottomFixedToH1_smoothTrial hab v.val v.property
  change domainBottomTrace hL (bottomFixedToH1 hab (trial v)) = 0
  rw [hH]
  apply PiLp.ext
  intro i
  apply Lp.ext
  have h := domainBottomTrace_smooth_ae (a := a) (b := b) hL w i
  have hz : ⇑(0 : Edge a b) =ᵐ[volume.restrict (Icc a b)] (0 : ℝ → ℝ) :=
    Lp.coeFn_zero ℝ 2 (volume.restrict (Icc a b))
  have he : (fun x : ℝ => w.val i ((ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm (x, 0)))
      =ᵐ[volume.restrict (Icc a b)] (0 : ℝ → ℝ) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with x hx
    change (v.val i).val (ContinuousLinearEquiv.finTwoArrow ℝ ℝ
      ((ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm (x, 0))) = 0
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact (v.val i).property.2 x hx
  exact h.trans (he.trans hz.symm)

/-- The embedded rectangle space is a closed subspace of the bottom-trace kernel. -/
theorem bottomFixedToH1_range_closed_le_ker {a b L : ℝ} (hab : a < b) (hL : 0 < L) :
    IsClosed (range (bottomFixedToH1 (L := L) hab)) ∧
      (bottomFixedToH1 (L := L) hab).toLinearMap.range ≤ (domainBottomTrace hL).toLinearMap.ker := by
  let : CompleteSpace (bottomFixedSpace a b L) :=
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  refine ⟨(bottomFixedToH1 hab).isometry.isClosedEmbedding.isClosed_range, ?_⟩
  rintro _ ⟨u, rfl⟩
  exact domainBottomTrace_bottomFixedToH1 hab hL u

/-- On the embedded bottom-fixed space the domain trace equals the original
rectangle top trace. -/
theorem domainTopTrace_bottomFixedToH1 {a b L : ℝ} (hab : a < b) (hL : 0 < L)
    (u : bottomFixedSpace a b L) :
    domainTopTrace hL (bottomFixedToH1 hab u) = topTrace hL u := by
  let P := {v : Trials a b // ∀ i, ContDiff ℝ ∞ (v i).val}
  let trial (v : P) := bottomFixedTrial a b L v.val
  have hdense : DenseRange trial := denseRange_smoothBottomFixedTrials hab
  have hc : IsClosed {v : bottomFixedSpace a b L |
      domainTopTrace hL (bottomFixedToH1 hab v) = topTrace hL v} :=
    isClosed_eq ((domainTopTrace hL).continuous.comp (bottomFixedToH1 hab).continuous)
      (topTrace hL).continuous
  apply closure_minimal ?_ hc (hdense u)
  rintro _ ⟨v, rfl⟩
  let w := toDomainSmooth v.val v.property
  let H := Domain.smoothInH1 (coordinateBody_isBounded a b L) w
  have hH : bottomFixedToH1 hab (trial v) = H :=
    bottomFixedToH1_smoothTrial hab v.val v.property
  change domainTopTrace hL (bottomFixedToH1 hab (trial v)) = topTrace hL (trial v)
  rw [hH, show topTrace hL (trial v) = topEvaluation a b L v.val from
    topTrace_trialGraph hL v.val]
  apply PiLp.ext
  intro i
  apply Lp.ext
  have h := domainTopTrace_smooth_ae (a := a) (b := b) hL w i
  have he : (fun x : ℝ => w.val i ((ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm (x, L)))
      =ᵐ[volume.restrict (Icc a b)] fun x => (v.val i).val (x, L) := by
    apply Filter.Eventually.of_forall
    intro x
    change (v.val i).val (ContinuousLinearEquiv.finTwoArrow ℝ ℝ
      ((ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm (x, L))) = (v.val i).val (x, L)
    rw [ContinuousLinearEquiv.apply_symm_apply]
  exact h.trans (he.trans (topEvaluation_ae v.val i).symm)

/-- The virtual-work load of an L² top traction on the rectangle's domain H¹ graph. -/
def domainTopTractionLoad {a b L : ℝ} (hL : 0 < L) (t : Vec (Edge a b)) :
    Domain.H1 (coordinateBody_isBounded a b L) →L[ℝ] ℝ :=
  (innerSL ℝ t).comp (domainTopTrace hL)

/-- The domain load restricts to the original rectangular top traction load. -/
theorem domainTopTractionLoad_bottomFixedToH1 {a b L : ℝ} (hab : a < b) (hL : 0 < L)
    (t : Vec (Edge a b)) (u : bottomFixedSpace a b L) :
    domainTopTractionLoad hL t (bottomFixedToH1 hab u) = topTractionLoad hL t u := by
  rw [domainTopTractionLoad, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    domainTopTrace_bottomFixedToH1 hab hL u, topTractionLoad_apply]

/-- The domain top trace vanishes on the domain variational zero-trace subspace. -/
theorem domainTopTrace_eq_zero_of_zeroTrace {a b L : ℝ} (hL : 0 < L)
    (u : Domain.H1 (coordinateBody_isBounded a b L))
    (hu : u ∈ Domain.zeroTraceInH1 (coordinateBody_isBounded a b L)) :
    domainTopTrace hL u = 0 := by
  let Ω := coordinateBody a b L
  let hB := coordinateBody_isBounded a b L
  let G := (Domain.smoothGraph hB).comp (Domain.testInclusion Ω)
  let trial (w : testFields Ω) : Domain.H1 hB :=
    Domain.smoothInH1 hB (Domain.testInclusion Ω w)
  have hcl : u ∈ closure (range trial) := by
    rw [closure_subtype, ← Set.range_comp]
    change u.val ∈ closure (LinearMap.range G : Set (Domain.Jet Ω))
    exact hu
  let T := domainTopTrace (a := a) (b := b) hL
  change u ∈ T.toLinearMap.ker
  apply closure_minimal ?_ T.isClosed_ker hcl
  rintro _ ⟨w, rfl⟩
  change T (trial w) = 0
  apply PiLp.ext
  intro i
  apply Lp.ext
  have h := domainTopTrace_smooth_ae (a := a) (b := b) hL (Domain.testInclusion Ω w) i
  have hzero : ⇑(0 : Edge a b) =ᵐ[volume.restrict (Icc a b)] (0 : ℝ → ℝ) :=
    Lp.coeFn_zero ℝ 2 (volume.restrict (Icc a b))
  have hw : (fun x : ℝ => (Domain.testInclusion Ω w).val i
      ((ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm (x, L)))
      =ᵐ[volume.restrict (Icc a b)] (0 : ℝ → ℝ) :=
    Filter.Eventually.of_forall (test_pullback_top_eq_zero w i)
  exact h.trans (hw.trans hzero.symm)

/-- The top trace is a well-defined function of the domain variational trace. -/
@[no_expose] def domainTopTraceOfTrace {a b L : ℝ} (hL : 0 < L) :
    Domain.Trace (coordinateBody_isBounded a b L) → Vec (Edge a b) :=
  Quot.lift (domainTopTrace hL) fun u v huv => by
    apply sub_eq_zero.mp
    rw [← map_sub]
    exact domainTopTrace_eq_zero_of_zeroTrace hL (u - v) huv

/-- Taking the top component of a variational trace agrees with the H¹ top trace. -/
theorem domainTopTraceOfTrace_traceOf {a b L : ℝ} (hL : 0 < L)
    (u : Domain.H1 (coordinateBody_isBounded a b L)) :
    domainTopTraceOfTrace hL (Domain.traceOf (coordinateBody_isBounded a b L) u) =
      domainTopTrace hL u := by
  unfold domainTopTraceOfTrace Domain.traceOf
  rfl

end LeanSolid.Elastostatics.Rectangle
