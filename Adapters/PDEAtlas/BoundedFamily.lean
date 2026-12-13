import Adapters.PDEAtlas.LayerApproximation
import Adapters.PDEAtlas.AmplitudeEnergy

open MeasureTheory Set Filter LeanSolid.Elastostatics.Sobolev.Domain
open scoped ContDiff Topology
noncomputable section
namespace LeanSolid.PDEAtlas
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 250000
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
  (b : Bornology.IsBounded (coordinates '' Ω))

theorem reference_height (ho : IsOpen Ω) (v : smoothFields n) :
    ∃ k : ℝ, 0 < k ∧ ∀ T : ℝ → ℝ, ∀ ht : ContDiff ℝ ∞ T,
      (∀ x, |x| ≤ k → T x = x) →
      (smoothGraph b (composeField T ht v)).fst = (smoothGraph b v).fst := by
  have h (i : Fin n) := b.isCompact_closure.exists_bound_of_continuousOn
    (v.property i).continuous.continuousOn
  choose K hK using h
  obtain ⟨L,hL⟩ := (finite_range K).bddAbove
  refine ⟨max 1 L, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun T ht he => ?_⟩
  apply PiLp.ext
  intro i
  apply Lp.ext
  filter_upwards [(smoothComponent b (composeField T ht v) i).coeFn_toLp,
    (smoothComponent b v i).coeFn_toLp, ae_restrict_mem (coordinates.toHomeomorph.isOpenMap _ ho).measurableSet] with x hx hy hz
  refine hx.trans (Eq.trans ?_ hy.symm)
  apply he
  rw [← Real.norm_eq_abs]
  exact (hK i x (subset_closure hz)).trans ((hL (mem_range_self i)).trans (le_max_right _ _))

/-- The height depends on bulk tolerance only. The pre-truncation field
can then meet any further neighborhood condition, such as a small trace. -/
theorem bounded_bulk_family (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) (u : H1 b) :
    ∃ R : ℝ, ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧
      ∀ P : H1 b → Prop, (∀ᶠ z in 𝓝 u, P z) →
      ∃ v w : smoothFields n, P (smoothInH1 b v) ∧
        ‖smoothGraph b w‖ ≤ R ∧ dist (bulkValue b u) (smoothGraph b w).fst < ε ∧
        (∀ i x, |w.val i x| ≤ K) ∧ (∀ i x, |w.val i x| ≤ |v.val i x|) := by
  obtain ⟨C,hC⟩ := LeanSolid.Math.smooth_amplitude_cutoff
  refine ⟨(1 + (C : ℝ)) * (‖u‖ + 1), fun ε he => ?_⟩
  have pick (P : H1 b → Prop) (hp : ∀ᶠ z in 𝓝 u, P z) :
      ∃ v : smoothFields n, P (smoothInH1 b v) := by
    obtain ⟨⟨_,⟨v,rfl⟩⟩,hv⟩ := mem_closure_iff_nhds'.mp (denseRange_smoothInH1 b u) _ hp
    exact ⟨v,hv⟩
  let d := ε / (2 + 2*(C : ℝ))
  have hd : 0 < d := by unfold d; positivity
  have near : ∀ᶠ z in 𝓝 u, dist (bulkValue b u) (bulkValue b z) < d := by
    exact ((continuous_const.dist (bulkValue b).continuous).continuousAt
      (x := u)).eventually (gt_mem_nhds (by simpa using hd))
  obtain ⟨a,ha⟩ := pick _ near
  obtain ⟨k,hk,hfix⟩ := reference_height b ho a
  obtain ⟨T,ht,hc,hid,habs,hbound,_⟩ := hC k hk
  refine ⟨2*k, by positivity, fun P hp => ?_⟩
  have hn : ∀ᶠ z in 𝓝 u, ‖z‖ < ‖u‖ + 1 :=
    continuous_norm.continuousAt.eventually (gt_mem_nhds (by simp))
  obtain ⟨v,hv,hv',hn'⟩ := pick _ (hp.and (near.and hn))
  refine ⟨v,composeField T ht v,hv,(compose_energy b hb ht hc habs v).trans
    (mul_le_mul_of_nonneg_left hn'.le (by positivity)),?_,fun i x => hbound _,fun i x => habs _⟩
  have hh := compose_bulk b hb ht hc a v
  rw [hfix T ht hid] at hh
  change dist (bulkValue b u) (smoothGraph b a).fst < d at ha
  change dist (bulkValue b u) (smoothGraph b v).fst < d at hv'
  have hdist := dist_triangle (smoothGraph b a).fst (bulkValue b u) (smoothGraph b v).fst
  rw [dist_comm _ (bulkValue b u)] at hdist
  refine (dist_triangle _ (smoothGraph b a).fst _).trans_lt ?_
  have hmul := mul_le_mul_of_nonneg_left (hdist.trans (add_le_add ha.le hv'.le)) C.coe_nonneg
  have eq : d * (2 + 2*(C : ℝ)) = ε := div_mul_cancel₀ _ (by positivity)
  nlinarith only [hh, hmul, ha, hd, eq]

variable {s : Measure (Fin n → ℝ)} (τ : BoundaryTrace b s) (Γ : Set (Fin n → ℝ))

/-- Only the trace on the displacement portion has to be small. -/
theorem bounded_small_trace (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (u : supportKernel τ Γ) :
    ∃ R : ℝ, ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧
      ∀ r : ℝ, 0 < r → ∃ w : smoothFields n,
        ‖smoothGraph b w‖ ≤ R ∧ dist (bulkValue b u.val) (smoothGraph b w).fst < ε ∧
        (∀ i x, |w.val i x| ≤ K) ∧ ∀ i,
          (∫ x in Γᶜ, (w.val i x)^2 ∂s.restrict (frontier (coordinates '' Ω))) ≤ r := by
  obtain ⟨R,hR⟩ := bounded_bulk_family b ho hb u.val
  refine ⟨R, fun ε he => ?_⟩
  obtain ⟨K,hK,h⟩ := hR ε he
  refine ⟨K,hK,fun r hr => ?_⟩
  have small (i : Fin n) : ∀ᶠ z in 𝓝 u.val, ‖supportComponent τ Γ i z‖^2 < r := by
    have hz : supportComponent τ Γ i u.val = 0 :=
      by
        have hu := u.property
        simp only [supportKernel, Submodule.mem_iInf] at hu
        exact hu i
    exact ((supportComponent τ Γ i).continuous.norm.pow 2).continuousAt.eventually
      (gt_mem_nhds (by simpa [hz] using hr))
  obtain ⟨v,w,hv,hw,he',hbound,habs⟩ := h _ (eventually_all.mpr small)
  refine ⟨w,hw,he',hbound,fun i => ?_⟩
  let μ := (s.restrict (frontier (coordinates '' Ω))).restrict Γᶜ
  have eq (a : smoothFields n) :
      ⇑(supportComponent τ Γ i (smoothInH1 b a)) =ᵐ[μ] a.val i := by
    have e : ⇑(supportComponent τ Γ i (smoothInH1 b a)) =ᵐ[μ]
        ⇑(τ.toMap (smoothInH1 b a) i) := Lp.coeFn_LpToLpOfMeasureLeSMul (c := 1)
          (by simp) (by simpa [μ] using Measure.restrict_le_self) _
    exact e.trans (ae_restrict_of_ae (τ.onSmooth a i))
  have hi : Integrable (fun x => (v.val i x)^2) μ := by
    have hm := (Lp.memLp (supportComponent τ Γ i (smoothInH1 b v))).ae_eq (eq v)
    exact hm.integrable_sq
  refine le_trans ?_ ((row_sq _ (eq v)).trans_le (hv i).le)
  apply integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _) hi
  exact Eventually.of_forall fun x => sq_le_sq.mpr (habs i x)

/-- The remaining estimate concerns individual smooth fields only. -/
theorem dense_supported_of_strip_control {D : Set (EuclideanSpace ℝ (Fin n))}
    (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hm : MeasurableSet Γ)
    (hs : ∀ᵐ x ∂s.restrict (frontier (coordinates '' Ω)), x ∉ Γ → coordinates.symm x ∈ D)
    (strip : ∀ R K : ℝ, 0 < K → ∃ M : ℝ, ∀ᶠ r : ℝ in 𝓝[>] 0,
      ∀ w : smoothFields n, ‖smoothGraph b w‖ ≤ R →
      ∀ i, (∀ x, |w.val i x| ≤ K) →
      (∫ x in Γᶜ, (w.val i x)^2 ∂s.restrict (frontier (coordinates '' Ω))) ≤ r →
      layerMass Ω D r (w.val i ∘ coordinates) ≤ M*r^2) :
    Dense {w : supportKernel τ Γ | SmoothTest Γ s w} := by
  apply dense_supported_of_layer b τ Γ ho hb hm hs
  intro u
  obtain ⟨R,hR⟩ := bounded_small_trace b τ Γ ho hb u
  refine ⟨R,fun ε he => ?_⟩
  obtain ⟨K,hK,h⟩ := hR ε he
  obtain ⟨M,hM⟩ := strip R K hK
  refine ⟨M,?_⟩
  filter_upwards [hM,self_mem_nhdsWithin] with r hr hr'
  obtain ⟨w,hw,he',ha,ht⟩ := h r hr'
  exact ⟨w,hw,he',fun i => hr w hw i (ha i) (ht i)⟩

end LeanSolid.PDEAtlas
