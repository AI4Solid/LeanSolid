module

public import LeanSolid.RigidBody.GraspingSeven
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Order.Preorder.Finite
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-! Generic finite grasps. Maximize the collection of independent
subfamilies by inclusion. Any remaining linear dependence persists under
small independent displacements of the chosen fingers. -/
@[expose] public section
noncomputable section
namespace LeanSolid.RigidBody.Grasping

open LeanSolid.Math Filter Set Metric
open scoped Topology

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {ι : Type*} [Fintype ι]

/-- A selected wrench which is dependent on independent other fingers
can only move locally within their span. S is the available wrench set. -/
def StableSpans (S : Set W) (w : ι → W) : Prop :=
  ∀ (i : ι) (s : Set ι), i ∉ s → LinearIndepOn ℝ w s →
    w i ∈ Submodule.span ℝ (w '' s) →
    ∀ᶠ v in 𝓝 (w i), v ∈ S → v ∈ Submodule.span ℝ (w '' s)

omit [FiniteDimensional ℝ W] in
theorem exists_stable_in_open {S : Set W} {v : ι → W} (hv : ∀ i, v i ∈ S)
    {O : Set (ι → W)} (ho : IsOpen O) (hc : v ∈ O) :
    ∃ w : ι → W, (∀ i, w i ∈ S) ∧ w ∈ O ∧ StableSpans S w := by
  classical
  let good := {u : ι → W | (∀ i, u i ∈ S) ∧ u ∈ O}
  let bases := fun u : ι → W => {s : Set ι | LinearIndepOn ℝ u s}
  have hfin : (bases '' good).Finite := Set.toFinite _
  obtain ⟨w,⟨hw,hclose⟩,hmax⟩ := hfin.exists_maximalFor' bases good ⟨v,hv,hc⟩
  have he : ∀ᶠ u in 𝓝 w, bases w ⊆ bases u := by
    have h (s : Set ι) : ∀ᶠ u in 𝓝 w, s ∈ bases w → s ∈ bases u := by
      by_cases hs : s ∈ bases w
      · have ht : Continuous (fun u : ι → W => fun i : s => u i.val) :=
          continuous_pi fun i => continuous_apply _
        have hl : LinearIndependent ℝ (fun i : s => w i.val) := hs
        filter_upwards [(ht.tendsto w).eventually hl.eventually] with u hu
        exact fun _ => hu
      · exact Eventually.of_forall fun _ h => (hs h).elim
    exact (eventually_all.mpr h).mono fun _ h _ => h _
  refine ⟨w,hw,hclose,?_⟩
  intro i s hi hs hm
  let U := fun x => Function.update w i x
  have hu : Continuous U := by
    apply continuous_pi
    intro j
    by_cases hj : j = i
    · subst j; simp [U]; exact continuous_id
    · simp [U,Function.update_of_ne hj]; exact continuous_const
  have ht : Tendsto U (𝓝 (w i)) (𝓝 w) := by simpa [U] using hu.tendsto (w i)
  filter_upwards [ht.eventually he,ht.eventually (ho.mem_nhds hclose)]
    with x hx hg
  intro ha
  have hgood : U x ∈ good := by
    refine ⟨fun j => ?_,hg⟩
    by_cases hj : j = i
    · simpa [U,hj] using ha
    · simpa [U,Function.update_of_ne hj] using hw j
  have eq : (U x) '' s = w '' s :=
    Set.EqOn.image_eq fun j hj => Function.update_of_ne (ne_of_mem_of_not_mem hj hi) _ _
  by_contra hn
  have hli : insert i s ∈ bases (U x) := by
    apply (linearIndepOn_insert hi).mpr
    refine ⟨hx hs,?_⟩
    rw [eq]
    simpa [U] using hn
  exact ((linearIndepOn_insert hi).mp (hmax hgood hx hli)).2 hm

theorem exists_stable_grasp {S : Set W} {v : ι → W} (hv : ∀ i, v i ∈ S)
    (hc : IsFormClosure v) :
    ∃ w : ι → W, (∀ i, w i ∈ S) ∧ IsFormClosure w ∧ StableSpans S w := by
  exact exists_stable_in_open hv isOpen_setOf_formClosure hc

open Module Submodule

/-- No available wrench is locally confined to a line through zero.
This condition allows both straight edges and circular arcs. -/
def MovingRays (S : Set W) : Prop :=
  ∀ x ∈ S, x ≠ 0 ∧ ∃ᶠ y in 𝓝 x, y ∈ S ∧ y ∉ ℝ ∙ x

theorem MovingRays.rank {S : Set W} (h : MovingRays S) {x : W} (hx : x ∈ S)
    {P : Submodule ℝ W} (he : ∀ᶠ y in 𝓝 x, y ∈ S → y ∈ P) :
    2 ≤ finrank ℝ P := by
  obtain ⟨hn,hf⟩ := h x hx
  obtain ⟨y,⟨hy,ho⟩,hp⟩ := (hf.and_eventually he).exists
  have hlt : ℝ ∙ x < P := lt_of_le_not_ge
    (span_le.mpr (singleton_subset_iff.mpr (he.self_of_nhds hx))) (fun t => ho (t (hp hy)))
  have hh := Submodule.finrank_lt_finrank_of_lt hlt
  rw [finrank_span_singleton hn] at hh
  omega

omit [FiniteDimensional ℝ W] [Fintype ι] in
theorem StableSpans.local_span {S : Set W} {w : ι → W} (h : StableSpans S w)
    (i : ι) (s : Set ι) (hi : i ∉ s) (hm : w i ∈ span ℝ (w '' s)) :
    ∀ᶠ v in 𝓝 (w i), v ∈ S → v ∈ span ℝ (w '' s) := by
  obtain ⟨t,ht',_,hs,hl⟩ := exists_linearIndepOn_extension
    (v := w) (K := ℝ) (linearIndepOn_empty ℝ w) (empty_subset s)
  have eq := le_antisymm (span_mono (image_mono ht') : span ℝ (w '' t) ≤ span ℝ (w '' s))
    (span_le.mpr hs)
  rw [← eq] at hm ⊢
  exact h i t (fun hx => hi (ht' hx)) hl hm

omit [Fintype ι] in
theorem StableSpans.separate {S : Set W} {w : ι → W} (h : StableSpans S w)
    (hv : ∀ i, w i ∈ S) (hm : MovingRays S) {i j : ι} (hne : i ≠ j) :
    w i ∉ ℝ ∙ w j := by
  intro hin
  have hs := h.local_span i {j} (by simpa) (by simpa using hin)
  have hr := hm.rank (hv i) hs
  rw [image_singleton,finrank_span_singleton (hm _ (hv j)).1] at hr
  omega

theorem MovingRays.unique_plane {S : Set W} (h : MovingRays S) {x : W} (hx : x ∈ S)
    {P Q : Submodule ℝ W} (hp : finrank ℝ P ≤ 2) (hq : finrank ℝ Q ≤ 2)
    (he : ∀ᶠ y in 𝓝 x, y ∈ S → y ∈ P) (hf : ∀ᶠ y in 𝓝 x, y ∈ S → y ∈ Q) :
    P = Q := by
  have hr : 2 ≤ finrank ℝ (P ⊓ Q : Submodule ℝ W) :=
    h.rank hx ((he.and hf).mono fun _ ha hy => ⟨ha.1 hy,ha.2 hy⟩)
  exact (Submodule.eq_of_le_of_finrank_le inf_le_left (hp.trans hr)).symm.trans
    (Submodule.eq_of_le_of_finrank_le inf_le_right (hq.trans hr))


end LeanSolid.RigidBody.Grasping
