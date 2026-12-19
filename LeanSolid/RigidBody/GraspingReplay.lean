module

public import LeanSolid.RigidBody.GraspingReanchor

/-! Passing two successive exchanges to prescribed loads by closure. -/
@[expose] public section
noncomputable section
namespace LeanSolid.RigidBody.Grasping

open LeanSolid.Math Filter Set Module Submodule
open scoped Topology

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [FiniteDimensional ℝ W] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {w : ι → W} {S : Set W} {T : Submodule ℝ W}


omit [Fintype ι] [DecidableEq ι] [FiniteDimensional ℝ W] in
theorem closed_pivot (S : Set W) (P : Submodule ℝ W) (t : Finset ι) (j : t) (i : ι) :
    IsClosed {v : ι → W | PivotTest S P v t j (v i)} := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro v hv
  change ¬ PivotTest S P v t j (v i) at hv
  unfold PivotTest at hv
  push Not at hv
  obtain ⟨k,ki,kt,bad⟩ := hv
  have pos (l : ι) (hl : 0 < k (v l)) : ∀ᶠ u in 𝓝 v, 0 < k (u l) :=
    ((k.continuous.comp (continuous_apply l)).tendsto v).eventually (lt_mem_nhds hl)
  have near : ∀ᶠ u in 𝓝 v, ∀ l : t, l ≠ j → 0 < k (u l.val) := by
    apply eventually_all.mpr
    intro l
    by_cases e : l = j
    · exact Eventually.of_forall fun _ ne => (ne e).elim
    exact (pos _ (kt l e)).mono fun _ h _ => h
  filter_upwards [pos i ki,near] with u hu ht
  exact fun p => bad (p k hu ht)

def TwoPivots (S : Set W) (P : Submodule ℝ W) (t : Finset ι) (i m : ι) (v : ι → W) :=
  ∃ j : t, PivotTest S P v t j (v i) ∧
    ∀ k : W →L[ℝ] ℝ, 0 < k (v i) → 0 < k (v m) →
    (∀ l : t, l ≠ j → 0 < k (v l.val)) →
    ∃ a : (insert i (t.erase j.val) : Finset ι),
      PivotTest S P v (insert i (t.erase j.val)) a (v m)

omit [Fintype ι] [FiniteDimensional ℝ W] in
theorem closed_twoPivots (S : Set W) (P : Submodule ℝ W) (t : Finset ι) (i m : ι) :
    IsClosed {v | TwoPivots S P t i m v} := by
  unfold TwoPivots
  rw [ofPred_exists]
  apply isClosed_iUnion_of_finite
  intro j
  rw [ofPred_and]
  apply (closed_pivot S P t j i).inter
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro v hv
  simp only [mem_compl_iff,mem_ofPred_eq] at hv
  push Not at hv
  obtain ⟨k,ki,km,kt,bad⟩ := hv
  let r := insert i (t.erase j.val)
  have pos (l : ι) (hl : 0 < k (v l)) : ∀ᶠ u in 𝓝 v, 0 < k (u l) :=
    ((k.continuous.comp (continuous_apply l)).tendsto v).eventually (lt_mem_nhds hl)
  have near : ∀ᶠ u in 𝓝 v, ∀ l : t, l ≠ j → 0 < k (u l.val) := by
    apply eventually_all.mpr
    intro l
    by_cases e : l = j
    · exact Eventually.of_forall fun _ ne => (ne e).elim
    exact (pos _ (kt l e)).mono fun _ h _ => h
  have far : ∀ᶠ u in 𝓝 v, ∀ a : r, ¬ PivotTest S P u r a (u m) :=
    eventually_all.mpr fun a => (closed_pivot S P r a m).isOpen_compl.mem_nhds (bad a)
  filter_upwards [pos i ki,pos m km,near,far] with u hi hm ht hf
  intro p
  obtain ⟨a,ha⟩ := p k hi hm ht
  exact hf a ha

theorem LocalSpans.near_four (h : LocalSpans S (contactGerm S))
    (hr : finrank ℝ T = 4) {x : W} (hx : x ∈ S) (he : contactGerm S x = T) :
    ∀ᶠ y in 𝓝 x, y ∈ S → contactGerm S y = T := by
  filter_upwards [eventually_contactGerm_le S x] with y le hy
  rw [← he]
  by_contra bad
  have hh := h.join _ hy _ hx bad
  rw [sup_eq_right.mpr le,he,hr] at hh
  omega

theorem LocalSpans.prescribed_twice (hd : finrank ℝ W = 6) (h : LocalSpans S (contactGerm S))
    (hw : ∀ i, w i ∈ S) (hs : StableSpans S w) (hn : ¬ SevenAvailable S)
    {s t : Finset ι} (hsp : CircuitSupport w s) (hts : t ⊆ s) (ht4 : 4 ≤ t.card)
    (hp : finrank ℝ (wrenchFlat w s) = 5)
    (hr : finrank ℝ T = 4) (hle : T ≤ wrenchFlat w s)
    (ht : ∀ j ∈ t, contactGerm S (w j) = T)
    {x y : W} (hx : x ∈ S) (hy : y ∈ S) (ex : contactGerm S x = T) (ey : contactGerm S y = T)
    (g : W →L[ℝ] ℝ) (hg : ∀ j ∈ t, 0 < g (w j)) (gx : 0 < g x) :
    TwoPivots S (wrenchFlat w s) (t.map (⟨Sum.inl,fun _ _ => Sum.inl.inj⟩ : ι ↪ ι ⊕ Bool))
      (Sum.inr true) (Sum.inr false) (Sum.elim w (fun k => if k then x else y)) := by
  let e := (⟨Sum.inl,fun _ _ => Sum.inl.inj⟩ : ι ↪ ι ⊕ Bool)
  let i : ι ⊕ Bool := Sum.inr true
  let m : ι ⊕ Bool := Sum.inr false
  let z : ι ⊕ Bool → W := Sum.elim w (fun k => if k then x else y)
  have hz : ∀ j, z j ∈ S := by
    rintro (j|(_|_))
    · exact hw j
    · exact hy
    · exact hx
  let F := fun u : ι ⊕ Bool → W => u ∘ e
  have hF : Continuous F := continuous_pi fun j => continuous_apply _
  have keep := (hF.tendsto z).eventually (hsp.persist hs)
  have near (j : ι ⊕ Bool) (hj : contactGerm S (z j) = T) :
      ∀ᶠ v in 𝓝 z, v j ∈ S → contactGerm S (v j) = T :=
    ((continuous_apply j).tendsto z).eventually (h.near_four hr (hz j) hj)
  have pos (j : ι ⊕ Bool) (hj : 0 < g (z j)) : ∀ᶠ v in 𝓝 z, 0 < g (v j) :=
    ((g.continuous.comp (continuous_apply j)).tendsto z).eventually (lt_mem_nhds hj)
  have shared : ∀ᶠ v in 𝓝 z, ∀ j : t, 0 < g (v (e j.val)) ∧
      (v (e j.val) ∈ S → contactGerm S (v (e j.val)) = T) :=
    eventually_all.mpr fun j =>
      (pos (e j.val) (hg _ j.property)).and (near (e j.val) (ht _ j.property))
  by_contra bad
  have fail : ∀ᶠ v in 𝓝 z, ¬ TwoPivots S (wrenchFlat w s) (t.map e) i m v :=
    (closed_twoPivots S (wrenchFlat w s) (t.map e) i m).isOpen_compl.mem_nhds bad
  obtain ⟨O,hO,ho,hm⟩ := mem_nhds_iff.mp (keep.and (shared.and
    ((pos i gx).and ((near i ex).and ((near m ey).and fail)))))
  obtain ⟨v,hv,hvo,hst⟩ := exists_stable_in_open hz ho hm
  obtain ⟨ps,p,gi,ei,em,hbad⟩ := hO hvo
  obtain ⟨es,cs⟩ := ps (fun j => hv (e j))
  obtain ⟨es',cs'⟩ := CircuitSupport.reindex (v := v) e cs
  have eqs := es'.trans es
  apply hbad
  rw [← eqs]
  apply h.reanchor_twice hd hv hst hn cs' (Finset.map_subset_map.mpr hts)
    (by rwa [Finset.card_map]) (by rwa [eqs]) hr (by rwa [eqs]) _
    (by simp [i,e]) (ei (hv _)) g _ gi m (by simp [i,m,e]) (em (hv _))
  · intro j hj
    obtain ⟨l,hl,rfl⟩ := Finset.mem_map.mp hj
    exact (p ⟨l,hl⟩).2 (hv _)
  intro j hj
  obtain ⟨l,hl,rfl⟩ := Finset.mem_map.mp hj
  exact (p ⟨l,hl⟩).1

end LeanSolid.RigidBody.Grasping
