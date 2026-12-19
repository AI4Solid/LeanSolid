module

public import LeanSolid.RigidBody.GraspingTie

/-! Exchanging a shared contact while retaining the data needed for a second exchange. -/
@[expose] public section
noncomputable section
namespace LeanSolid.RigidBody.Grasping

open LeanSolid.Math Filter Set Module Submodule
open scoped Topology

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [FiniteDimensional ℝ W] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {w : ι → W} {S : Set W} {T : Submodule ℝ W}

theorem LocalSpans.reanchor (hd : finrank ℝ W = 6) (h : LocalSpans S (contactGerm S))
    (hw : ∀ i, w i ∈ S) (hs : StableSpans S w) (hn : ¬ SevenAvailable S)
    {s t : Finset ι} (hsp : CircuitSupport w s) (hts : t ⊆ s) (ht4 : 4 ≤ t.card)
    (hp : finrank ℝ (wrenchFlat w s) = 5)
    (hr : finrank ℝ T = 4) (hle : T ≤ wrenchFlat w s)
    (ht : ∀ j ∈ t, contactGerm S (w j) = T)
    {i : ι} (hi : i ∉ s) (he : contactGerm S (w i) = T)
    (g : W →L[ℝ] ℝ) (hg : ∀ j ∈ t, 0 < g (w j)) (hgi : 0 < g (w i)) :
    ∃ j : t, PivotTest S (wrenchFlat w s) w t j (w i) ∧
      ∃ r u : Finset ι, CircuitSupport w r ∧ r ⊆ insert i s ∧
        wrenchFlat w r = wrenchFlat w s ∧ u ⊆ r ∧ 4 ≤ u.card ∧
        u = insert i (t.erase j.val) ∧ ∀ l ∈ u, contactGerm S (w l) = T := by
  have hT : wrenchFlat w t ≤ T := by
    apply span_le.mpr
    rintro _ ⟨j,hj,rfl⟩
    rw [← ht j hj]
    exact mem_contactGerm S _ (hw j)
  have hr' : finrank ℝ (wrenchFlat w s ⊓ T : Submodule ℝ W) = 4 := by
    rwa [inf_eq_right.mpr hle]
  have shared := fun j hj hm => hsp.shared_only hts ht4 hp hT hr' (j:=j) hj hm
  obtain ⟨r,hrs,hc,eq,hr5⟩ := h.exchange hw hs hsp hp hr hle hi he g
    (fun j hj hm => hg _ (shared j hj hm)) hgi
  have h3 : 3 ≤ (t ∩ r).card := by
    have h₁ := Finset.card_union_add_card_inter t r
    have h₂ := Finset.card_le_card (Finset.union_subset hts hrs)
    have h₃ := hsp.1
    omega
  obtain ⟨j,hjt,hjr⟩ : ∃ j ∈ t, j ∉ r := by
    by_contra! hall
    have htr : t ⊆ r := fun _ hl => hall _ hl
    have hiT : w i ∈ T := he ▸ mem_contactGerm S _ (hw i)
    exact hi (hts (hc.shared_only (htr.trans (Finset.subset_insert i _)) ht4
      (by rwa [eq]) hT (by rwa [eq]) (Finset.mem_insert_self _ _) hiT))
  have er : t.erase j = t ∩ r := by
    apply Finset.eq_of_subset_of_card_le
    · intro l hl
      obtain ⟨ne,hl'⟩ := Finset.mem_erase.mp hl
      by_contra bad
      have hlt : t ∩ r ⊂ t.erase j := ⟨fun k hk =>
        Finset.mem_erase.mpr ⟨ne_of_mem_of_not_mem (Finset.mem_inter.mp hk).2 hjr,
          (Finset.mem_inter.mp hk).1⟩,fun e => bad (e hl)⟩
      have h₁ := Finset.card_lt_card hlt
      have h₂ := Finset.card_union_add_card_inter t r
      have h₃ := Finset.card_le_card (Finset.union_subset hts hrs)
      have h₄ := hsp.1
      rw [Finset.card_erase_of_mem hjt] at h₁
      omega
    exact Finset.card_le_card fun k hk =>
      Finset.mem_erase.mpr ⟨ne_of_mem_of_not_mem (Finset.mem_inter.mp hk).2 hjr,
        (Finset.mem_inter.mp hk).1⟩
  refine ⟨⟨j,hjt⟩,?_,insert i r,insert i (t ∩ r),hc,Finset.insert_subset_insert i hrs,eq,
    Finset.insert_subset_insert i Finset.inter_subset_right,?_,by rw [er],?_⟩
  · intro k hk hl f hf x hx y hy a b
    apply h.local_sign hd hw hs hn hc (t:=t ∩ r) (D:=T)
      (fun _ h => Finset.mem_insert_of_mem (Finset.mem_inter.mp h).2) _ h3
      (by rwa [eq]) (by rwa [eq]) f k (by rwa [eq]) _ hx hy a b
    · intro l hl'
      rw [← ht l (Finset.mem_inter.mp hl').1]
      exact eventually_contactGerm S _
    · intro l hm hm'
      rcases Finset.mem_insert.mp hm with rfl|hm
      · exact hk
      exact hl ⟨l,shared l (hrs hm) hm'⟩ (fun e => ne_of_mem_of_not_mem hm hjr (congrArg Subtype.val e))
  · rw [Finset.card_insert_of_notMem (fun hh => hi (hrs (Finset.mem_inter.mp hh).2))]
    omega
  intro l hl
  rcases Finset.mem_insert.mp hl with rfl|hm
  · exact he
  exact ht l (Finset.mem_inter.mp hm).1

/-- The first discarded index can be chosen before the second test functional. -/
theorem LocalSpans.reanchor_twice (hd : finrank ℝ W = 6) (h : LocalSpans S (contactGerm S))
    (hw : ∀ i, w i ∈ S) (hs : StableSpans S w) (hn : ¬ SevenAvailable S)
    {s t : Finset ι} (hsp : CircuitSupport w s) (hts : t ⊆ s) (ht4 : 4 ≤ t.card)
    (hp : finrank ℝ (wrenchFlat w s) = 5)
    (hr : finrank ℝ T = 4) (hle : T ≤ wrenchFlat w s)
    (ht : ∀ j ∈ t, contactGerm S (w j) = T)
    {i : ι} (hi : i ∉ s) (he : contactGerm S (w i) = T)
    (g : W →L[ℝ] ℝ) (hg : ∀ j ∈ t, 0 < g (w j)) (hgi : 0 < g (w i)) :
    ∀ m ∉ insert i s, contactGerm S (w m) = T →
    ∃ j : t, PivotTest S (wrenchFlat w s) w t j (w i) ∧
      ∀ k : W →L[ℝ] ℝ, 0 < k (w i) → 0 < k (w m) →
      (∀ l : t, l ≠ j → 0 < k (w l.val)) →
      ∃ a : (insert i (t.erase j.val) : Finset ι),
        PivotTest S (wrenchFlat w s) w (insert i (t.erase j.val)) a (w m) := by
  intro m hm em
  obtain ⟨j,p,r,u,cr,rs,eq,ur,hu,eu,hl⟩ :=
    h.reanchor hd hw hs hn hsp hts ht4 hp hr hle ht hi he g hg hgi
  subst u
  refine ⟨j,p,?_⟩
  intro k ki km kt
  have pos : ∀ l ∈ insert i (t.erase j.val), 0 < k (w l) := by
    intro l hmem
    rcases Finset.mem_insert.mp hmem with rfl|hmem
    · exact ki
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hmem
    exact kt ⟨l,mem⟩ (fun e => ne (congrArg Subtype.val e))
  obtain ⟨a,pa,_⟩ := h.reanchor hd hw hs hn cr ur hu (by rwa [eq]) hr
    (by rwa [eq]) hl (i:=m) (fun e => hm (rs e)) em k pos km
  rw [eq] at pa
  exact ⟨a,pa⟩

end LeanSolid.RigidBody.Grasping
