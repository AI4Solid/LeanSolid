module

public import LeanSolid.RigidBody.GraspingHalf

/-! Inserting a shared contact into a positive circuit. -/
@[expose] public section
noncomputable section
namespace LeanSolid.RigidBody.Grasping

open LeanSolid.Math Filter Set Module Submodule
open scoped Topology

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [FiniteDimensional ℝ W] {ι : Type*} [DecidableEq ι] {w : ι → W} {S : Set W}
  {L : W → Submodule ℝ W}

theorem CircuitSupport.exchange_support {s : Finset ι} (h : CircuitSupport w s)
    {i : ι} (hi : i ∉ s) (hm : w i ∈ wrenchFlat w s) :
    ∃ r : Finset ι, r ⊆ s ∧ CircuitSupport w (insert i r) := by
  classical
  obtain ⟨_,a,ha,he⟩ := h
  obtain ⟨r,hr,hl,b,hb,hz⟩ := balance_on_span w s a ha he (neg_mem hm)
  have hne : i ∉ r := fun hh => hi (hr hh)
  have heq (k) (hk : k ∈ r) : Function.update b i (1 : ℝ) k = b k :=
    Function.update_of_ne (ne_of_mem_of_not_mem hk hne) _ _
  refine ⟨r,hr,?_,Function.update b i 1,?_,?_⟩
  · rw [Finset.card_insert_of_notMem hne,← wrenchFlat_rank hl]
    exact Nat.add_le_add_right (Submodule.finrank_mono
      (wrenchFlat_mono w (Finset.subset_insert i r))) _
  · intro k hk
    rcases Finset.mem_insert.mp hk with rfl|hk
    · simp
    rw [heq k hk]
    exact hb _ hk
  rw [Finset.sum_insert hne,Finset.sum_congr rfl
    (fun k hk => congrArg (fun a : ℝ => a • w k) (heq k hk)),hz]
  simp

theorem LocalSpans.exchange {s : Finset ι} (h : LocalSpans S L)
    (hw : ∀ i, w i ∈ S) (hs : StableSpans S w)
    (hsp : CircuitSupport w s) (hp : finrank ℝ (wrenchFlat w s) = 5)
    {T : Submodule ℝ W} (ht : finrank ℝ T = 4) (hl : T ≤ wrenchFlat w s)
    {i : ι} (hi : i ∉ s) (he : L (w i) = T)
    (g : W →L[ℝ] ℝ) (hg : ∀ j ∈ s, w j ∈ T → 0 < g (w j))
    (hgi : 0 < g (w i)) :
    ∃ r : Finset ι, r ⊆ s ∧ CircuitSupport w (insert i r) ∧
      wrenchFlat w (insert i r) = wrenchFlat w s ∧ 5 ≤ r.card := by
  classical
  have hwi : w i ∈ T := he ▸ h.point _ (hw i)
  obtain ⟨r,hr,hc⟩ := hsp.exchange_support hi (hl hwi)
  have hii := Finset.mem_insert_self i r
  have hti := hc.localSpans h hw hs i hii
  rw [he] at hti
  have hlt : T < wrenchFlat w (insert i r) := by
    apply lt_of_le_not_ge hti
    intro hle
    obtain ⟨_,b,hb,hz⟩ := hc
    have hpos : 0 < g (∑ j ∈ insert i r, b j • w j) := by
      rw [map_sum]
      apply Finset.sum_pos _ ⟨i,hii⟩
      intro j hj
      rw [map_smul,smul_eq_mul]
      apply mul_pos (hb j hj)
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact hgi
      exact hg j (hr hj) (hle (in_wrenchFlat w (Finset.mem_insert_of_mem hj)))
    rw [hz,map_zero] at hpos
    exact hpos.false
  have hle : wrenchFlat w (insert i r) ≤ wrenchFlat w s := by
    apply span_le.mpr
    rintro _ ⟨j,hj,rfl⟩
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact hl hwi
    exact in_wrenchFlat w (hr hj)
  have heq := Submodule.eq_of_le_of_finrank_le hle (by
    have := Submodule.finrank_lt_finrank_of_lt hlt
    omega)
  refine ⟨r,hr,hc,heq,?_⟩
  obtain ⟨_,b,hb,hz⟩ := hc
  have hi' : i ∉ r := fun hh => hi (hr hh)
  have hm : w i ∈ wrenchFlat w r := by
    apply (Submodule.smul_mem_iff _ (hb i hii).ne').mp
    rw [Finset.sum_insert hi'] at hz
    rw [eq_neg_of_add_eq_zero_left hz]
    exact neg_mem (Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ (in_wrenchFlat w hj))
  have hh : wrenchFlat w (insert i r) ≤ wrenchFlat w r := by
    apply span_le.mpr
    rintro _ ⟨j,hj,rfl⟩
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact hm
    exact in_wrenchFlat w hj
  rw [heq] at hh
  exact hp.ge.trans ((Submodule.finrank_mono hh).trans (rank_le_card w r))

variable [Fintype ι]

/-- The entering contact can replace one of the shared generators in
the sign test. The discarded generator is independent of the test. -/
theorem LocalSpans.exchange_sign (hd : finrank ℝ W = 6) (h : LocalSpans S L)
    (hw : ∀ i, w i ∈ S) (hs : StableSpans S w) (hn : ¬ SevenAvailable S)
    {s d t : Finset ι} (hsp : CircuitSupport w s) (hdf : CircuitSupport w d)
    (hts : t ⊆ s) (htd : t ⊆ d) (ht4 : 4 ≤ t.card)
    (hp : finrank ℝ (wrenchFlat w s) = 5)
    (hr : finrank ℝ (wrenchFlat w s ⊓ wrenchFlat w d : Submodule ℝ W) = 4)
    {i : ι} (hi : i ∉ s) (he : L (w i) = wrenchFlat w s ⊓ wrenchFlat w d)
    (g : W →L[ℝ] ℝ) (hg : ∀ j ∈ t, 0 < g (w j)) (hgi : 0 < g (w i)) :
    ∃ j ∈ t, ∀ (f k : W →L[ℝ] ℝ), (∀ x, x ∈ wrenchFlat w s ↔ f x = 0) →
      0 < k (w i) → (∀ l ∈ t, l ≠ j → 0 < k (w l)) →
      ∀ x ∈ S, ∀ y ∈ S, 0 < f x → f y < 0 → k ((-f y) • x + f x • y) ≤ 0 := by
  have shared (j) (hj : j ∈ s) (hm : w j ∈ wrenchFlat w d) :=
    hsp.shared_only hts ht4 hp (wrenchFlat_mono w htd) hr hj hm
  obtain ⟨r,hrs,hc,eq,hr5⟩ := h.exchange hw hs hsp hp hr inf_le_left hi he g
    (fun j hj hm => hg _ (shared j hj hm.2)) hgi
  have h3 : 3 ≤ (t ∩ r).card := by
    have h₁ := Finset.card_union_add_card_inter t r
    have h₂ := Finset.card_le_card (Finset.union_subset hts hrs)
    have h₃ := hsp.1
    omega
  obtain ⟨j,hjt,hjr⟩ : ∃ j ∈ t, j ∉ r := by
    by_contra! hall
    have htr : t ⊆ r := fun _ hl => hall _ hl
    have hiT : w i ∈ wrenchFlat w d := (show w i ∈ wrenchFlat w s ⊓ wrenchFlat w d from
      he ▸ h.point _ (hw i)).2
    exact hi (hts (hc.shared_only (htr.trans (Finset.subset_insert i _)) ht4
      (by rwa [eq]) (wrenchFlat_mono w htd) (by rwa [eq]) (Finset.mem_insert_self _ _) hiT))
  refine ⟨j,hjt,?_⟩
  intro f k hf hk hl x hx y hy hpos hneg
  apply h.residual_sign_three hd hw hs hn hc hdf (t := t ∩ r)
    (fun _ h => Finset.mem_insert_of_mem (Finset.mem_inter.mp h).2)
    (fun _ h => htd (Finset.mem_inter.mp h).1) h3 (by rwa [eq]) (by rwa [eq])
    f k (by rwa [eq]) _ hx hy hpos hneg
  intro l hm hd'
  rcases Finset.mem_insert.mp hm with rfl|hm
  · exact hk
  exact hl l (shared l (hrs hm) hd') (ne_of_mem_of_not_mem hm hjr)

omit [DecidableEq ι] in
theorem LocalSpans.insert_sign (hd : finrank ℝ W = 6) (h : LocalSpans S (contactGerm S))
    (hw : ∀ i, w i ∈ S) (hs : StableSpans S w) (hn : ¬ SevenAvailable S)
    {s d t : Finset ι} (hsp : CircuitSupport w s) (hdf : CircuitSupport w d)
    (hts : t ⊆ s) (htd : t ⊆ d) (ht4 : 4 ≤ t.card)
    (hp : finrank ℝ (wrenchFlat w s) = 5)
    (hr : finrank ℝ (wrenchFlat w s ⊓ wrenchFlat w d : Submodule ℝ W) = 4)
    {z : W} (hz : z ∈ S) (he : contactGerm S z = wrenchFlat w s ⊓ wrenchFlat w d)
    (g : W →L[ℝ] ℝ) (hg : ∀ j ∈ t, 0 < g (w j)) (hgz : 0 < g z) :
    ∃ j ∈ t, ∀ (f k : W →L[ℝ] ℝ), (∀ x, x ∈ wrenchFlat w s ↔ f x = 0) →
      0 < k z → (∀ l ∈ t, l ≠ j → 0 < k (w l)) →
      ∀ x ∈ S, ∀ y ∈ S, 0 < f x → f y < 0 → k ((-f y) • x + f x • y) ≤ 0 := by
  classical
  by_contra! bad
  let a := fun i : Option ι => Option.elim i z w
  let e : ι ↪ Option ι := ⟨some,fun _ _ => Option.some.inj⟩
  let F := fun u : Option ι → W => u ∘ e
  have ha : ∀ i, a i ∈ S := by rintro (_|i); exact hz; exact hw i
  have hf : Continuous F := continuous_pi fun i => continuous_apply _
  have pos (k : W →L[ℝ] ℝ) (i : Option ι) (hi : 0 < k (a i)) :
      ∀ᶠ u in 𝓝 a, 0 < k (u i) :=
    ((k.continuous.comp (continuous_apply i)).tendsto a).eventually (lt_mem_nhds hi)
  have bad' : ∀ᶠ u in 𝓝 a, ∀ j : t, ∃ (f k : W →L[ℝ] ℝ),
      (∀ x, x ∈ wrenchFlat w s ↔ f x = 0) ∧ 0 < k (u none) ∧
      (∀ l : t, l.val ≠ j.val → 0 < k (u (e l.val))) ∧
      ∃ x ∈ S, ∃ y ∈ S, 0 < f x ∧ f y < 0 ∧ 0 < k ((-f y) • x + f x • y) := by
    apply eventually_all.mpr
    intro j
    obtain ⟨f,k,hf',hk,hl,rest⟩ := bad j j.property
    have hh : ∀ᶠ u in 𝓝 a, ∀ l : t, l.val ≠ j.val → 0 < k (u (e l.val)) := by
      apply eventually_all.mpr
      intro l
      by_cases hne : l.val = j.val
      · exact Eventually.of_forall fun _ h => (h hne).elim
      exact (pos k (e l.val) (hl _ l.property hne)).mono fun _ h _ => h
    filter_upwards [pos k none hk,hh] with u hu hv
    exact ⟨f,k,hf',hu,hv,rest⟩
  have good : ∀ᶠ u in 𝓝 a, ∀ j : t, 0 < g (u (e j.val)) :=
    eventually_all.mpr fun j => pos g _ (hg _ j.property)
  have keep := (hf.tendsto a).eventually ((hsp.persist hs).and (hdf.persist hs))
  have localle := ((continuous_apply none).tendsto a).eventually (eventually_contactGerm_le S z)
  obtain ⟨O,hO,ho,hm⟩ := mem_nhds_iff.mp (keep.and (localle.and
    (good.and ((pos g none hgz).and bad'))))
  obtain ⟨v,hv,ho',hst⟩ := exists_stable_in_open ha ho hm
  obtain ⟨⟨ps,pd⟩,hle,hgood,hg',hb⟩ := hO ho'
  have hv' : ∀ j, F v j ∈ S := fun j => hv _
  obtain ⟨es,cs⟩ := ps hv'
  obtain ⟨ed,cd⟩ := pd hv'
  obtain ⟨es',cs'⟩ := CircuitSupport.reindex (v := v) e cs
  obtain ⟨ed',cd'⟩ := CircuitSupport.reindex (v := v) e cd
  have eqs := es'.trans es
  have eqd := ed'.trans ed
  have eq : contactGerm S (v none) = contactGerm S z := by
    by_contra hne
    have hh := h.join _ (hv none) _ hz hne
    rw [sup_eq_right.mpr hle,he,hr] at hh
    omega
  obtain ⟨j,hj,test⟩ := h.exchange_sign hd hv hst hn cs' cd'
    (Finset.map_subset_map.mpr hts) (Finset.map_subset_map.mpr htd)
    (by rwa [Finset.card_map]) (by rwa [eqs]) (by rwa [eqs,eqd])
    (i := none) (by simp [e]) (by rw [eq,he,eqs,eqd]) g
    (by intro i hi; obtain ⟨l,hl,rfl⟩ := Finset.mem_map.mp hi; exact hgood ⟨l,hl⟩) hg'
  obtain ⟨l,hl,rfl⟩ := Finset.mem_map.mp hj
  obtain ⟨f,k,hf',hk,hl',x,hx,y,hy,h₁,h₂,hpos⟩ := hb ⟨l,hl⟩
  apply hpos.not_ge
  apply test f k (by rwa [eqs]) hk _ x hx y hy h₁ h₂
  intro i hi hne
  obtain ⟨m,hm,rfl⟩ := Finset.mem_map.mp hi
  exact hl' ⟨m,hm⟩ (fun h => hne (congrArg e h))

end LeanSolid.RigidBody.Grasping
