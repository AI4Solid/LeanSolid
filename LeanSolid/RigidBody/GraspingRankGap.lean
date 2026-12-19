module

public import LeanSolid.RigidBody.GraspingPencil
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Ring

/-! A possible obstruction to seven fingers in a family with local
dimensions three to six. It requires two five-dimensional spans sharing
four independently moving contacts in a common four-space. -/
@[expose] public section
noncomputable section
namespace LeanSolid.RigidBody.Grasping

open LeanSolid.Math Filter Set Metric Module Submodule
open scoped Topology

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [FiniteDimensional ℝ W] {ι : Type*} {w : ι → W} {S : Set W}


structure LocalSpans (S : Set W) (L : W → Submodule ℝ W) : Prop where
  rank : ∀ x ∈ S, 3 ≤ finrank ℝ (L x)
  join : ∀ x ∈ S, ∀ y ∈ S, L x ≠ L y → 5 ≤ finrank ℝ (L x ⊔ L y : Submodule ℝ W)
  meet : ∀ x ∈ S, ∀ y ∈ S, finrank ℝ (L x) = 3 → finrank ℝ (L y) = 3 →
    finrank ℝ (L x ⊔ L y : Submodule ℝ W) ≤ 5
  point : ∀ x ∈ S, x ∈ L x
  move : ∀ x ∈ S, ∀ P : Submodule ℝ W, (∀ᶠ y in 𝓝 x, y ∈ S → y ∈ P) → L x ≤ P

variable {L : W → Submodule ℝ W}

theorem LocalSpans.small (h : LocalSpans S L) (hw : ∀ i, w i ∈ S)
    {s : Finset ι} (hl : ∀ i ∈ s, L (w i) ≤ wrenchFlat w s)
    (hr : finrank ℝ (wrenchFlat w s) < 5) (i) (hi : i ∈ s) :
    wrenchFlat w s = L (w i) := by
  refine le_antisymm (span_le.mpr ?_) (hl i hi)
  rintro _ ⟨j,hj,rfl⟩
  have he : L (w j) = L (w i) := by
    by_contra hn
    exact hr.not_ge ((h.join _ (hw j) _ (hw i) hn).trans
      (Submodule.finrank_mono (sup_le (hl j hj) (hl i hi))))
  rw [← he]
  exact h.point _ (hw j)

omit [FiniteDimensional ℝ W] in
theorem CircuitSupport.localSpans (h : LocalSpans S L) (hw : ∀ i, w i ∈ S)
    (hs : StableSpans S w) {s : Finset ι} (hu : CircuitSupport w s) :
    ∀ i ∈ s, L (w i) ≤ wrenchFlat w s := by
  classical
  obtain ⟨_,a,ha,he⟩ := hu
  exact fun i hi => h.move _ (hw i) _ (stable_balanced_flat hs ha he hi)

theorem LocalSpans.shared (hd : finrank ℝ W = 6) (h : LocalSpans S L)
    (hw : ∀ i, w i ∈ S) {s d t : Finset ι}
    (hsn : s.Nonempty) (hdn : d.Nonempty)
    (hsd : ∀ i ∈ s, L (w i) ≤ wrenchFlat w s)
    (hdd : ∀ i ∈ d, L (w i) ≤ wrenchFlat w d)
    (hts : t ⊆ s) (htd : t ⊆ d)
    (heq : wrenchFlat w s ⊓ wrenchFlat w d = wrenchFlat w t)
    (hsup : wrenchFlat w s < wrenchFlat w s ⊔ wrenchFlat w d)
    (hm : finrank ℝ (wrenchFlat w d) ≤ finrank ℝ (wrenchFlat w s))
    (hlt : finrank ℝ (wrenchFlat w s) < 6) :
    finrank ℝ (wrenchFlat w s) = 5 ∧ finrank ℝ (wrenchFlat w d) = 5 ∧
      finrank ℝ (wrenchFlat w t) = 4 ∧ ∀ i ∈ t, L (w i) = wrenchFlat w t := by
  have hslt := Submodule.finrank_lt_finrank_of_lt hsup
  have hsle := Submodule.finrank_le (wrenchFlat w s ⊔ wrenchFlat w d : Submodule ℝ W)
  have hh := Submodule.finrank_sup_add_finrank_inf_eq (wrenchFlat w s) (wrenchFlat w d)
  rw [heq] at hh
  have ht (k) (hk : k ∈ t) : L (w k) ≤ wrenchFlat w t := by
    rw [← heq]
    exact le_inf (hsd k (hts hk)) (hdd k (htd hk))
  have ht' : finrank ℝ (wrenchFlat w t) < finrank ℝ (wrenchFlat w d) := by omega
  obtain ⟨i,hi⟩ := hsn
  obtain ⟨j,hj⟩ := hdn
  have hr := (h.rank _ (hw j)).trans (Submodule.finrank_mono (hdd j hj))
  have hn : t.Nonempty := by
    by_contra! he
    have hz : finrank ℝ (wrenchFlat w t) = 0 := by rw [he,wrenchFlat_range]; simp
    have h3 : finrank ℝ (wrenchFlat w s) = 3 := by omega
    have h4 : finrank ℝ (wrenchFlat w d) = 3 := by omega
    have hp := h.small hw hsd (by omega) i hi
    have hq := h.small hw hdd (by omega) j hj
    rw [hp] at h3
    rw [hq] at h4
    have h5 := h.meet _ (hw i) _ (hw j) h3 h4
    rw [← hp,← hq] at h5
    omega
  obtain ⟨k,hk⟩ := hn
  have h5 : finrank ℝ (wrenchFlat w d) = 5 := by
    by_contra hne
    have he := h.small hw hdd (by omega) k (htd hk)
    rw [he] at ht'
    exact ht'.not_ge (Submodule.finrank_mono (ht k hk))
  refine ⟨by omega,h5,by omega,fun l hl => (h.small hw ht (by omega) l hl).symm⟩

/-- Prescribe both rays crossing a hyperplane. The lifted circuit meets
it precisely in the span of the support used for compensation. -/
theorem pair_overlap {s : Finset ι} (h : CircuitSupport w s)
    {i j : ι} (hij : i ≠ j) (hi : w i ∉ wrenchFlat w s) (hj : w j ∉ wrenchFlat w s)
    {a c : ℝ} (ha : 0 < a) (hc' : 0 < c)
    (hz : a • w i + c • w j ∈ wrenchFlat w s) :
    ∃ u t : Finset ι, CircuitSupport w u ∧ i ∈ u ∧ j ∈ u ∧ t ⊆ s ∧ t ⊆ u ∧
      wrenchFlat w s ⊓ wrenchFlat w u = wrenchFlat w t ∧
      ∃ b : ι → ℝ, (∀ k ∈ t, 0 < b k) ∧
        ∑ k ∈ t, b k • w k = -(a • w i + c • w j) := by
  classical
  obtain ⟨_,b,hb,he⟩ := h
  let P := wrenchFlat w s
  let z := a • w i + c • w j
  obtain ⟨t,ht,hl,d,hpos,hsum⟩ := balance_on_span w s b hb he (P.neg_mem hz)
  have hni : i ∉ s := fun h => hi (in_wrenchFlat w h)
  have hnj : j ∉ s := fun h => hj (in_wrenchFlat w h)
  let u := insert i (insert j t)
  have htu : t ⊆ u := (Finset.subset_insert j t).trans (Finset.subset_insert i _)
  have hui : i ∈ u := Finset.mem_insert_self _ _
  have huj : j ∈ u := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  let Q := wrenchFlat w u
  let T := wrenchFlat w t
  have htp : T ≤ P := wrenchFlat_mono w ht
  have htq : T ≤ Q := wrenchFlat_mono w htu
  have hlr := Submodule.finrank_lt_finrank_of_lt (show T < Q from
    lt_of_le_not_ge htq (fun hl' => hi (htp (hl' (in_wrenchFlat w hui)))))
  have hle : Q ≤ T ⊔ (ℝ ∙ w i) := by
    have h₁ : w i ∈ T ⊔ (ℝ ∙ w i) :=
      (show (ℝ ∙ w i) ≤ T ⊔ (ℝ ∙ w i) from le_sup_right) (mem_span_singleton_self _)
    have h₂ : z ∈ T := by
      apply neg_mem_iff.mp
      rw [← hsum]
      exact Submodule.sum_mem _ fun k hk => Submodule.smul_mem _ _ (in_wrenchFlat w hk)
    have htt : T ≤ T ⊔ (ℝ ∙ w i) := le_sup_left
    apply span_le.mpr
    rintro _ ⟨k,hk,rfl⟩
    rcases Finset.mem_insert.mp hk with rfl|hk
    · exact h₁
    rcases Finset.mem_insert.mp hk with rfl|hk
    · apply (Submodule.smul_mem_iff _ hc'.ne').mp
      exact (Submodule.add_mem_iff_right _ (Submodule.smul_mem _ a h₁)).mp (htt h₂)
    exact htt (in_wrenchFlat w hk)
  have hr := Submodule.finrank_mono hle
  have hr' := Submodule.finrank_sup_add_finrank_inf_eq T (ℝ ∙ w i)
  rw [finrank_span_singleton (show w i ≠ 0 from fun h => hi (h.symm ▸ P.zero_mem))] at hr'
  have heq' : P ⊓ Q = T := by
    have ht' := Submodule.finrank_lt_finrank_of_lt
      (show P ⊓ Q < Q from lt_of_le_not_ge inf_le_right
        (fun h' => hi ((h' (in_wrenchFlat w hui)).1)))
    exact (Submodule.eq_of_le_of_finrank_le (le_inf htp htq) (by omega)).symm
  have hrk : finrank ℝ T = t.card := wrenchFlat_rank hl
  have hti : i ∉ t := fun h => hni (ht h)
  have htj : j ∉ t := fun h => hnj (ht h)
  have hin : i ∉ insert j t := by simp [hij,hti]
  let l := Function.update (Function.update d j c) i a
  have heq (k) (hk : k ∈ t) : l k = d k := by
    simp [l,Function.update_of_ne (ne_of_mem_of_not_mem hk hti),
      Function.update_of_ne (ne_of_mem_of_not_mem hk htj)]
  refine ⟨u,t,⟨?_,l,?_,?_⟩,hui,huj,ht,htu,heq',d,hpos,hsum⟩
  · change u.card ≤ finrank ℝ Q + 1
    rw [show u = insert i (insert j t) from rfl,Finset.card_insert_of_notMem hin,
      Finset.card_insert_of_notMem htj]
    omega
  · intro k hk
    simp only [u,Finset.mem_insert] at hk
    rcases hk with rfl|rfl|hk
    · simpa [l] using ha
    · simpa [l,Function.update_of_ne hij.symm] using hc'
    · rw [heq k hk]; exact hpos k hk
  · unfold u
    rw [Finset.sum_insert hin,Finset.sum_insert htj,
      Finset.sum_congr rfl (fun k hk => congrArg (fun r : ℝ => r • w k) (heq k hk)),
      hsum,← add_assoc]
    simp [l,Function.update_of_ne hij.symm]


variable [Fintype ι]

theorem LocalSpans.anchors (hd : finrank ℝ W = 6) (h : LocalSpans S L)
    (hw : ∀ i, w i ∈ S) (hs : StableSpans S w) (hc : IsFormClosure w)
    (hn : ¬ ∃ s : Finset ι, s.card ≤ 7 ∧ IsFormClosure (fun i : s => w i.val)) :
    ∃ s d t : Finset ι, CircuitSupport w s ∧ CircuitSupport w d ∧ t ⊆ s ∧ t ⊆ d ∧
      finrank ℝ (wrenchFlat w s) = 5 ∧ finrank ℝ (wrenchFlat w d) = 5 ∧
      wrenchFlat w s ⊓ wrenchFlat w d = wrenchFlat w t ∧
      finrank ℝ (wrenchFlat w t) = 4 ∧ ∀ i ∈ t, L (w i) = wrenchFlat w t := by
  classical
  have hcard := finrank_lt_card_of_formClosure hc (by omega)
  obtain ⟨j⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card ι by omega)
  obtain ⟨a,b,hj,hr,hp,he⟩ := small_balance hc j
  let C := Finset.univ.filter (fun s : Finset ι => s.Nonempty ∧ CircuitSupport w s)
  have ha : a ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨j,hj⟩,hr,b,hp,he⟩
  obtain ⟨s,hsc,hmax⟩ := Finset.exists_max_image C (fun s => finrank ℝ (wrenchFlat w s)) ⟨a,ha⟩
  obtain ⟨_,hsn,hsp⟩ := Finset.mem_filter.mp hsc
  let P := wrenchFlat w s
  by_cases htop : P = ⊤
  · obtain ⟨hr,g,hg,he⟩ := hsp
    refine (hn ⟨s,?_,closure_of_full_balance w s g hg he htop⟩).elim
    exact hr.trans (by change finrank ℝ P + 1 ≤ 7; rw [htop,finrank_top,hd])
  obtain ⟨i,hi⟩ : ∃ i, w i ∉ P := by
    by_contra! hn
    apply htop
    apply top_unique
    have hh := LinearMap.range_eq_top.mpr ((isFormClosure_iff w).mp hc).1
    rw [Fintype.range_linearCombination] at hh
    rw [← hh]
    exact span_le.mpr (range_subset_iff.mpr hn)
  obtain ⟨d,t,hdf,hid,hts,htd,heq⟩ := lift_circuit hc hsp hi
  let D := wrenchFlat w d
  have hdn : d.Nonempty := ⟨i,hid⟩
  have hm : finrank ℝ D ≤ finrank ℝ P :=
    hmax d (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hdn,hdf⟩)
  have hlt := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr htop)
  rw [finrank_top] at hlt

  have hsd := hsp.localSpans h hw hs
  have hdd := hdf.localSpans h hw hs
  have hold (r : Finset ι) (x : ι) (hx : x ∈ r) (hx' : w x ∉ P) :
      P < P ⊔ wrenchFlat w r := lt_of_le_not_ge le_sup_left (fun hh =>
        hx' (hh ((show wrenchFlat w r ≤ P ⊔ wrenchFlat w r from le_sup_right)
          (in_wrenchFlat w hx))))
  have hlt' : finrank ℝ P < 6 := by omega
  obtain ⟨hp5,hd5,ht4,ht⟩ := h.shared hd hw hsn hdn hsd hdd hts htd heq
    (hold d i hid hi) hm hlt'
  exact ⟨s,d,t,hsp,hdf,hts,htd,hp5,hd5,heq,ht4,ht⟩

omit [Fintype ι] in
theorem LocalSpans.local_residual (hd : finrank ℝ W = 6) (h : LocalSpans S L)
    (hw : ∀ i, w i ∈ S) (hs : StableSpans S w)
    (hn : ¬ ∃ s : Finset ι, s.card ≤ 7 ∧ IsFormClosure (fun i : s => w i.val))
    {s t : Finset ι} {D : Submodule ℝ W} (hsp : CircuitSupport w s)
    (hts : t ⊆ s) (htd : ∀ i ∈ t, L (w i) ≤ D) (ht4 : 3 ≤ t.card)
    (hp5 : finrank ℝ (wrenchFlat w s) = 5)
    (h4 : finrank ℝ (wrenchFlat w s ⊓ D : Submodule ℝ W) = 4)
    {x y : ι} (hne : x ≠ y) (hx : w x ∉ wrenchFlat w s) (hy : w y ∉ wrenchFlat w s)
    {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (hz : u • w x + v • w y ∈ wrenchFlat w s) :
    ∃ l : Finset ι, l ⊆ s ∧ wrenchFlat w l = wrenchFlat w s ⊓ D ∧
      ∃ b : ι → ℝ, (∀ k ∈ l, 0 < b k) ∧ ∑ k ∈ l, b k • w k = -(u • w x + v • w y) := by
  classical
  let P := wrenchFlat w s
  have hsn : s.Nonempty := Finset.card_pos.mp (by have := Finset.card_le_card hts; omega)
  have hsd := hsp.localSpans h hw hs
  have hold (r : Finset ι) (x : ι) (hx : x ∈ r) (hx' : w x ∉ P) :
      P < P ⊔ wrenchFlat w r := lt_of_le_not_ge le_sup_left (fun hh =>
        hx' (hh ((show wrenchFlat w r ≤ P ⊔ wrenchFlat w r from le_sup_right)
          (in_wrenchFlat w hx))))
  have hlt' : finrank ℝ P < 6 := by change finrank ℝ (wrenchFlat w s) < 6; omega
  have same (r : Finset ι) (hr : r ⊆ s) (hr4 : finrank ℝ (wrenchFlat w r) = 4)
      (hr' : ∀ l ∈ r, L (w l) = wrenchFlat w r) : wrenchFlat w r = P ⊓ D := by
    obtain ⟨l,hl⟩ : (r ∩ t).Nonempty := by
      have h₁ := Finset.card_union_add_card_inter r t
      have h₂ := Finset.card_le_card (Finset.union_subset hr hts)
      have h₃ := rank_le_card w r
      have h₅ := hsp.1
      exact Finset.card_pos.mp (by omega)
    have hl' := Finset.mem_inter.mp hl
    rw [← hr' l hl'.1]
    exact Submodule.eq_of_le_of_finrank_le (le_inf (hsd l (hts hl'.2)) (htd l hl'.2))
      (by rw [hr' l hl'.1,hr4]; exact h4.le)
  obtain ⟨r,l,hf,hx',hy',hl,hl',he,hbal⟩ := pair_overlap hsp hne hx hy hu hv hz
  have hrn : r.Nonempty := ⟨x,hx'⟩
  have hmr : finrank ℝ (wrenchFlat w r) ≤ finrank ℝ (wrenchFlat w s) := by
    by_contra! hgt
    have top : wrenchFlat w r = ⊤ := Submodule.eq_of_le_of_finrank_le le_top
      (by rw [finrank_top]; omega)
    obtain ⟨hr,b,hb,he'⟩ := hf
    exact hn ⟨r,hr.trans (by rw [top,finrank_top,hd]),closure_of_full_balance w r b hb he' top⟩
  obtain ⟨_,_,hl4,hlv⟩ := h.shared hd hw hsn hrn hsd (hf.localSpans h hw hs)
    hl hl' he (hold r x hx' hx) hmr hlt'
  exact ⟨l,hl,same l hl hl4 hlv,hbal⟩

omit [Fintype ι] in
theorem LocalSpans.anchor_residual (hd : finrank ℝ W = 6) (h : LocalSpans S L)
    (hw : ∀ i, w i ∈ S) (hs : StableSpans S w)
    (hn : ¬ ∃ s : Finset ι, s.card ≤ 7 ∧ IsFormClosure (fun i : s => w i.val))
    {s d t : Finset ι} (hsp : CircuitSupport w s) (hdf : CircuitSupport w d)
    (hts : t ⊆ s) (htd : t ⊆ d) (ht4 : 3 ≤ t.card)
    (hp5 : finrank ℝ (wrenchFlat w s) = 5)
    (h4 : finrank ℝ (wrenchFlat w s ⊓ wrenchFlat w d : Submodule ℝ W) = 4)
    {x y : ι} (hne : x ≠ y) (hx : w x ∉ wrenchFlat w s) (hy : w y ∉ wrenchFlat w s)
    {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (hz : u • w x + v • w y ∈ wrenchFlat w s) :
    ∃ l : Finset ι, l ⊆ s ∧ wrenchFlat w l = wrenchFlat w s ⊓ wrenchFlat w d ∧
      ∃ b : ι → ℝ, (∀ k ∈ l, 0 < b k) ∧ ∑ k ∈ l, b k • w k = -(u • w x + v • w y) := by
  exact h.local_residual hd hw hs hn hsp hts
    (fun i hi => hdf.localSpans h hw hs i (htd hi)) ht4 hp5 h4 hne hx hy hu hv hz

omit [Fintype ι] in
theorem LocalSpans.cover_anchors (hd : finrank ℝ W = 6) (h : LocalSpans S L)
    (hw : ∀ i, w i ∈ S) (hs : StableSpans S w)
    (hn : ¬ ∃ s : Finset ι, s.card ≤ 7 ∧ IsFormClosure (fun i : s => w i.val))
    {s d t : Finset ι} (hsp : CircuitSupport w s) (hdf : CircuitSupport w d)
    (hts : t ⊆ s) (htd : t ⊆ d) (ht4 : 4 ≤ t.card)
    (hp5 : finrank ℝ (wrenchFlat w s) = 5) (hd5 : finrank ℝ (wrenchFlat w d) = 5)
    (h4 : finrank ℝ (wrenchFlat w s ⊓ wrenchFlat w d : Submodule ℝ W) = 4) :
    ∀ i, w i ∈ wrenchFlat w s ∨ w i ∈ wrenchFlat w d := by
  classical
  let P := wrenchFlat w s
  let D := wrenchFlat w d
  have cross (x y : ι) (hne : x ≠ y) (hx : w x ∉ P) (hy : w y ∉ P)
      (u v : ℝ) (hu : 0 < u) (hv : 0 < v) (hz : u • w x + v • w y ∈ P) :
      w x ∈ D ↔ w y ∈ D := by
    obtain ⟨l,_,hl,b,_,he⟩ := h.anchor_residual hd hw hs hn hsp hdf hts htd (by omega)
      hp5 h4 hne hx hy hu hv hz
    have hz' : u • w x + v • w y ∈ P ⊓ D := by
      change _ ∈ wrenchFlat w s ⊓ wrenchFlat w d
      rw [← hl]
      apply neg_mem_iff.mp
      rw [← he]
      exact Submodule.sum_mem _ fun k hk => Submodule.smul_mem _ _ (in_wrenchFlat w hk)
    constructor
    · intro hh
      exact (Submodule.smul_mem_iff D hv.ne').mp
        ((Submodule.add_mem_iff_right D (D.smul_mem u hh)).mp hz'.2)
    · intro hh
      exact (Submodule.smul_mem_iff D hu.ne').mp
        ((Submodule.add_mem_iff_left D (D.smul_mem v hh)).mp hz'.2)
  have ht0 : P < ⊤ := lt_top_of_finrank_lt_finrank (by rw [hd]; exact lt_of_eq_of_lt hp5 (by decide))
  obtain ⟨f,hf,hker⟩ := P.exists_dual_map_eq_bot_of_lt_top ht0 inferInstance
  have hle : P ≤ LinearMap.ker f := by
    intro x hx
    rw [LinearMap.mem_ker,← Submodule.mem_bot ℝ,← hker]
    exact ⟨x,hx,rfl⟩
  have hlt : LinearMap.ker f < ⊤ := lt_top_iff_ne_top.mpr
    (fun he => hf (LinearMap.ker_eq_top.mp he))
  have hr := Submodule.finrank_lt_finrank_of_lt hlt
  rw [finrank_top] at hr
  change finrank ℝ P = 5 at hp5
  have eq := Submodule.eq_of_le_of_finrank_le hle (by omega)

  have opp (x y) (hx : 0 < f (w x)) (hy : f (w y) < 0) : w x ∈ D ↔ w y ∈ D := by
    apply cross x y _ _ _ (-f (w y)) (f (w x)) (neg_pos.mpr hy) hx
    · rw [eq,LinearMap.mem_ker,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
      ring
    · intro hxy; subst x; exact hx.not_ge hy.le
    · rw [eq,LinearMap.mem_ker]; exact hx.ne'
    · rw [eq,LinearMap.mem_ker]; exact hy.ne
  obtain ⟨i,hid,hi⟩ : ∃ i ∈ d, w i ∉ P := by
    by_contra! hh
    have hl : D ≤ P := span_le.mpr (by rintro _ ⟨i,hi,rfl⟩; exact hh i hi)
    rw [inf_eq_right.mpr hl,hd5] at h4
    contradiction
  have hfi : f (w i) ≠ 0 := by rw [eq,LinearMap.mem_ker] at hi; exact hi
  obtain ⟨_,b,hb,hz⟩ := hdf
  have pos (g : W →ₗ[ℝ] ℝ) (hg : g (w i) ≠ 0) : ∃ k ∈ d, 0 < g (w k) := by
    by_contra! hh
    have hm := congrArg g hz
    simp only [map_sum,map_smul,smul_eq_mul,map_zero] at hm
    exact (Finset.sum_neg' (fun k hk => mul_nonpos_of_nonneg_of_nonpos (hb k hk).le (hh k hk))
      ⟨i,hid,mul_neg_of_pos_of_neg (hb i hid) (lt_of_le_of_ne (hh i hid) hg)⟩).ne hm
  obtain ⟨k,hkd,hk⟩ := pos f hfi
  obtain ⟨l,hld,hl⟩ := pos (-f) (neg_ne_zero.mpr hfi)
  rw [LinearMap.neg_apply,neg_pos] at hl
  intro x
  apply or_iff_not_imp_left.mpr
  intro hx
  change w x ∉ P at hx
  rw [eq,LinearMap.mem_ker] at hx
  rcases lt_or_gt_of_ne hx with h₁|h₁
  · exact (opp k x hk h₁).mp (in_wrenchFlat w hkd)
  · exact (opp x l h₁ hl).mpr (in_wrenchFlat w hld)

theorem LocalSpans.obstruction (hd : finrank ℝ W = 6) (h : LocalSpans S L)
    (hw : ∀ i, w i ∈ S) (hs : StableSpans S w) (hc : IsFormClosure w)
    (hn : ¬ ∃ s : Finset ι, s.card ≤ 7 ∧ IsFormClosure (fun i : s => w i.val)) :
    ∃ P Q : Submodule ℝ W, finrank ℝ P = 5 ∧ finrank ℝ Q = 5 ∧
      finrank ℝ (P ⊓ Q : Submodule ℝ W) = 4 ∧ (∀ i, w i ∈ P ∨ w i ∈ Q) ∧
      ∃ t : Finset ι, wrenchFlat w t = P ⊓ Q ∧ ∀ i ∈ t, L (w i) = P ⊓ Q := by
  obtain ⟨s,d,t,hsp,hdf,hts,htd,hp,hd',he,ht,hl⟩ := h.anchors hd hw hs hc hn
  have hr : finrank ℝ (wrenchFlat w s ⊓ wrenchFlat w d : Submodule ℝ W) = 4 := by rwa [he]
  exact ⟨_,_,hp,hd',hr,h.cover_anchors hd hw hs hn hsp hdf hts htd
    (ht.ge.trans (rank_le_card w t)) hp hd' hr,t,he.symm,fun i hi => (hl i hi).trans he.symm⟩

/-- Excluding local rank four suffices. A family may freely mix planar
faces, spherical patches and contacts with local rank at least five. -/
theorem seven_without_four_flat (hd : finrank ℝ W = 6) (h : LocalSpans S L)
    (hn : ∀ x ∈ S, finrank ℝ (L x) ≠ 4)
    (hc : IsPositiveSpanning (fun x : S => x.val)) :
    ∃ u : Fin 7 → W, (∀ i, u i ∈ S) ∧ IsFormClosure u := by
  classical
  obtain ⟨t,ht⟩ := exists_finite_formClosure _ hc
  obtain ⟨u,hu,hg,hs⟩ := exists_stable_grasp (S := S) (fun i => i.val.property) ht
  have hh : ∃ a : Finset t, a.card ≤ 7 ∧ IsFormClosure (fun i : a => u i.val) := by
    by_contra hne
    obtain ⟨P,Q,_,_,hr,_,s,he,hl⟩ := h.obstruction hd hu hs hg hne
    have hn' : s.Nonempty := by
      by_contra! he'
      have hh' := rank_le_card u s
      rw [he,hr] at hh'
      simp [he'] at hh'
    obtain ⟨i,hi⟩ := hn'
    exact hn _ (hu i) (by rw [hl i hi,hr])
  obtain ⟨a,ha,hclose⟩ := hh
  have hl := finrank_lt_card_of_formClosure hclose (by omega)
  have eq : Fintype.card a = 7 := by rw [Fintype.card_coe] at hl ⊢; omega
  let e := (Fintype.equivFinOfCardEq eq).symm
  refine ⟨fun j => u (e j).val,fun j => hu _,?_⟩
  intro x
  obtain ⟨f,hf,hz⟩ := hclose x
  refine ⟨fun j => f (e j),fun j => hf _,?_⟩
  rw [Fintype.linearCombination_apply] at hz ⊢
  exact (e.sum_comp (fun j => f j • u j.val)).trans hz





end LeanSolid.RigidBody.Grasping
