module

public import LeanSolid.RigidBody.GraspingPivot
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-! Moving opposite rays must both be locally confined. -/
@[expose] public section
noncomputable section
namespace LeanSolid.RigidBody.Grasping

open LeanSolid.Math Filter Set Module Submodule
open scoped Topology

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [FiniteDimensional ℝ W] {ι : Type*} [Fintype ι] {w : ι → W} {S : Set W}

omit [FiniteDimensional ℝ W] [Fintype ι] in
theorem shared_card {s d t : Finset ι} (hsp : CircuitSupport w s)
    (hts : t ⊆ s) (htd : t ⊆ d) (hp : finrank ℝ (wrenchFlat w s) = 5)
    (hr : finrank ℝ (wrenchFlat w s ⊓ wrenchFlat w d : Submodule ℝ W) = 4) :
    t.card ≤ 4 := by
  classical
  by_contra! hh
  obtain ⟨j,hj⟩ := Finset.card_pos.mp (show 0 < t.card by omega)
  have he := Finset.erase_subset j t
  exact Finset.notMem_erase j t (hsp.shared_only (he.trans hts)
    (by rw [Finset.card_erase_of_mem hj]; omega) hp (wrenchFlat_mono w (he.trans htd))
    hr (hts hj) (in_wrenchFlat w (htd hj)))

theorem LocalSpans.generic_anchors (h : LocalSpans S (contactGerm S))
    (hw : ∀ i, w i ∈ S) (hs : StableSpans S w)
    {s d t : Finset ι} (hsp : CircuitSupport w s) (hdf : CircuitSupport w d)
    (hts : t ⊆ s) (htd : t ⊆ d) (hp : finrank ℝ (wrenchFlat w s) = 5)
    (he : wrenchFlat w s ⊓ wrenchFlat w d = wrenchFlat w t)
    (ht : finrank ℝ (wrenchFlat w t) = 4)
    (hl : ∀ i ∈ t, contactGerm S (w i) = wrenchFlat w t)
    (A : Submodule ℝ W) (ha : finrank ℝ A = 2) :
    ∃ u : ι → W, (∀ i, u i ∈ S) ∧ StableSpans S u ∧ CircuitSupport u s ∧
      CircuitSupport u d ∧ wrenchFlat u s = wrenchFlat w s ∧ wrenchFlat u d = wrenchFlat w d ∧
      wrenchFlat u t = wrenchFlat w t ∧
      ∀ i j : t, i ≠ j → u i.val ∉ A ⊔ ℝ ∙ u j.val := by
  classical
  have hr : finrank ℝ (wrenchFlat w s ⊓ wrenchFlat w d : Submodule ℝ W) = 4 := by rwa [he]
  have hc : t.card = 4 := le_antisymm (shared_card hsp hts htd hp hr)
    (ht.ge.trans (rank_le_card w t))
  have hi : LinearIndependent ℝ (fun i : t => w i.val) := by
    rw [linearIndependent_iff_card_eq_finrank_span,Fintype.card_coe,Set.finrank,
      ← wrenchFlat_range,hc,ht]
  have ct : Continuous (fun u : ι → W => fun i : t => u i.val) :=
    continuous_pi fun _ => continuous_apply _
  have keep := ((hsp.persist hs).and (hdf.persist hs)).and ((ct.tendsto w).eventually hi.eventually)
  obtain ⟨O,ho,hopen,hm⟩ := mem_nhds_iff.mp keep
  obtain ⟨u,hu,huo,hst,hpair⟩ := stable_mod_plane hw hopen hm A ha
  obtain ⟨⟨hs',hd'⟩,hi'⟩ := ho huo
  obtain ⟨es,cs⟩ := hs' hu
  obtain ⟨ed,cd⟩ := hd' hu
  have et : wrenchFlat u t = wrenchFlat w t := by
    apply Submodule.eq_of_le_of_finrank_le
    · rw [← he,← es,← ed]
      exact le_inf (wrenchFlat_mono u hts) (wrenchFlat_mono u htd)
    rw [wrenchFlat_rank hi',hc,ht]
  have localrank (i : t) : 4 ≤ finrank ℝ (contactGerm S (u i.val)) := by
    have le : contactGerm S (u i.val) ≤ wrenchFlat w t := by
      rw [← he,← es,← ed]
      exact le_inf (cs.localSpans h hu hst _ (hts i.property))
        (cd.localSpans h hu hst _ (htd i.property))
    have eq : contactGerm S (u i.val) = wrenchFlat w t := by
      by_contra hne
      have hh := h.join _ (hu i.val) _ (hw i.val) (by rwa [hl _ i.property])
      rw [hl _ i.property,sup_eq_right.mpr le,ht] at hh
      omega
    rw [eq,ht]
  exact ⟨u,hu,hst,cs,cd,es,ed,et,fun i j hij =>
    hpair _ _ (fun e => hij (Subtype.ext e)) (localrank i) (localrank j)⟩

omit [Fintype ι] in
theorem no_motion_in_cone {P : Submodule ℝ W} {z q : W} {t : Finset ι}
    (hz : z ∈ TestCone S P) (hq : q ∈ TestCone S P) (hs : z ∈ S) (hn : z ≠ 0)
    (hc : t.card = 4) (ht : finrank ℝ (wrenchFlat w t) = 4)
    (ha : finrank ℝ (ℝ ∙ z ⊔ ℝ ∙ q : Submodule ℝ W) = 2)
    (hl : ℝ ∙ z ⊔ ℝ ∙ q ≤ wrenchFlat w t)
    (hp : ∀ i j : t, i ≠ j → w i.val ∉ (ℝ ∙ z ⊔ ℝ ∙ q) ⊔ ℝ ∙ w j.val)
    (g : W →L[ℝ] ℝ) (hg : ∀ i : t, 0 < g (w i.val)) (hg' : 0 < g z)
    (test : ∀ k : W →L[ℝ] ℝ, (∀ i : t, 0 < k (w i.val)) → OppositeTest S P k)
    (pivot : ∀ᶠ u in 𝓝 z, u ∈ S → ∃ i : t, PivotTest S P w t i u) :
    ¬ ChangesRay S z := by
  classical
  obtain ⟨F,h₁,h₀,rep⟩ := load_coordinates (w:=w) (t:=t) (ht.trans hc.symm)
  have hd := distinct_ratios h₁ h₀ ht ha hl hp
  have hF (i j : t) : 0 ≤ F i (w j.val) := by
    by_cases e : i = j
    · rw [e,h₁]; norm_num
    rw [h₀ i j e]
  have nn (x : W) (hx : x ∈ TestCone S P) (i : t) : 0 ≤ F i x := by
    apply test_nonnegative hx g
    intro a h
    apply test
    intro j
    exact add_pos_of_nonneg_of_pos (hF i j) (mul_pos h (hg j))
  obtain ⟨i,hi⟩ : ∃ i, F i z ≠ 0 := by
    by_contra! he
    have eq := rep z (hl (mem_sup_left (mem_span_singleton_self z)))
    exact hn (by simpa [he] using eq.symm)
  have pos (j : t) : 0 < F j z ∨ 0 < F j q := by
    by_cases e : F j z = 0
    · have ne : i ≠ j := by rintro rfl; contradiction
      right
      apply lt_of_le_of_ne (nn q hq j)
      intro eq
      exact hd i j ne hi (by rw [e,← eq,mul_zero,zero_mul])
    exact Or.inl (lt_of_le_of_ne (nn z hz j) (Ne.symm e))
  obtain ⟨j,hj⟩ := pivot.self_of_nhds hs
  obtain ⟨p,fix⟩ := fixed_pivot hz hq h₀ hF pos hd g hg hg' hj
  apply fixed_pivot_no_motion hz (F:=F) (j:=j) (fun i e => h₀ j i (Ne.symm e)) g hg hg' p
  filter_upwards [pivot,fix] with u hu hf h
  obtain ⟨k,hk⟩ := hu h
  rwa [← hf k hk]

theorem LocalSpans.cone_rigidity (hd : finrank ℝ W = 6) (h : LocalSpans S (contactGerm S))
    (hw : ∀ i, w i ∈ S) (hs : StableSpans S w) (hn : ¬ SevenAvailable S)
    {s d t : Finset ι} (hsp : CircuitSupport w s) (hdf : CircuitSupport w d)
    (hts : t ⊆ s) (htd : t ⊆ d) (hp : finrank ℝ (wrenchFlat w s) = 5)
    (he : wrenchFlat w s ⊓ wrenchFlat w d = wrenchFlat w t)
    (ht : finrank ℝ (wrenchFlat w t) = 4)
    {z q : W} (hz : z ∈ S) (hz0 : z ≠ 0) (hzT : contactGerm S z = wrenchFlat w t)
    (cz : z ∈ TestCone S (wrenchFlat w s)) (cq : q ∈ TestCone S (wrenchFlat w s))
    (ha : finrank ℝ (ℝ ∙ z ⊔ ℝ ∙ q : Submodule ℝ W) = 2)
    (hl : ℝ ∙ z ⊔ ℝ ∙ q ≤ wrenchFlat w t)
    (pair : ∀ i j : t, i ≠ j → w i.val ∉ (ℝ ∙ z ⊔ ℝ ∙ q) ⊔ ℝ ∙ w j.val) :
    ¬ ChangesRay S z := by
  classical
  have hr : finrank ℝ (wrenchFlat w s ⊓ wrenchFlat w d : Submodule ℝ W) = 4 := by rwa [he]
  have hc : t.card = 4 := le_antisymm (shared_card hsp hts htd hp hr)
    (ht.ge.trans (rank_le_card w t))
  obtain ⟨i,hi,hi'⟩ : ∃ i ∈ s, i ∉ t := by
    by_contra! hh
    have eq := Finset.Subset.antisymm (show s ⊆ t from fun _ hi => hh _ hi) hts
    rw [eq,ht] at hp
    contradiction
  obtain ⟨l,hl'⟩ := hsp.positive_except hi
  obtain ⟨g,hg,hne⟩ := separate_from_zero_near (w:=w) hz0 t l
    (fun j hj => hl' j (hts hj) (fun e => hi' (e ▸ hj)))
  have test (k : W →L[ℝ] ℝ) (hk : ∀ j : t, 0 < k (w j.val)) :
      OppositeTest S (wrenchFlat w s) k := by
    intro f ef x hx y hy a b
    exact h.residual_sign hd hw hs hn hsp hdf hts htd hc.ge hp hr f k ef
      (fun j hj hm => hk ⟨j,hsp.shared_only hts hc.ge hp (wrenchFlat_mono w htd) hr hj hm⟩)
      hx hy a b
  have pos := lt_of_le_of_ne (cz g (test g (fun j => hg _ j.property))) (Ne.symm hne)
  apply no_motion_in_cone cz cq hz hz0 hc ht ha hl pair g (fun j => hg _ j.property) pos test
  filter_upwards [eventually_contactGerm_le S z,g.continuous.continuousAt.eventually
    (lt_mem_nhds pos)] with y le gy hy
  have eq : contactGerm S y = contactGerm S z := by
    by_contra bad
    have hh := h.join _ hy _ hz bad
    rw [sup_eq_right.mpr le,hzT,ht] at hh
    omega
  obtain ⟨j,hj,p⟩ := h.insert_sign hd hw hs hn hsp hdf hts htd hc.ge hp hr hy
    (eq.trans (hzT.trans he.symm)) g hg gy
  refine ⟨⟨j,hj⟩,fun k hk hk' f ef => p f k ef hk ?_⟩
  exact fun m hm ne => hk' ⟨m,hm⟩ (fun e => ne (congrArg Subtype.val e))


theorem LocalSpans.opposite_germ_le (hd : finrank ℝ W = 6) (h : LocalSpans S (contactGerm S))
    (hc : IsPositiveSpanning (fun x : S => x.val))
    (hw : ∀ i, w i ∈ S) (hs : StableSpans S w) (hn : ¬ SevenAvailable S)
    {s d t : Finset ι} (hsp : CircuitSupport w s) (hdf : CircuitSupport w d)
    (hts : t ⊆ s) (htd : t ⊆ d) (hp : finrank ℝ (wrenchFlat w s) = 5)
    (hq : finrank ℝ (wrenchFlat w d) = 5)
    (he : wrenchFlat w s ⊓ wrenchFlat w d = wrenchFlat w t)
    (ht : finrank ℝ (wrenchFlat w t) = 4)
    (hl : ∀ i ∈ t, contactGerm S (w i) = wrenchFlat w t)
    {z : W} (hz : z ∈ S) (hz0 : z ≠ 0) (hzT : contactGerm S z = wrenchFlat w t)
    (hm : ChangesRay S z) : contactGerm S (-z) ≤ wrenchFlat w s := by
  by_contra escape
  have hr : finrank ℝ (wrenchFlat w s ⊓ wrenchFlat w d : Submodule ℝ W) = 4 := by rwa [he]
  have cover := h.cover_of_circuits hd hn hw hs hsp hdf hts htd
    (ht.ge.trans (rank_le_card w t)) hp hq hr
  have mz : z ∈ wrenchFlat w t := hzT ▸ mem_contactGerm S _ hz
  have cz := neg_mem_testCone_of_escape hd hp hc (wrenchFlat_mono w hts mz) escape
  obtain ⟨q,cq,neq⟩ := testCone_not_line hd hp hc h.rank z hz0
  have mq : q ∈ wrenchFlat w t := he ▸ testCone_shared hd hp hq cover cq
  have nq : q ≠ 0 := by rintro rfl; exact neq (zero_mem _)
  have ha : finrank ℝ (ℝ ∙ z ⊔ ℝ ∙ q : Submodule ℝ W) = 2 := by
    have hh := finrank_sup_add_finrank_inf_eq (ℝ ∙ z) (ℝ ∙ q)
    have lt : ℝ ∙ z < (ℝ ∙ z ⊔ ℝ ∙ q : Submodule ℝ W) :=
      lt_of_le_not_ge le_sup_left (fun e => neq (e (mem_sup_right (mem_span_singleton_self q))))
    have ll := Submodule.finrank_lt_finrank_of_lt lt
    rw [finrank_span_singleton hz0,finrank_span_singleton nq] at hh
    rw [finrank_span_singleton hz0] at ll
    omega
  obtain ⟨u,hu,hst,cs,cd,es,ed,et,pair⟩ := h.generic_anchors hw hs hsp hdf hts htd
    hp he ht hl _ ha
  apply h.cone_rigidity hd hu hst hn cs cd hts htd (by rwa [es])
    (by rwa [es,ed,et]) (by rwa [et]) hz hz0 (by rwa [et])
    (by rwa [es]) (q:=q) (by rwa [es]) ha _ pair hm
  rw [et]
  exact sup_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr mz)) (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr mq))

omit [Fintype ι] in
theorem LocalSpans.both_confined (hd : finrank ℝ W = 6) (h : LocalSpans S (contactGerm S))
    (hc : IsPositiveSpanning (fun x : S => x.val)) (hn : ¬ SevenAvailable S) :
    ∃ T : Submodule ℝ W, finrank ℝ T = 4 ∧
      ∀ x ≠ (0 : W), x ∈ S → -x ∈ S → ChangesRay S x → ChangesRay S (-x) →
        contactGerm S x = T ∧ contactGerm S (-x) = T := by
  classical
  obtain ⟨a,ha⟩ := exists_finite_formClosure _ hc
  obtain ⟨u,hu,hg,hs⟩ := exists_stable_grasp (S := S) (fun i => i.val.property) ha
  obtain ⟨s,d,t,hsp,hdf,hts,htd,hp,hq,he,ht,hl⟩ :=
    h.anchors hd hu hs hg (no_small_closure hd hn hu)
  have hr : finrank ℝ (wrenchFlat u s ⊓ wrenchFlat u d : Submodule ℝ W) = 4 := by rwa [he]
  have ht4 := ht.ge.trans (rank_le_card u t)
  have hr' : finrank ℝ (wrenchFlat u d ⊓ wrenchFlat u s : Submodule ℝ W) = 4 := by rwa [inf_comm]
  obtain ⟨i,hi,hi'⟩ : ∃ i ∈ s, i ∉ t := by
    by_contra! hh
    have eq := Finset.Subset.antisymm (show s ⊆ t from fun _ hi => hh _ hi) hts
    rw [eq,ht] at hp
    contradiction
  obtain ⟨g,hg'⟩ := hsp.positive_except hi
  refine ⟨_,hr,?_⟩
  intro x hx xs ns mx mn
  have hm : MovingOpposite S x := ⟨ns,mx⟩
  have h₁ := h.opposite_mem hd hu hs hn hsp hdf hts htd ht4 hp hr hm
  have h₂ := h.opposite_mem hd hu hs hn hdf hsp htd hts ht4 hq hr' hm
  obtain ⟨k,hk,hne⟩ := separate_from_zero_near (w := u) hx t g
    (fun j hj => hg' j (hts hj) (ne_of_mem_of_not_mem hj hi'))
  have both (y : W) (hy : y ∈ wrenchFlat u s) (hz : y ∈ wrenchFlat u d) (hk' : 0 < k y) :
      contactGerm S y ≤ wrenchFlat u s ⊓ wrenchFlat u d :=
    le_inf (h.positive_germ hd hu hs hn hc hsp hdf hts htd ht4 hp hr k hk hy hk')
      (h.positive_germ hd hu hs hn hc hdf hsp htd hts ht4 hq hr' k hk hz hk')
  have full (y : W) (hy : y ∈ S)
      (le : contactGerm S y ≤ wrenchFlat u s ⊓ wrenchFlat u d) :
      contactGerm S y = wrenchFlat u t := by
    rw [he] at le
    obtain ⟨j,hj⟩ := Finset.card_pos.mp (show 0 < t.card by omega)
    by_contra bad
    have hh := h.join _ hy _ (hu j) (by rwa [hl j hj])
    rw [hl j hj,sup_eq_right.mpr le,ht] at hh
    omega
  have other (y : W) (hy : y ∈ S) (ny : -y ∈ S) (nz : y ≠ 0) (my : ChangesRay S y)
      (eq : contactGerm S y = wrenchFlat u t) : contactGerm S (-y) = wrenchFlat u t :=
    full _ ny (le_inf
      (h.opposite_germ_le hd hc hu hs hn hsp hdf hts htd hp hq he ht hl hy nz eq my)
      (h.opposite_germ_le hd hc hu hs hn hdf hsp htd hts hq hp (by rwa [inf_comm])
        ht hl hy nz eq my))
  rw [he]
  rcases lt_or_gt_of_ne hne with hneg|hpos
  · have en := full _ ns (both _ (neg_mem h₁) (neg_mem h₂) (by rw [map_neg]; exact neg_pos.mpr hneg))
    exact ⟨by simpa using other _ ns (by simpa) (neg_ne_zero.mpr hx) mn en,en⟩
  have ex := full _ xs (both _ h₁ h₂ hpos)
  exact ⟨ex,other _ xs ns hx mx ex⟩

end LeanSolid.RigidBody.Grasping
