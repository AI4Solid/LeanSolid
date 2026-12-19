module

public import LeanSolid.RigidBody.GraspingAnchor
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-! A separating inequality for opposite contacts across a fixed hyperplane. -/
@[expose] public section
noncomputable section
namespace LeanSolid.RigidBody.Grasping

open LeanSolid.Math Filter Set Module Submodule
open scoped Topology

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [FiniteDimensional ℝ W] {ι : Type*} [Fintype ι] {w : ι → W} {S : Set W}
  {L : W → Submodule ℝ W}

theorem LocalSpans.local_sign (hd : finrank ℝ W = 6) (h : LocalSpans S L)
    (hw : ∀ i, w i ∈ S) (hs : StableSpans S w) (hn : ¬ SevenAvailable S)
    {s t : Finset ι} {D : Submodule ℝ W} (hsp : CircuitSupport w s)
    (hts : t ⊆ s) (htd : ∀ i ∈ t, ∀ᶠ y in 𝓝 (w i), y ∈ S → y ∈ D) (ht4 : 3 ≤ t.card)
    (hp5 : finrank ℝ (wrenchFlat w s) = 5)
    (h4 : finrank ℝ (wrenchFlat w s ⊓ D : Submodule ℝ W) = 4)
    (f g : W →L[ℝ] ℝ) (hf : ∀ x, x ∈ wrenchFlat w s ↔ f x = 0)
    (hg : ∀ i ∈ s, w i ∈ D → 0 < g (w i))
    {x y : W} (hx : x ∈ S) (hy : y ∈ S) (ha : 0 < f x) (hb : f y < 0) :
    g ((-f y) • x + f x • y) ≤ 0 := by
  classical
  by_contra! bad
  let j : ι ↪ ι ⊕ Bool := ⟨Sum.inl,fun _ _ => Sum.inl.inj⟩
  let a : ι ⊕ Bool := Sum.inr true
  let b : ι ⊕ Bool := Sum.inr false
  let z : ι ⊕ Bool → W := Sum.elim w (fun k => if k then x else y)
  have hz : ∀ i, z i ∈ S := by
    rintro (i|(_|_))
    · exact hw i
    · exact hy
    · exact hx
  let F := fun u : ι ⊕ Bool → W => u ∘ j
  have hF : Continuous F := continuous_pi fun i => continuous_apply _
  have hg' : ∀ᶠ v in 𝓝 w, ∀ i : s, v i.val ∈ D → 0 < g (v i.val) := by
    apply eventually_all.mpr
    intro i
    by_cases hi : w i.val ∈ D
    · exact (((g.continuous.comp (continuous_apply i.val)).tendsto w).eventually
        (lt_mem_nhds (hg _ i.property hi))).mono fun _ hp _ => hp
    filter_upwards [((continuous_apply i.val).tendsto w).eventually
      ((D).isClosed_of_finiteDimensional.isOpen_compl.mem_nhds hi)] with v hv hmem
    exact (hv hmem).elim
  have ha' : ∀ᶠ v in 𝓝 z, 0 < f (v a) :=
    (f.continuous.comp (continuous_apply a)).continuousAt.eventually (lt_mem_nhds ha)
  have hb' : ∀ᶠ v in 𝓝 z, f (v b) < 0 :=
    (f.continuous.comp (continuous_apply b)).continuousAt.eventually (gt_mem_nhds hb)
  have hbad : ∀ᶠ v in 𝓝 z, 0 < g ((-f (v b)) • v a + f (v a) • v b) := by
    have cont : Continuous (fun v : ι ⊕ Bool → W => g ((-f (v b)) • v a + f (v a) • v b)) := by
      fun_prop
    exact (cont.tendsto z).eventually (lt_mem_nhds bad)
  have near : ∀ᶠ u in 𝓝 w, ∀ i : t, ∀ᶠ y in 𝓝 (u i.val), y ∈ S → y ∈ D :=
    eventually_all.mpr fun i => ((continuous_apply i.val).tendsto w).eventually
      (eventually_eventually_nhds.mpr (htd _ i.property))
  have keep := (hF.tendsto z).eventually (((hsp.persist hs).and near).and hg')
  obtain ⟨O,hO,ho,hm⟩ := mem_nhds_iff.mp (keep.and (ha'.and (hb'.and hbad)))
  obtain ⟨v,hv,hvo,hst⟩ := exists_stable_in_open hz ho hm
  obtain ⟨⟨⟨ps,pd⟩,pg⟩,va,vb,vg⟩ := hO hvo
  have hv' : ∀ i, F v i ∈ S := fun i => hv (j i)
  obtain ⟨es,cs⟩ := ps hv'
  obtain ⟨es',cs'⟩ := CircuitSupport.reindex (v := v) j cs
  have eqs := es'.trans es
  have hz' : (-f (v b)) • v a + f (v a) • v b ∈ wrenchFlat v (s.map j) := by
    rw [eqs,hf,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    ring
  obtain ⟨l,hl,he,r,hr,hsum⟩ := h.local_residual hd hv hst (no_small_closure hd hn hv)
    (D := D) cs' (Finset.map_subset_map.mpr hts) (by
      intro k hk
      obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hk
      exact h.move _ (hv _) D (pd ⟨i,hi⟩))
    (by rwa [Finset.card_map]) (by rwa [eqs]) (by rwa [eqs])
    (x := a) (y := b) (by simp [a,b]) (by rw [eqs,hf]; exact va.ne')
    (by rw [eqs,hf]; exact vb.ne) (neg_pos.mpr vb) va hz'
  have hg0 : 0 ≤ g (∑ k ∈ l, r k • v k) := by
    rw [map_sum]
    apply Finset.sum_nonneg
    intro k hk
    have hd' : v k ∈ D := by
      have hi := in_wrenchFlat v hk
      rw [he] at hi
      exact hi.2
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp (hl hk)
    rw [map_smul,smul_eq_mul]
    exact (mul_pos (hr _ hk) (pg ⟨i,hi⟩ hd')).le
  rw [hsum,map_neg,neg_nonneg] at hg0
  exact vg.not_ge hg0

theorem LocalSpans.residual_sign_three (hd : finrank ℝ W = 6) (h : LocalSpans S L)
    (hw : ∀ i, w i ∈ S) (hs : StableSpans S w) (hn : ¬ SevenAvailable S)
    {s d t : Finset ι} (hsp : CircuitSupport w s) (hdf : CircuitSupport w d)
    (hts : t ⊆ s) (htd : t ⊆ d) (ht4 : 3 ≤ t.card)
    (hp5 : finrank ℝ (wrenchFlat w s) = 5)
    (h4 : finrank ℝ (wrenchFlat w s ⊓ wrenchFlat w d : Submodule ℝ W) = 4)
    (f g : W →L[ℝ] ℝ) (hf : ∀ x, x ∈ wrenchFlat w s ↔ f x = 0)
    (hg : ∀ i ∈ s, w i ∈ wrenchFlat w d → 0 < g (w i))
    {x y : W} (hx : x ∈ S) (hy : y ∈ S) (ha : 0 < f x) (hb : f y < 0) :
    g ((-f y) • x + f x • y) ≤ 0 := by
  classical
  obtain ⟨_,a,hp,he⟩ := hdf
  exact h.local_sign hd hw hs hn hsp hts
    (fun i hi => stable_balanced_flat hs hp he (htd hi)) ht4 hp5 h4 f g hf hg hx hy ha hb

theorem LocalSpans.residual_sign (hd : finrank ℝ W = 6) (h : LocalSpans S L)
    (hw : ∀ i, w i ∈ S) (hs : StableSpans S w) (hn : ¬ SevenAvailable S)
    {s d t : Finset ι} (hsp : CircuitSupport w s) (hdf : CircuitSupport w d)
    (hts : t ⊆ s) (htd : t ⊆ d) (ht4 : 4 ≤ t.card)
    (hp5 : finrank ℝ (wrenchFlat w s) = 5)
    (h4 : finrank ℝ (wrenchFlat w s ⊓ wrenchFlat w d : Submodule ℝ W) = 4)
    (f g : W →L[ℝ] ℝ) (hf : ∀ x, x ∈ wrenchFlat w s ↔ f x = 0)
    (hg : ∀ i ∈ s, w i ∈ wrenchFlat w d → 0 < g (w i))
    {x y : W} (hx : x ∈ S) (hy : y ∈ S) (ha : 0 < f x) (hb : f y < 0) :
    g ((-f y) • x + f x • y) ≤ 0 := by
  exact h.residual_sign_three hd hw hs hn hsp hdf hts htd (by omega) hp5 h4 f g hf hg hx hy ha hb

omit [Fintype ι] in
theorem CircuitSupport.positive_except {s : Finset ι} (h : CircuitSupport w s)
    {i : ι} (hi : i ∈ s) :
    ∃ g : W →L[ℝ] ℝ, ∀ j ∈ s, j ≠ i → 0 < g (w j) := by
  classical
  obtain ⟨hr,b,hb,he⟩ := h
  let t := s.erase i
  have hm : w i ∈ wrenchFlat w t := by
    have hh : ∑ j ∈ t, b j • w j = -(b i • w i) :=
      eq_neg_of_add_eq_zero_left ((Finset.sum_erase_add _ _ hi).trans he)
    have hmem : -(b i • w i) ∈ wrenchFlat w t := by
      rw [← hh]
      exact Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ (in_wrenchFlat w hj)
    exact (Submodule.smul_mem_iff _ (hb i hi).ne').mp (neg_mem_iff.mp hmem)
  have hl : wrenchFlat w s ≤ wrenchFlat w t := by
    apply span_le.mpr
    rintro _ ⟨j,hj,rfl⟩
    by_cases hji : j = i
    · rwa [hji]
    exact in_wrenchFlat w (Finset.mem_erase.mpr ⟨hji,hj⟩)
  let u := fun j : t => w j.val
  have hu : LinearIndependent ℝ u := by
    rw [linearIndependent_iff_card_eq_finrank_span,Fintype.card_coe]
    unfold u
    rw [Set.finrank,← wrenchFlat_range]
    have hh := rank_le_card w t
    have hle := Submodule.finrank_mono hl
    have ht : t.card = s.card - 1 := Finset.card_erase_of_mem hi
    omega
  obtain ⟨f,hf⟩ := (Finsupp.linearCombination ℝ u).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hu)
  let g := (Finsupp.linearCombination ℝ (fun _ : t => (1 : ℝ))).comp f
  refine ⟨g.toContinuousLinearMap,?_⟩
  intro j hj hji
  let k : t := ⟨j,Finset.mem_erase.mpr ⟨hji,hj⟩⟩
  have he' : f (u k) = Finsupp.single k 1 := by
    simpa using DFunLike.congr_fun hf (Finsupp.single k 1)
  change 0 < g (u k)
  simp [g,he']

/- If every functional in an open set has a local maximum along a
two-sided curve, its velocity must vanish. -/
omit [FiniteDimensional ℝ W] in
theorem zero_velocity_of_open_max {z : ℝ → W} {v : W} (hz : HasDerivAt z v 0)
    (g : W →L[ℝ] ℝ)
    (hm : ∀ᶠ k in 𝓝 g, ∀ᶠ t in 𝓝 (0 : ℝ), k (z t) ≤ k (z 0)) :
    v = 0 := by
  have hh : ∀ᶠ k in 𝓝 g, k v = 0 := by
    filter_upwards [hm] with k hk
    exact IsLocalMax.hasDerivAt_eq_zero (f := fun t => k (z t)) hk
      (k.hasFDerivAt.comp_hasDerivAt 0 hz)
  by_contra hv
  obtain ⟨l,_,hl⟩ := exists_dual_vector ℝ v (norm_ne_zero_iff.mpr hv)
  have hc : Continuous (fun t : ℝ => g + t • l) := by fun_prop
  have ht : Tendsto (fun t : ℝ => g + t • l) (𝓝[≠] 0) (𝓝 g) := by
    simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))
  obtain ⟨t,hk,hne⟩ := ((ht.eventually hh).and self_mem_nhdsWithin).exists
  change g v + t • l v = 0 at hk
  simp only [hh.self_of_nhds,
    zero_add,smul_eq_mul,hl] at hk
  exact (mul_ne_zero (show t ≠ 0 from hne) (norm_ne_zero_iff.mpr hv)) hk

theorem LocalSpans.opposite_deriv (hd : finrank ℝ W = 6) (h : LocalSpans S L)
    (hw : ∀ i, w i ∈ S) (hs : StableSpans S w) (hn : ¬ SevenAvailable S)
    {s d t : Finset ι} (hsp : CircuitSupport w s) (hdf : CircuitSupport w d)
    (hts : t ⊆ s) (htd : t ⊆ d) (ht4 : 4 ≤ t.card)
    (hp5 : finrank ℝ (wrenchFlat w s) = 5)
    (h4 : finrank ℝ (wrenchFlat w s ⊓ wrenchFlat w d : Submodule ℝ W) = 4)
    (f : W →L[ℝ] ℝ) (hf : ∀ x, x ∈ wrenchFlat w s ↔ f x = 0)
    {x : W} (hx : 0 < f x) (hy : -x ∈ S)
    {z : ℝ → W} {v : W} (hz : HasDerivAt z v 0) (h0 : z 0 = x)
    (hm : ∀ᶠ u in 𝓝 (0 : ℝ), z u ∈ S) : v ∈ ℝ ∙ x := by
  classical
  obtain ⟨i,hi,hi'⟩ : ∃ i ∈ s, w i ∉ wrenchFlat w d := by
    by_contra! hh
    have hl : wrenchFlat w s ≤ wrenchFlat w d := span_le.mpr
      (by rintro _ ⟨i,hi,rfl⟩; exact hh i hi)
    rw [inf_eq_left.mpr hl,hp5] at h4
    contradiction
  obtain ⟨g,hg⟩ := hsp.positive_except hi
  have hpos : ∀ᶠ k : W →L[ℝ] ℝ in 𝓝 g, ∀ j : s, w j.val ∈ wrenchFlat w d → 0 < k (w j.val) := by
    apply eventually_all.mpr
    intro j
    by_cases hj : w j.val ∈ wrenchFlat w d
    · have hj' : j.val ≠ i := fun he => hi' (he ▸ hj)
      have hc : Continuous (fun k : W →L[ℝ] ℝ => k (w j.val)) := by fun_prop
      exact ((hc.tendsto g).eventually (lt_mem_nhds (hg _ j.property hj'))).mono fun _ hk _ => hk
    exact Eventually.of_forall fun _ he => (hj he).elim
  let R : W →L[ℝ] W := f x • ContinuousLinearMap.id ℝ W - f.smulRight x
  have he : R v = 0 := by
    apply zero_velocity_of_open_max (R.hasFDerivAt.comp_hasDerivAt 0 hz) g
    filter_upwards [hpos] with k hk
    have ht : Tendsto (fun u => f (z u)) (𝓝 0) (𝓝 (f x)) := by
      rw [← h0]
      exact (f.continuous.tendsto _).comp hz.continuousAt.tendsto
    filter_upwards [hm,ht.eventually (lt_mem_nhds hx)] with u hu hfu
    have hh := h.residual_sign hd hw hs hn hsp hdf hts htd ht4 hp5 h4 f k hf
      (fun j hj => hk ⟨j,hj⟩) hu hy hfu (by rw [map_neg]; exact neg_neg_of_pos hx)
    change k (f x • z u - f (z u) • x) ≤ k (f x • z 0 - f (z 0) • x)
    rw [h0,sub_self,map_zero,sub_eq_add_neg]
    simpa only [map_neg,neg_neg,smul_neg] using hh
  change f x • v - f v • x = 0 at he
  apply (Submodule.smul_mem_iff _ hx.ne').mp
  rw [sub_eq_zero.mp he]
  exact Submodule.smul_mem _ _ (mem_span_singleton_self _)

def MovingOpposite (S : Set W) (x : W) : Prop :=
  -x ∈ S ∧ ∃ (z : ℝ → W) (v : W), HasDerivAt z v 0 ∧ z 0 = x ∧
    (∀ᶠ u in 𝓝 (0 : ℝ), z u ∈ S) ∧ v ∉ ℝ ∙ x

theorem LocalSpans.opposite_mem (hd : finrank ℝ W = 6) (h : LocalSpans S L)
    (hw : ∀ i, w i ∈ S) (hs : StableSpans S w) (hn : ¬ SevenAvailable S)
    {s d t : Finset ι} (hsp : CircuitSupport w s) (hdf : CircuitSupport w d)
    (hts : t ⊆ s) (htd : t ⊆ d) (ht4 : 4 ≤ t.card)
    (hp5 : finrank ℝ (wrenchFlat w s) = 5)
    (h4 : finrank ℝ (wrenchFlat w s ⊓ wrenchFlat w d : Submodule ℝ W) = 4)
    {x : W} (hx : MovingOpposite S x) : x ∈ wrenchFlat w s := by
  by_contra he
  obtain ⟨hy,z,v,hz,h0,hm,hv⟩ := hx
  let P := wrenchFlat w s
  obtain ⟨f,hf,hker⟩ := P.exists_dual_map_eq_bot_of_lt_top
    (lt_top_of_finrank_lt_finrank (by rw [hd]; exact lt_of_eq_of_lt hp5 (by decide))) inferInstance
  have hle : P ≤ LinearMap.ker f := by
    intro y hy'
    rw [LinearMap.mem_ker,← Submodule.mem_bot ℝ,← hker]
    exact ⟨y,hy',rfl⟩
  have hlt : LinearMap.ker f < ⊤ := lt_top_iff_ne_top.mpr
    (fun he' => hf (LinearMap.ker_eq_top.mp he'))
  have hr := Submodule.finrank_lt_finrank_of_lt hlt
  rw [finrank_top,hd] at hr
  have eq := Submodule.eq_of_le_of_finrank_le hle (by change _ ≤ finrank ℝ (wrenchFlat w s); omega)
  have hf' (y : W) : y ∈ wrenchFlat w s ↔ f y = 0 := by
    change y ∈ P ↔ _
    rw [eq,LinearMap.mem_ker]
  rcases lt_or_gt_of_ne (mt (hf' x).mpr he) with hneg|hpos
  · exact hv (h.opposite_deriv hd hw hs hn hsp hdf hts htd ht4 hp5 h4
      (-f.toContinuousLinearMap) (fun y => (hf' y).trans neg_eq_zero.symm)
      (neg_pos.mpr hneg) hy hz h0 hm)
  exact hv (h.opposite_deriv hd hw hs hn hsp hdf hts htd ht4 hp5 h4
    f.toContinuousLinearMap hf' hpos hy hz h0 hm)

theorem LocalSpans.opposites_four (hd : finrank ℝ W = 6) (h : LocalSpans S L)
    (hc : IsPositiveSpanning (fun x : S => x.val)) (hn : ¬ SevenAvailable S) :
    ∃ T : Submodule ℝ W, finrank ℝ T = 4 ∧
      (∀ x, MovingOpposite S x → x ∈ T) ∧ T = span ℝ {x ∈ S | L x = T} := by
  classical
  obtain ⟨a,ha⟩ := exists_finite_formClosure _ hc
  obtain ⟨u,hu,hg,hs⟩ := exists_stable_grasp (S := S) (fun i => i.val.property) ha
  obtain ⟨s,d,t,hsp,hdf,hts,htd,hp,hq,he,ht,hl⟩ :=
    h.anchors hd hu hs hg (no_small_closure hd hn hu)
  have hr : finrank ℝ (wrenchFlat u s ⊓ wrenchFlat u d : Submodule ℝ W) = 4 := by rwa [he]
  have ht4 := ht.ge.trans (rank_le_card u t)
  refine ⟨wrenchFlat u t,ht,?_,?_⟩
  · intro x hx
    rw [← he]
    exact ⟨h.opposite_mem hd hu hs hn hsp hdf hts htd ht4 hp hr hx,
      h.opposite_mem hd hu hs hn hdf hsp htd hts ht4 hq (by rwa [inf_comm]) hx⟩
  apply le_antisymm
  · apply span_mono
    rintro _ ⟨i,hi,rfl⟩
    exact ⟨hu i,hl i hi⟩
  · apply span_le.mpr
    rintro x ⟨hx,he'⟩
    rw [← he']
    exact h.point x hx



end LeanSolid.RigidBody.Grasping
