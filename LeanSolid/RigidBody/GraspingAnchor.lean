module

public import LeanSolid.RigidBody.GraspingGerm
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! A stable positive circuit persists in its original linear space. -/
@[expose] public section
noncomputable section
namespace LeanSolid.RigidBody.Grasping

open LeanSolid.Math Filter Set Module Submodule
open scoped Topology

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [FiniteDimensional ℝ W] {ι : Type*} {w : ι → W} {S : Set W}

theorem CircuitSupport.persist {s : Finset ι} (h : CircuitSupport w s)
    (hs : StableSpans S w) :
    ∀ᶠ u in 𝓝 w, (∀ i, u i ∈ S) →
      wrenchFlat u s = wrenchFlat w s ∧ CircuitSupport u s := by
  classical
  let P := wrenchFlat w s
  obtain ⟨f,hf⟩ := P.subtype.exists_leftInverse_of_injective P.ker_subtype
  have back (x : W) (hx : x ∈ P) : (f x).val = x :=
    congrArg Subtype.val (DFunLike.congr_fun hf (⟨x,hx⟩ : P))
  let F := fun u : ι → W => fun i : s => f (u i.val)
  have cont : Continuous F := continuous_pi fun i =>
    f.continuous_of_finiteDimensional.comp (continuous_apply _)
  have eq (u : ι → W) :
      LinearMap.range (Fintype.linearCombination ℝ (F u)) = (wrenchFlat u s).map f := by
    rw [Fintype.range_linearCombination,wrenchFlat_range,Submodule.map_span,← Set.range_comp]
    rfl
  obtain ⟨hr,b,hb,hz⟩ := h
  have hc : IsFormClosure (F w) := by
    refine (isFormClosure_iff _).mpr ⟨LinearMap.range_eq_top.mp ?_,
      fun i => b i.val,fun i => hb i i.property,?_⟩
    · rw [eq]
      apply top_unique
      intro y _
      exact ⟨y.val,y.property,DFunLike.congr_fun hf y⟩
    · rw [Fintype.linearCombination_apply]
      change ∑ i : s, b i.val • f (w i.val) = 0
      simp_rw [← map_smul]
      rw [← map_sum,Finset.sum_coe_sort s (fun i => b i • w i),hz,map_zero]
  have hm : ∀ᶠ u in 𝓝 w, ∀ i : s, u i.val ∈ S → u i.val ∈ P :=
    eventually_all.mpr fun i => ((continuous_apply i.val).tendsto w).eventually
      (stable_balanced_flat hs hb hz i.property)
  filter_upwards [hm,(cont.tendsto w).eventually (isOpen_setOf_formClosure.mem_nhds hc)]
    with u hu ho huS
  obtain ⟨ht,a,ha,he⟩ := (isFormClosure_iff _).mp ho
  have hl : wrenchFlat u s ≤ P := by
    rw [wrenchFlat_range]
    exact span_le.mpr (range_subset_iff.mpr fun i => hu i (huS _))
  have ep : wrenchFlat u s = P := by
    apply le_antisymm hl
    intro x hx
    have ht' := LinearMap.range_eq_top.mpr ht
    rw [eq] at ht'
    obtain ⟨y,hy,hy'⟩ : (⟨x,hx⟩ : P) ∈ (wrenchFlat u s).map f := by rw [ht']; trivial
    exact (show y = x from (back y (hl hy)).symm.trans (congrArg Subtype.val hy')) ▸ hy
  refine ⟨ep,by rwa [ep],fun i => if hi : i ∈ s then a ⟨i,hi⟩ else 0,?_,?_⟩
  · intro i hi
    simpa [hi] using ha ⟨i,hi⟩
  rw [← Finset.sum_coe_sort s]
  rw [Fintype.linearCombination_apply] at he
  have hh := congrArg P.subtype he
  rw [map_sum,map_zero] at hh
  refine Eq.trans (Finset.sum_congr rfl ?_) hh
  intro i _
  simp only [i.property,dite_true,map_smul]
  exact congrArg (fun x => a i • x) (back _ (hu i (huS _))).symm

omit [FiniteDimensional ℝ W] in
theorem CircuitSupport.reindex {κ : Type*} (f : ι ↪ κ) {v : κ → W} {s : Finset ι}
    (h : CircuitSupport (v ∘ f) s) :
    wrenchFlat v (s.map f) = wrenchFlat (v ∘ f) s ∧ CircuitSupport v (s.map f) := by
  classical
  have he : wrenchFlat v (s.map f) = wrenchFlat (v ∘ f) s := by
    rw [wrenchFlat,wrenchFlat,Finset.coe_map,image_image]
    rfl
  obtain ⟨hr,b,hb,hz⟩ := h
  refine ⟨he,by rwa [he,Finset.card_map],Function.extend f b 0,?_,?_⟩
  · intro j hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hj
    rw [f.injective.extend_apply]
    exact hb i hi
  rw [Finset.sum_map]
  simpa only [Function.comp_apply,f.injective.extend_apply] using hz

variable [Fintype ι]

theorem stable_extension (hw : ∀ i, w i ∈ S) (hs : StableSpans S w)
    {x : W} (hx : x ∈ S) {U : Set W} (ho : IsOpen U) (hu : x ∈ U) :
    ∃ v : Option ι → W, (∀ i, v i ∈ S) ∧ StableSpans S v ∧ v none ∈ U ∧
      ∀ s : Finset ι, CircuitSupport w s →
        wrenchFlat (fun i => v (some i)) s = wrenchFlat w s ∧
        CircuitSupport (fun i => v (some i)) s := by
  classical
  let a : Option ι → W := fun i => Option.elim i x w
  have ha : ∀ i, a i ∈ S := by rintro (_|i); exact hx; exact hw i
  let F := fun v : Option ι → W => fun i => v (some i)
  have hf : Continuous F := continuous_pi fun i => continuous_apply _
  have hp : ∀ᶠ v in 𝓝 a, ∀ s : Finset ι, CircuitSupport w s →
      (∀ i, F v i ∈ S) → wrenchFlat (F v) s = wrenchFlat w s ∧ CircuitSupport (F v) s := by
    apply eventually_all.mpr
    intro s
    by_cases hh : CircuitSupport w s
    · exact ((hf.tendsto a).eventually (hh.persist hs)).mono fun _ h _ => h
    exact Eventually.of_forall fun _ h => (hh h).elim
  obtain ⟨O,hO,hopen,hmem⟩ := mem_nhds_iff.mp (hp.and
    ((continuous_apply none).tendsto a |>.eventually (ho.mem_nhds hu)))
  obtain ⟨v,hv,hm,hst⟩ := exists_stable_in_open ha hopen hmem
  exact ⟨v,hv,hst,(hO hm).2,fun s h => (hO hm).1 s h (fun i => hv (some i))⟩

def SevenAvailable (S : Set W) : Prop :=
  ∃ u : Fin 7 → W, (∀ i, u i ∈ S) ∧ IsFormClosure u

omit [Fintype ι] in
theorem no_small_closure (hd : finrank ℝ W = 6) (hn : ¬ SevenAvailable S)
    (hw : ∀ i, w i ∈ S) :
    ¬ ∃ a : Finset ι, a.card ≤ 7 ∧ IsFormClosure (fun i : a => w i.val) := by
  rintro ⟨a,ha,hclose⟩
  apply hn
  have hl := finrank_lt_card_of_formClosure hclose (by omega)
  have eq : Fintype.card a = 7 := by rw [Fintype.card_coe] at hl ⊢; omega
  let e := (Fintype.equivFinOfCardEq eq).symm
  refine ⟨fun j => w (e j).val,fun j => hw _,?_⟩
  intro x
  obtain ⟨f,hf,hz⟩ := hclose x
  refine ⟨fun j => f (e j),fun j => hf _,?_⟩
  rw [Fintype.linearCombination_apply] at hz ⊢
  exact (e.sum_comp (fun j => f j • w j.val)).trans hz

theorem LocalSpans.cover_of_circuits {L : W → Submodule ℝ W} (hd : finrank ℝ W = 6)
    (h : LocalSpans S L) (hn : ¬ SevenAvailable S) {u : ι → W}
    (hu : ∀ i, u i ∈ S) (hs : StableSpans S u)
    {s d t : Finset ι} (hsp : CircuitSupport u s) (hdf : CircuitSupport u d)
    (hts : t ⊆ s) (htd : t ⊆ d) (ht4 : 4 ≤ t.card)
    (hp : finrank ℝ (wrenchFlat u s) = 5) (hq : finrank ℝ (wrenchFlat u d) = 5)
    (hr : finrank ℝ (wrenchFlat u s ⊓ wrenchFlat u d : Submodule ℝ W) = 4) :
    ∀ x ∈ S, x ∈ wrenchFlat u s ∨ x ∈ wrenchFlat u d := by
  classical
  let P := wrenchFlat u s
  let Q := wrenchFlat u d
  intro x hx
  by_contra bad
  let U := ((P : Set W) ∪ (Q : Set W))ᶜ
  have ho : IsOpen U := (P.isClosed_of_finiteDimensional.union
    Q.isClosed_of_finiteDimensional).isOpen_compl
  obtain ⟨v,hv,hsv,ho',hpersist⟩ := stable_extension hu hs hx ho bad
  let f : ι ↪ Option ι := ⟨some,fun _ _ => Option.some.inj⟩
  have preserve (r : Finset ι) (hh : CircuitSupport u r) :
      wrenchFlat v (r.map f) = wrenchFlat u r ∧ CircuitSupport v (r.map f) := by
    obtain ⟨eq,hr'⟩ := hpersist r hh
    obtain ⟨eq',hr''⟩ := CircuitSupport.reindex (v := v) f hr'
    exact ⟨eq'.trans eq,hr''⟩
  obtain ⟨es,cs⟩ := preserve s hsp
  obtain ⟨ed,cd⟩ := preserve d hdf
  have hh := h.cover_anchors hd hv hsv (no_small_closure hd hn hv) cs cd
    (Finset.map_subset_map.mpr hts) (Finset.map_subset_map.mpr htd)
    (by rw [Finset.card_map]; exact ht4)
    (by rwa [es]) (by rwa [ed]) (by rw [es,ed]; exact hr) none
  rw [es,ed] at hh
  exact ho' hh

theorem LocalSpans.fixed_cover {L : W → Submodule ℝ W} (hd : finrank ℝ W = 6)
    (h : LocalSpans S L) (hc : IsPositiveSpanning (fun x : S => x.val))
    (hn : ¬ SevenAvailable S) :
    ∃ P Q : Submodule ℝ W, finrank ℝ P = 5 ∧ finrank ℝ Q = 5 ∧
      finrank ℝ (P ⊓ Q : Submodule ℝ W) = 4 ∧ (∀ x ∈ S, x ∈ P ∨ x ∈ Q) ∧
      P ⊓ Q = span ℝ {x ∈ S | L x = P ⊓ Q} := by
  classical
  obtain ⟨a,ha⟩ := exists_finite_formClosure _ hc
  obtain ⟨u,hu,hg,hs⟩ := exists_stable_grasp (S := S) (fun i => i.val.property) ha
  obtain ⟨s,d,t,hsp,hdf,hts,htd,hp,hq,he,ht,hl⟩ :=
    h.anchors hd hu hs hg (no_small_closure hd hn hu)
  let P := wrenchFlat u s
  let Q := wrenchFlat u d
  have hr : finrank ℝ (P ⊓ Q : Submodule ℝ W) = 4 := by rw [show P ⊓ Q = _ from he,ht]
  refine ⟨P,Q,hp,hq,hr,?_,?_⟩
  · exact h.cover_of_circuits hd hn hu hs hsp hdf hts htd (ht.ge.trans (rank_le_card u t)) hp hq hr
  · apply le_antisymm
    · rw [show P ⊓ Q = _ from he]
      apply span_mono
      rintro _ ⟨i,hi,rfl⟩
      exact ⟨hu i,hl i hi⟩
    · apply span_le.mpr
      rintro x ⟨hx,he'⟩
      rw [← he']
      exact h.point x hx

theorem LocalSpans.open_four (h : LocalSpans S (contactGerm S))
    {T : Submodule ℝ W} (hr : finrank ℝ T = 4) :
    IsOpen {x : S | contactGerm S x.val = T} := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  change contactGerm S x.val = T at hx
  filter_upwards [(continuous_subtype_val.tendsto x).eventually
    (eventually_contactGerm_le S x.val)] with y hy
  rw [← hx]
  by_contra hn
  have hh := h.join _ y.property _ x.property hn
  rw [sup_eq_right.mpr hy,hx,hr] at hh
  omega


end LeanSolid.RigidBody.Grasping
