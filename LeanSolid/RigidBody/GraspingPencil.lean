module

public import LeanSolid.RigidBody.GraspingLift

/-! A seven-element selection theorem for families of three-dimensional
subspaces whose distinct members meet in a line. -/
@[expose] public section
noncomputable section
namespace LeanSolid.RigidBody.Grasping

open LeanSolid.Math Filter Set Metric Module Submodule
open scoped Topology

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [FiniteDimensional ℝ W] {ι : Type*} {w : ι → W} {S : Set W}

/-- Each local family spans a three-space, and two distinct such
spaces together have dimension five. -/
structure PencilFamily (S : Set W) (L : W → Submodule ℝ W) : Prop where
  rank : ∀ x ∈ S, finrank ℝ (L x) = 3
  join : ∀ x ∈ S, ∀ y ∈ S, L x ≠ L y → finrank ℝ (L x ⊔ L y : Submodule ℝ W) = 5
  point : ∀ x ∈ S, x ∈ L x
  move : ∀ x ∈ S, ∀ P : Submodule ℝ W, (∀ᶠ y in 𝓝 x, y ∈ S → y ∈ P) → L x ≤ P

variable {L : W → Submodule ℝ W}

theorem PencilFamily.flat (h : PencilFamily S L) (hw : ∀ i, w i ∈ S)
    {s : Finset ι} (hs : s.Nonempty) (hl : ∀ i ∈ s, L (w i) ≤ wrenchFlat w s) :
    (∃ i ∈ s, wrenchFlat w s = L (w i)) ∨ 5 ≤ finrank ℝ (wrenchFlat w s) := by
  obtain ⟨i,hi⟩ := hs
  by_cases he : ∀ j ∈ s, L (w i) = L (w j)
  · left
    refine ⟨i,hi,le_antisymm (span_le.mpr ?_) (hl i hi)⟩
    rintro _ ⟨j,hj,rfl⟩
    rw [he j hj]
    exact h.point _ (hw j)
  push Not at he
  obtain ⟨j,hj,hj'⟩ := he
  right
  rw [← h.join _ (hw i) _ (hw j) hj']
  exact Submodule.finrank_mono (sup_le (hl i hi) (hl j hj))

theorem PencilFamily.ranks (h : PencilFamily S L) (hw : ∀ i, w i ∈ S)
    {s : Finset ι} (hl : ∀ i ∈ s, L (w i) ≤ wrenchFlat w s) :
    finrank ℝ (wrenchFlat w s) = 0 ∨ finrank ℝ (wrenchFlat w s) = 3 ∨
      5 ≤ finrank ℝ (wrenchFlat w s) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · rw [wrenchFlat_range]; simp
  right
  rcases h.flat hw hs hl with ⟨i,_,hi⟩|hh
  · exact Or.inl (by rw [hi,h.rank _ (hw i)])
  exact Or.inr hh

variable [Fintype ι]

omit [FiniteDimensional ℝ W] [Fintype ι] in
theorem CircuitSupport.pencils (h : PencilFamily S L) (hw : ∀ i, w i ∈ S)
    (hs : StableSpans S w) {s : Finset ι} (hu : CircuitSupport w s) :
    ∀ i ∈ s, L (w i) ≤ wrenchFlat w s := by
  classical
  obtain ⟨_,a,ha,he⟩ := hu
  exact fun i hi => h.move _ (hw i) _ (stable_balanced_flat hs ha he hi)

theorem maximal_pencil_circuit (hd : finrank ℝ W = 6) (h : PencilFamily S L)
    (hw : ∀ i, w i ∈ S) (hs : StableSpans S w) (hc : IsFormClosure w) :
    ∃ s : Finset ι, s.card ≤ 7 ∧ IsFormClosure (fun i : s => w i.val) := by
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
    refine ⟨s,?_,closure_of_full_balance w s g hg he htop⟩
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
  have hsd := hsp.pencils h hw hs
  have hdd := hdf.pencils h hw hs
  have ht := h.ranks hw (s := t) (fun k hk => by
    rw [← heq]
    exact le_inf (hsd k (hts hk)) (hdd k (htd hk)))
  have hsup : P < P ⊔ D := lt_of_le_not_ge le_sup_left
    (fun hh => hi (hh (show w i ∈ P ⊔ D from
      (show D ≤ P ⊔ D from le_sup_right) (in_wrenchFlat w hid))))
  have hslt := Submodule.finrank_lt_finrank_of_lt hsup
  have hsle := Submodule.finrank_le (P ⊔ D : Submodule ℝ W)
  have he' : P ⊓ D = wrenchFlat w t := heq
  have hh := Submodule.finrank_sup_add_finrank_inf_eq P D
  rw [he'] at hh
  rcases h.flat hw hsn hsd with ⟨k,_,hk⟩|hp'
  · change P = _ at hk
    have hpk : finrank ℝ P = 3 := by rw [hk,h.rank _ (hw k)]
    rcases h.flat hw hdn hdd with ⟨l,_,hl⟩|hd'
    · change D = _ at hl
      have hne : L (w k) ≠ L (w l) := by
        intro hn
        rw [hk,hl,hn,sup_idem] at hsup
        exact lt_irrefl _ hsup
      have h5 : finrank ℝ (P ⊔ D : Submodule ℝ W) = 5 := by
        rw [hk,hl,h.join _ (hw k) _ (hw l) hne]
      have hd3 : finrank ℝ D = 3 := by rw [hl,h.rank _ (hw l)]
      omega
    · change 5 ≤ finrank ℝ D at hd'
      omega
  · change 5 ≤ finrank ℝ P at hp'
    have hr' := h.ranks hw hdd
    have h3 := Submodule.finrank_mono (hdd i hid)
    rw [h.rank _ (hw i)] at h3
    unfold D at *
    omega

theorem seven_of_pencils (hd : finrank ℝ W = 6) (h : PencilFamily S L)
    (hc : IsPositiveSpanning (fun x : S => x.val)) :
    ∃ u : Fin 7 → W, (∀ i, u i ∈ S) ∧ IsFormClosure u := by
  classical
  obtain ⟨t,ht⟩ := exists_finite_formClosure _ hc
  obtain ⟨u,hu,hg,hs⟩ := exists_stable_grasp (S := S) (fun i => i.val.property) ht
  obtain ⟨a,ha,hclose⟩ := maximal_pencil_circuit hd h hu hs hg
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
