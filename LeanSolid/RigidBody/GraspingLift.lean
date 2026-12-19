module

public import LeanSolid.RigidBody.GraspingConePlane
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Lifting a positive dependence in a quotient to a second circuit. -/
@[expose] public section
noncomputable section
namespace LeanSolid.RigidBody.Grasping

open LeanSolid.Math Filter Set Metric Module Submodule
open scoped Topology

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [FiniteDimensional ℝ W] {ι : Type*} {w : ι → W}

theorem map_rank_split (P D : Submodule ℝ W) :
    finrank ℝ (D.map P.mkQ) + finrank ℝ (P ⊓ D : Submodule ℝ W) = finrank ℝ D := by
  let f := P.mkQ.domRestrict D
  have he : LinearMap.range f = D.map P.mkQ := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      exact ⟨y,y.property,rfl⟩
    · rintro ⟨y,hy,rfl⟩
      exact ⟨⟨y,hy⟩,rfl⟩
  have hk : (LinearMap.ker f).map D.subtype = P ⊓ D := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨(Submodule.Quotient.mk_eq_zero P).mp hy,y.property⟩
    · rintro ⟨hp,hd⟩
      exact ⟨⟨x,hd⟩,(Submodule.Quotient.mk_eq_zero P).mpr hp,rfl⟩
  rw [← he,← hk,finrank_map_subtype_eq]
  exact f.finrank_range_add_finrank_ker

/-- A balanced support with no more than one redundant vector. -/
def CircuitSupport (w : ι → W) (s : Finset ι) : Prop :=
  s.card ≤ finrank ℝ (wrenchFlat w s) + 1 ∧
  ∃ b : ι → ℝ, (∀ i ∈ s, 0 < b i) ∧ ∑ i ∈ s, b i • w i = 0

omit [FiniteDimensional ℝ W] in
theorem rank_le_card (w : ι → W) (s : Finset ι) :
    finrank ℝ (wrenchFlat w s) ≤ s.card := by
  rw [wrenchFlat_range]
  rw [← Fintype.card_coe]
  exact finrank_range_le_card (R := ℝ) (fun i : s => w i.val)

theorem lift_circuit [Fintype ι] (hc : IsFormClosure w) {s : Finset ι}
    (hs : CircuitSupport w s) {i : ι} (hi : w i ∉ wrenchFlat w s) :
    ∃ d t : Finset ι, CircuitSupport w d ∧ i ∈ d ∧ t ⊆ s ∧ t ⊆ d ∧
      wrenchFlat w s ⊓ wrenchFlat w d = wrenchFlat w t := by
  classical
  let P := wrenchFlat w s
  let v := P.mkQ ∘ w
  obtain ⟨a,ha,he⟩ := hc (w i)
  rw [Fintype.linearCombination_apply] at he
  have eq : ∑ j ∈ Finset.univ.erase i, a j • v j = -((1 + a i) • v i) := by
    have hh := congrArg P.mkQ he
    rw [map_sum,map_neg,← Finset.sum_erase_add _ _ (Finset.mem_univ i)] at hh
    simp only [map_smul] at hh
    unfold v
    simp only [Function.comp_apply,add_smul,one_smul]
    exact eq_neg_of_add_eq_zero_left (by rw [add_comm (P.mkQ (w i)),← add_assoc,hh,neg_add_cancel])
  obtain ⟨u,hu,hl,b,hb,hu'⟩ := exists_independent_positive_combination v _ _ a
    (fun j _ => (ha j).le) eq
  have hni : i ∉ u := fun h => (Finset.mem_erase.mp (hu h)).1 rfl
  have hout (j) (hj : j ∈ u) : w j ∉ P :=
    fun hj' => hl.ne_zero ⟨j,hj⟩ ((Submodule.Quotient.mk_eq_zero P).mpr hj')
  let x := -((1+a i) • w i + ∑ j ∈ u, b j • w j)
  have hx : x ∈ P := by
    apply (Submodule.Quotient.mk_eq_zero P).mp
    change P.mkQ x = 0
    simp only [x,map_neg,map_add,map_smul,map_sum]
    change -((1+a i) • v i + ∑ j ∈ u, b j • v j) = 0
    rw [hu',add_neg_cancel,neg_zero]
  obtain ⟨_,g,hg,hg'⟩ := hs
  obtain ⟨t,ht,hlin,c,hc',ht'⟩ := balance_on_span w s g hg hg' hx
  have hd : Disjoint u t := Finset.disjoint_left.mpr fun j hj hj' =>
    hout j hj (in_wrenchFlat w (ht hj'))
  have hit : i ∉ t := fun h => hi (in_wrenchFlat w (ht h))
  let r := u ∪ t
  have hir : i ∉ r := by simp [r,hni,hit]
  let d := insert i r
  let D := wrenchFlat w d
  have htu : t ⊆ d := Finset.subset_union_right.trans (Finset.subset_insert i r)
  have huu : u ⊆ d := Finset.subset_union_left.trans (Finset.subset_insert i r)
  have hlower : u.card ≤ finrank ℝ (D.map P.mkQ) := by
    rw [← Fintype.card_coe,← finrank_span_eq_card hl]
    apply Submodule.finrank_mono
    apply span_le.mpr
    rintro _ ⟨⟨j,hj⟩,rfl⟩
    exact ⟨w j,in_wrenchFlat w (huu hj),rfl⟩
  have hle : wrenchFlat w t ≤ P ⊓ D := le_inf (wrenchFlat_mono w ht) (wrenchFlat_mono w htu)
  have hbound := Submodule.finrank_mono hle
  rw [wrenchFlat_rank hlin] at hbound
  have hrank := map_rank_split P D
  have hsize : d.card = u.card + t.card + 1 := by
    rw [show d = insert i r from rfl,Finset.card_insert_of_notMem hir,Finset.card_union_of_disjoint hd]
  have hpos : 0 < 1 + a i := add_pos one_pos (ha i)
  have hupper : finrank ℝ D ≤ u.card + t.card := by
    have hw : w i ∈ wrenchFlat w r := by
      apply (Submodule.smul_mem_iff _ hpos.ne').mp
      have h₁ : ∑ j ∈ t, c j • w j ∈ wrenchFlat w r := Submodule.sum_mem _
        (fun j hj => Submodule.smul_mem _ (c j) (in_wrenchFlat w (Finset.mem_union_right u hj)))
      rw [ht'] at h₁
      have h₂ : ∑ j ∈ u, b j • w j ∈ wrenchFlat w r :=
        Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ (in_wrenchFlat w (Finset.mem_union_left t hj))
      simpa [x] using (wrenchFlat w r).sub_mem (neg_mem_iff.mp h₁) h₂
    have hh : D ≤ wrenchFlat w r := by
      apply span_le.mpr
      rintro _ ⟨j,hj,rfl⟩
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact hw
      · exact in_wrenchFlat w hj
    exact (Submodule.finrank_mono hh).trans ((rank_le_card w r).trans (Finset.card_union_le _ _))
  refine ⟨d,t,⟨?_,?_⟩,Finset.mem_insert_self _ _,ht,htu,
    (Submodule.eq_of_le_of_finrank_le hle ?_).symm⟩
  · change d.card ≤ finrank ℝ D + 1
    omega
  · let l := fun j => if j = i then 1+a i else if j ∈ u then b j else c j
    refine ⟨l,?_,?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · simpa [l] using hpos
      simp only [l,ite_eq_right (ne_of_mem_of_not_mem hj hir)]
      split
      · exact hb j ‹_›
      · exact hc' j ((Finset.mem_union.mp hj).resolve_left ‹_›)
    · unfold d r
      rw [Finset.sum_insert hir,Finset.sum_union hd]
      have hbu (j) (hj : j ∈ u) : l j = b j := by simp [l,ne_of_mem_of_not_mem hj hni,hj]
      have hct (j) (hj : j ∈ t) : l j = c j := by
        simp [l,ne_of_mem_of_not_mem hj hit,Finset.disjoint_right.mp hd hj]
      rw [Finset.sum_congr rfl (fun j hj => congrArg (fun y : ℝ => y • w j) (hbu j hj)),
        Finset.sum_congr rfl (fun j hj => congrArg (fun y : ℝ => y • w j) (hct j hj)),
        ht',← add_assoc]
      simp [x,l]
  · rw [wrenchFlat_rank hlin]
    omega

end LeanSolid.RigidBody.Grasping
