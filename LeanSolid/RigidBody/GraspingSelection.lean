module

public import LeanSolid.RigidBody.Grasping
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Selecting a small positive spanning family -/

@[expose] public section

noncomputable section

namespace LeanSolid.RigidBody.Grasping

open Finset

variable {ι W : Type*} [AddCommGroup W] [Module ℝ W]

/-- A nonnegative representation can be reduced to positive coefficients on a
linearly independent subfamily. The minimum-ratio elimination is the conic
analogue of the coefficient elimination in Mathlib's Carathéodory proof. -/
theorem exists_independent_positive_combination (wrench : ι → W) (s : Finset ι)
    (x : W) (a : ι → ℝ) (ha : ∀ i ∈ s, 0 ≤ a i)
    (hx : ∑ i ∈ s, a i • wrench i = x) :
    ∃ t : Finset ι, t ⊆ s ∧
      LinearIndependent ℝ (fun i : t => wrench i) ∧
      ∃ b : ι → ℝ, (∀ i ∈ t, 0 < b i) ∧ ∑ i ∈ t, b i • wrench i = x := by
  classical
  induction s using Finset.strongInduction generalizing a with
  | H s ih =>
    by_cases hstrict : ∀ i ∈ s, 0 < a i
    · by_cases hind : LinearIndependent ℝ (fun i : s => wrench i)
      · exact ⟨s, Subset.rfl, hind, a, hstrict, hx⟩
      let A := Fintype.linearCombination ℝ (fun i : s => wrench i)
      have hnot : ¬ Function.Injective A :=
        fun h => hind (linearIndependent_iff_injective_fintypeLinearCombination.mpr h)
      obtain ⟨u, v, huv, hne⟩ := Function.not_injective_iff.mp hnot
      have hsub : A (u - v) = 0 := by rw [map_sub, huv, sub_self]
      have hw : ∃ i : s, u i ≠ v i := by
        by_contra! h
        exact hne (funext h)
      obtain ⟨i, hi⟩ := hw
      obtain ⟨d, hd, j, hj⟩ : ∃ d : s → ℝ, A d = 0 ∧ ∃ j, 0 < d j := by
        rcases lt_or_gt_of_ne hi with hlt | hgt
        · refine ⟨-(u - v), by rw [map_neg, hsub, neg_zero], i, ?_⟩
          change 0 < -(u i - v i)
          linarith
        · exact ⟨u - v, hsub, i, sub_pos.mpr hgt⟩
      let D (i : ι) : ℝ := if h : i ∈ s then d ⟨i, h⟩ else 0
      have hD (i : s) : D i = d i := by simp [D, i.property]
      have hsumD : ∑ i ∈ s, D i • wrench i = 0 := by
        rw [← sum_coe_sort s (fun i => D i • wrench i)]
        simpa only [hD, A, Fintype.linearCombination_apply] using hd
      let candidates := s.filter fun i => 0 < D i
      have hnonempty : candidates.Nonempty := ⟨j, mem_filter.mpr ⟨j.property, by rwa [hD]⟩⟩
      obtain ⟨k, hk, hmin⟩ := candidates.exists_min_image (fun i => a i / D i) hnonempty
      have hks : k ∈ s := (mem_filter.mp hk).1
      have hkpos : 0 < D k := (mem_filter.mp hk).2
      let ratio := a k / D k
      let b (i : ι) := a i - ratio * D i
      have hb (i : ι) (his : i ∈ s) : 0 ≤ b i := by
        apply sub_nonneg.mpr
        by_cases hdi : 0 < D i
        · exact (le_div_iff₀ hdi).mp (hmin i (mem_filter.mpr ⟨his, hdi⟩))
        · exact (mul_nonpos_of_nonneg_of_nonpos
            (div_nonneg (ha k hks) hkpos.le) (le_of_not_gt hdi)).trans (ha i his)
      have hbk : b k = 0 := by
        dsimp [b, ratio]
        rw [div_mul_cancel₀ _ hkpos.ne', sub_self]
      have hbx : ∑ i ∈ s, b i • wrench i = x := by
        simp only [b, sub_smul, mul_smul, sum_sub_distrib, ← smul_sum, hx, hsumD,
          smul_zero, sub_zero]
      obtain ⟨t, hts, htind, coeff, hcoeff, htx⟩ :=
        ih (s.erase k) (erase_ssubset hks) b
          (fun i hi => hb i (mem_of_mem_erase hi))
          ((sum_erase _ (by rw [hbk, zero_smul])).trans hbx)
      exact ⟨t, hts.trans (erase_subset _ _), htind, coeff, hcoeff, htx⟩
    · push Not at hstrict
      obtain ⟨k, hks, hk⟩ := hstrict
      have hzero : a k = 0 := le_antisymm hk (ha k hks)
      obtain ⟨t, hts, htind, coeff, hcoeff, htx⟩ :=
        ih (s.erase k) (erase_ssubset hks) a
          (fun i hi => ha i (mem_of_mem_erase hi))
          ((sum_erase _ (by rw [hzero, zero_smul])).trans hx)
      exact ⟨t, hts.trans (erase_subset _ _), htind, coeff, hcoeff, htx⟩

section Finite

variable [Fintype ι]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A finite family admits a vector outside every proper subspace spanned by
one of its subfamilies. Each such subspace is closed with empty interior. -/
theorem exists_avoids_proper_subfamily_spans (wrench : ι → E) :
    ∃ x : E, ∀ s : Finset ι,
      Submodule.span ℝ (Set.range (fun i : s => wrench i)) ≠ ⊤ →
      x ∉ Submodule.span ℝ (Set.range (fun i : s => wrench i)) := by
  classical
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let spanOf (s : Finset ι) := Submodule.span ℝ (Set.range (fun i : s => wrench i))
  let Proper := {s : Finset ι // spanOf s ≠ ⊤}
  let outside (s : Proper) : Set E := (spanOf s.val : Set E)ᶜ
  have hopen (s : Proper) : IsOpen (outside s) :=
    (spanOf s.val).isClosed_of_finiteDimensional.isOpen_compl
  have hdense (s : Proper) : Dense (outside s) := by
    rw [← interior_eq_empty_iff_dense_compl]
    apply Set.not_nonempty_iff_eq_empty.mp
    intro hn
    exact s.property ((spanOf s.val).eq_top_of_nonempty_interior' hn)
  obtain ⟨x, hx⟩ := (dense_iInter_of_isOpen hopen hdense).nonempty
  exact ⟨x, fun s hs => Set.mem_iInter.mp hx ⟨s, hs⟩⟩

/-- Finite-family form of Lemma 5. A finite form closure in dimension `d`
has a subfamily of at most `2d` wrenches with form closure. -/
theorem exists_formClosure_subfamily_card_le (wrench : ι → E) (h : IsFormClosure wrench) :
    ∃ s : Finset ι, s.card ≤ 2 * Module.finrank ℝ E ∧
      IsFormClosure (fun i : s => wrench i) := by
  classical
  obtain ⟨x, hx⟩ := exists_avoids_proper_subfamily_spans wrench
  have reduce (y : E) : ∃ (s : Finset ι) (a : s → ℝ),
      LinearIndependent ℝ (fun i : s => wrench i) ∧ (∀ i, 0 < a i) ∧
      Fintype.linearCombination ℝ (fun i : s => wrench i) a = y := by
    obtain ⟨c, hc, hy⟩ := h (-y)
    obtain ⟨s, _, hi, a, ha, hs⟩ := exists_independent_positive_combination wrench univ y c
      (fun i _ => (hc i).le) (by simpa only [Fintype.linearCombination_apply, neg_neg] using hy)
    refine ⟨s, fun i => a i, hi, fun i => ha i i.property, ?_⟩
    rw [Fintype.linearCombination_apply, sum_coe_sort s (fun i => a i • wrench i)]
    exact hs
  obtain ⟨left, a, hli, ha, hleft⟩ := reduce x
  obtain ⟨right, b, hri, hb, hright⟩ := reduce (-x)
  have hspan : Function.Surjective (Fintype.linearCombination ℝ (fun i : left => wrench i)) := by
    rw [← LinearMap.range_eq_top, Fintype.range_linearCombination]
    by_contra ht
    apply hx left ht
    rw [← Fintype.range_linearCombination]
    exact ⟨a, hleft⟩
  have hclosure := formClosure_of_opposite_combinations _ _ x hspan a b ha hb hleft hright
  let combined := left ∪ right
  refine ⟨combined, ?_, ?_⟩
  · have hleftCard : left.card ≤ Module.finrank ℝ E := by
      simpa only [Fintype.card_coe] using hli.fintype_card_le_finrank
    have hrightCard : right.card ≤ Module.finrank ℝ E := by
      simpa only [Fintype.card_coe] using hri.fintype_card_le_finrank
    have hunion := card_union_le left right
    change (left ∪ right).card ≤ _
    omega
  · apply (isFormClosure_iff_nonnegative _).mpr
    intro external
    obtain ⟨c, hc, heq⟩ := hclosure external
    let cL (i : ι) : ℝ := if hi : i ∈ left then c (Sum.inl ⟨i, hi⟩) else 0
    let cR (i : ι) : ℝ := if hi : i ∈ right then c (Sum.inr ⟨i, hi⟩) else 0
    refine ⟨fun i => cL i + cR i, fun i => add_nonneg ?_ ?_, ?_⟩
    · dsimp [cL]
      split
      · exact (hc _).le
      · exact le_rfl
    · dsimp [cR]
      split
      · exact (hc _).le
      · exact le_rfl
    · simp only [Fintype.linearCombination_apply, add_smul, sum_add_distrib]
      rw [sum_coe_sort combined (fun i => cL i • wrench i),
        sum_coe_sort combined (fun i => cR i • wrench i)]
      rw [← sum_subset (subset_union_left : left ⊆ combined) (fun i _ hi => by
            simp [cL, hi]),
          ← sum_subset (subset_union_right : right ⊆ combined) (fun i _ hi => by
            simp [cR, hi]),
          ← sum_coe_sort left (fun i => cL i • wrench i),
          ← sum_coe_sort right (fun i => cR i • wrench i)]
      simpa only [Fintype.linearCombination_apply, Fintype.sum_sum_type, cL, cR,
        dite_eq_left, Subtype.property, Sum.elim_inl, Sum.elim_inr] using heq

end Finite

section Arbitrary

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A possibly infinite family positively spans if each vector is a
nonnegative combination of finitely many members of the family. -/
def IsPositiveSpanning (wrench : ι → E) : Prop :=
  ∀ x : E, ∃ (s : Finset ι) (a : ι → ℝ),
    (∀ i ∈ s, 0 ≤ a i) ∧ ∑ i ∈ s, a i • wrench i = x

omit [FiniteDimensional ℝ E] in
/-- Closure on a finite subfamily implies positive spanning of the
available family. -/
theorem isPositiveSpanning_of_formClosure_subfamily (wrench : ι → E) (s : Finset ι)
    (h : IsFormClosure (fun i : s => wrench i)) : IsPositiveSpanning wrench := by
  classical
  intro x
  obtain ⟨strength, hpos, hsum⟩ := h (-x)
  let a (i : ι) : ℝ := if hi : i ∈ s then strength ⟨i, hi⟩ else 0
  refine ⟨s, a, ?_, ?_⟩
  · intro i hi
    simpa [a, hi] using (hpos ⟨i, hi⟩).le
  · rw [← sum_coe_sort s (fun i => a i • wrench i)]
    have ha (i : s) : a i = strength i := by simp [a, i.property]
    simp only [ha]
    simpa only [Fintype.linearCombination_apply, neg_neg] using hsum

/-- Finite extraction for Lemma 5. Select one finite representation of each
basis vector and its negative. The union of their supports positively spans. -/
theorem exists_finite_formClosure (wrench : ι → E) (h : IsPositiveSpanning wrench) :
    ∃ s : Finset ι, IsFormClosure (fun i : s => wrench i) := by
  classical
  let basis := Module.finBasis ℝ E
  choose pos pa hp hpa using fun j => h (basis j)
  choose neg na hn hna using fun j => h (-basis j)
  let s := univ.biUnion fun j => pos j ∪ neg j
  let A := Fintype.linearCombination ℝ (fun i : s => wrench i)
  let attainable : Set E := {x | ∃ a : s → ℝ, (∀ i, 0 ≤ a i) ∧ A a = x}
  have of_subset (t : Finset ι) (ht : t ⊆ s) (a : ι → ℝ)
      (ha : ∀ i ∈ t, 0 ≤ a i) : (∑ i ∈ t, a i • wrench i) ∈ attainable := by
    let c (i : ι) := if i ∈ t then a i else 0
    refine ⟨fun i => c i, ?_, ?_⟩
    · intro i
      by_cases hi : i.val ∈ t
      · simpa [c, hi] using ha i hi
      · simp [c, hi]
    · rw [show A = Fintype.linearCombination ℝ (fun i : s => wrench i) from rfl,
        Fintype.linearCombination_apply, sum_coe_sort s (fun i => c i • wrench i),
        ← sum_subset ht (fun i _ hi => by simp [c, hi])]
      exact sum_congr rfl fun i hi => by simp [c, hi]
  have hpos (j : Fin (Module.finrank ℝ E)) : basis j ∈ attainable := by
    rw [← hpa j]
    exact of_subset (pos j) (fun i hi => mem_biUnion.mpr
      ⟨j, mem_univ _, mem_union_left _ hi⟩) (pa j) (hp j)
  have hneg (j : Fin (Module.finrank ℝ E)) : -basis j ∈ attainable := by
    rw [← hna j]
    exact of_subset (neg j) (fun i hi => mem_biUnion.mpr
      ⟨j, mem_univ _, mem_union_right _ hi⟩) (na j) (hn j)
  have hzero : 0 ∈ attainable := ⟨0, fun _ => le_rfl, map_zero A⟩
  have hadd {x y : E} : x ∈ attainable → y ∈ attainable → x + y ∈ attainable := by
    rintro ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a + b, fun i => add_nonneg (ha i) (hb i), map_add A a b⟩
  have hsmul (r : ℝ) (hr : 0 ≤ r) {x : E} : x ∈ attainable → r • x ∈ attainable := by
    rintro ⟨a, ha, rfl⟩
    exact ⟨r • a, fun i => mul_nonneg hr (ha i), map_smul A r a⟩
  refine ⟨s, (isFormClosure_iff_nonnegative _).mpr fun external => ?_⟩
  let x := -external
  change x ∈ attainable
  rw [← basis.sum_repr x]
  have hterm (j : Fin (Module.finrank ℝ E)) : (basis.repr x j) • basis j ∈ attainable := by
    by_cases hj : 0 ≤ basis.repr x j
    · exact hsmul _ hj (hpos j)
    · simpa only [smul_neg, neg_smul, neg_neg] using
        hsmul _ (neg_nonneg.mpr (le_of_not_ge hj)) (hneg j)
  suffices ∀ t : Finset (Fin (Module.finrank ℝ E)),
      (∑ j ∈ t, (basis.repr x j) • basis j) ∈ attainable from this univ
  intro t
  induction t using Finset.induction_on with
  | empty => simpa only [sum_empty] using hzero
  | insert j t hj ih =>
    rw [sum_insert hj]
    exact hadd (hterm j) ih

/-- Lemma 5 (Steinitz). At most twice the dimension of the wrench space
is needed to obtain a form closure from a positively spanning family. -/
theorem exists_formClosure_card_le (wrench : ι → E) (h : IsPositiveSpanning wrench) :
    ∃ s : Finset ι, s.card ≤ 2 * Module.finrank ℝ E ∧
      IsFormClosure (fun i : s => wrench i) := by
  classical
  obtain ⟨t, ht⟩ := exists_finite_formClosure wrench h
  obtain ⟨u, hcard, hu⟩ := exists_formClosure_subfamily_card_le (fun i : t => wrench i) ht
  let emb : t ↪ ι := ⟨Subtype.val, Subtype.val_injective⟩
  refine ⟨u.map emb, by simpa only [card_map] using hcard, ?_⟩
  let index : u ≃ (u.map emb : Finset ι) := Finset.equivMap emb u
  intro external
  obtain ⟨a, ha, hbalance⟩ := hu external
  refine ⟨a ∘ index.symm, fun i => ha (index.symm i), ?_⟩
  rw [Fintype.linearCombination_apply] at hbalance ⊢
  rw [← Equiv.sum_comp index]
  have hindex (i : u) : (index i).val = i.val.val := rfl
  simpa only [Function.comp_apply, Equiv.symm_apply_apply, hindex] using hbalance

/-- Spatial specialization of Lemma 5. Given positive spanning of the available
wrenches, at most twelve of those contacts are needed for form closure. -/
theorem exists_spatial_formClosure_card_le_twelve (wrench : ι → SpatialWrench)
    (h : IsPositiveSpanning wrench) :
    ∃ s : Finset ι, s.card ≤ 12 ∧ IsFormClosure (fun i : s => wrench i) := by
  have hd : Module.finrank ℝ SpatialWrench = 6 := by
    norm_num [SpatialWrench, Math.Vector, Module.finrank_prod, Module.finrank_pi]
  obtain ⟨s, hcard, hclose⟩ := exists_formClosure_card_le wrench h
  rw [hd] at hcard
  exact ⟨s, hcard, hclose⟩

end Arbitrary

end LeanSolid.RigidBody.Grasping
