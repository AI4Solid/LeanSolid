module

public import LeanSolid.RigidBody.GraspingGeneric
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Linarith

/-! Positive dependencies restricted to a plane in wrench space. -/
@[expose] public section
noncomputable section
namespace LeanSolid.RigidBody.Grasping

open LeanSolid.Math Filter Set Metric
open scoped Topology

open Module Submodule

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {ι : Type*}

/-- Linear span of the wrenches indexed by a finite support. -/
def wrenchFlat (w : ι → W) (s : Finset ι) := span ℝ (w '' (s : Set ι))

theorem wrenchFlat_range (w : ι → W) (s : Finset ι) :
    wrenchFlat w s = span ℝ (range fun i : s => w i.val) := by
  unfold wrenchFlat
  rw [image_eq_range]
  rfl

theorem wrenchFlat_rank {w : ι → W} {s : Finset ι}
    (hl : LinearIndependent ℝ (fun i : s => w i.val)) :
    finrank ℝ (wrenchFlat w s) = s.card := by
  rw [wrenchFlat_range,finrank_span_eq_card hl,Fintype.card_coe]

theorem in_wrenchFlat (w : ι → W) {s : Finset ι} {i : ι} (hi : i ∈ s) :
    w i ∈ wrenchFlat w s := subset_span (mem_image_of_mem w hi)

theorem balance_on_span (w : ι → W) (s : Finset ι) (b : ι → ℝ)
    (hb : ∀ i ∈ s, 0 < b i) (he : ∑ i ∈ s, b i • w i = 0)
    {x : W} (hx : x ∈ wrenchFlat w s) :
    ∃ t : Finset ι, t ⊆ s ∧ LinearIndependent ℝ (fun i : t => w i.val) ∧
      ∃ a : ι → ℝ, (∀ i ∈ t, 0 < a i) ∧ ∑ i ∈ t, a i • w i = x := by
  classical
  rw [wrenchFlat_range,mem_span_range_iff_exists_fun ℝ] at hx
  obtain ⟨c,hc⟩ := hx
  let d := fun i => if hi : i ∈ s then c ⟨i,hi⟩ else 0
  let r := ∑ i ∈ s, |d i| / b i
  have hd : ∑ i ∈ s, d i • w i = x := by
    rw [← Finset.sum_coe_sort s (fun i => d i • w i)]
    simpa [d] using hc
  apply exists_independent_positive_combination w s x (fun i => d i + r*b i)
  · intro i hi
    have hle : |d i| / b i ≤ r := Finset.single_le_sum
      (fun j hj => div_nonneg (abs_nonneg _) (hb j hj).le) hi
    linarith [(div_le_iff₀ (hb i hi)).mp hle,neg_le_abs (d i)]
  · simp only [add_smul,mul_smul,Finset.sum_add_distrib,← Finset.smul_sum,hd,he,smul_zero,add_zero]

theorem stable_balanced_flat [DecidableEq ι] {S : Set W} {w : ι → W}
    (hs : StableSpans S w) {s : Finset ι} {b : ι → ℝ}
    (hb : ∀ i ∈ s, 0 < b i) (he : ∑ i ∈ s, b i • w i = 0)
    {i : ι} (hi : i ∈ s) :
    ∀ᶠ y in 𝓝 (w i), y ∈ S → y ∈ wrenchFlat w s := by
  have hm : w i ∈ wrenchFlat w (s.erase i) := by
    have hh : ∑ j ∈ s.erase i, b j • w j = -(b i • w i) :=
      eq_neg_of_add_eq_zero_left ((Finset.sum_erase_add _ _ hi).trans he)
    have hm : -(b i • w i) ∈ wrenchFlat w (s.erase i) := by
      rw [← hh]
      exact Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ (in_wrenchFlat w hj)
    exact (Submodule.smul_mem_iff _ (hb i hi).ne').mp (neg_mem_iff.mp hm)
  filter_upwards [hs.local_span i (s.erase i) (by simp) hm] with y hy
  exact fun h => span_mono (image_mono (Finset.erase_subset i s)) (hy h)

theorem closure_of_full_balance (w : ι → W) (s : Finset ι) (b : ι → ℝ)
    (hb : ∀ i ∈ s, 0 < b i) (he : ∑ i ∈ s, b i • w i = 0)
    (hp : wrenchFlat w s = ⊤) : IsFormClosure (fun i : s => w i.val) := by
  rw [wrenchFlat_range,← Fintype.range_linearCombination] at hp
  refine (isFormClosure_iff _).mpr ⟨LinearMap.range_eq_top.mp hp,
    fun i => b i.val,fun i => hb i i.property,?_⟩
  rw [Fintype.linearCombination_apply]
  exact (Finset.sum_coe_sort s (fun i => b i • w i)).trans he

theorem wrenchFlat_mono (w : ι → W) {s t : Finset ι} (h : s ⊆ t) :
    wrenchFlat w s ≤ wrenchFlat w t := span_mono (image_mono h)

/-- A positive circuit through a chosen finger. The other entries are
independent. -/
theorem small_balance [FiniteDimensional ℝ W] [Fintype ι] {w : ι → W} (hc : IsFormClosure w) (i : ι) :
    ∃ (s : Finset ι) (b : ι → ℝ), i ∈ s ∧
      s.card ≤ finrank ℝ (wrenchFlat w s) + 1 ∧
      (∀ j ∈ s, 0 < b j) ∧ ∑ j ∈ s, b j • w j = 0 := by
  classical
  obtain ⟨a,ha,he⟩ := (isFormClosure_iff w).mp hc |>.2
  rw [Fintype.linearCombination_apply] at he
  have he' := eq_neg_of_add_eq_zero_left
    ((Finset.sum_erase_add Finset.univ (fun j => a j • w j) (Finset.mem_univ i)).trans he)
  obtain ⟨t,ht,hl,b,hb,hs⟩ := exists_independent_positive_combination w _ _ a
    (fun j _ => (ha j).le) he'
  have hn : i ∉ t := fun h => (Finset.mem_erase.mp (ht h)).1 rfl
  refine ⟨insert i t,Function.update b i (a i),Finset.mem_insert_self _ _,?_,?_,?_⟩
  · rw [Finset.card_insert_of_notMem hn,← wrenchFlat_rank hl]
    exact Nat.add_le_add_right (Submodule.finrank_mono
      (wrenchFlat_mono w (Finset.subset_insert i t))) _
  · intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · simpa using ha j
    · rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hn)]
      exact hb j hj
  · rw [Finset.sum_insert hn,Function.update_self]
    have hh : ∑ j ∈ t, Function.update b i (a i) j • w j = ∑ j ∈ t, b j • w j :=
      Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hn)]
    rw [hh,hs,add_neg_cancel]

end LeanSolid.RigidBody.Grasping
