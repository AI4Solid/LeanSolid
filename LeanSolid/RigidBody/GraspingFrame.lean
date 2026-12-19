module

public import LeanSolid.RigidBody.GraspingEdgeLimit
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-! Coordinates for four shared loads in general position relative to two rays. -/
@[expose] public section
noncomputable section
namespace LeanSolid.RigidBody.Grasping

open LeanSolid.Math Filter Set Module Submodule
open scoped Topology

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [FiniteDimensional ℝ W] {ι : Type*} {w : ι → W} {t : Finset ι}

theorem load_coordinates (hr : finrank ℝ (wrenchFlat w t) = t.card) :
    ∃ F : t → W →L[ℝ] ℝ,
      (∀ i, F i (w i.val) = 1) ∧ (∀ i j : t, i ≠ j → F i (w j.val) = 0) ∧
      ∀ x ∈ wrenchFlat w t, ∑ i : t, F i x • w i.val = x := by
  classical
  let u := fun i : t => w i.val
  have hu : LinearIndependent ℝ u := by
    rw [linearIndependent_iff_card_eq_finrank_span,Fintype.card_coe,Set.finrank]
    unfold u
    rw [← wrenchFlat_range,hr]
  obtain ⟨f,hf⟩ := (Finsupp.linearCombination ℝ u).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hu)
  let F := fun i : t => ((Finsupp.lapply i).comp f).toContinuousLinearMap
  have he (k : t) : f (u k) = Finsupp.single k 1 := by
    simpa using DFunLike.congr_fun hf (Finsupp.single k 1)
  have eq (i j : t) : F i (w j.val) = if j = i then 1 else 0 := by
    change f (u j) i = _
    rw [he,Finsupp.single_apply]
  refine ⟨F,fun i => by simp [eq],fun i j hij => by simp [eq,hij.symm],?_⟩
  intro x hx
  rw [wrenchFlat_range,mem_span_range_iff_exists_fun ℝ] at hx
  obtain ⟨a,rfl⟩ := hx
  apply Finset.sum_congr rfl
  intro i _
  simp [map_sum,map_smul,eq]

theorem four_frame {A T : Submodule ℝ W} (ha : finrank ℝ A = 2)
    (ht : finrank ℝ T = 4) (hl : A ≤ T)
    {u v : W} (hu : u ∈ T) (hv : v ∈ T)
    (hu' : u ∉ A) (hv' : v ∉ A ⊔ ℝ ∙ u) :
    (A ⊔ ℝ ∙ u) ⊔ ℝ ∙ v = T := by
  have h₁ : A < A ⊔ ℝ ∙ u := lt_of_le_not_ge le_sup_left
    (fun h => hu' (h (mem_sup_right (mem_span_singleton_self _))))
  have h₂ : A ⊔ ℝ ∙ u < (A ⊔ ℝ ∙ u) ⊔ ℝ ∙ v := lt_of_le_not_ge le_sup_left
    (fun h => hv' (h (mem_sup_right (mem_span_singleton_self _))))
  apply Submodule.eq_of_le_of_finrank_le
    (sup_le (sup_le hl ((span_singleton_le_iff_mem _ _).mpr hu))
      ((span_singleton_le_iff_mem _ _).mpr hv))
  have := Submodule.finrank_lt_finrank_of_lt h₁
  have := Submodule.finrank_lt_finrank_of_lt h₂
  omega

theorem distinct_ratios {z q : W} {F : t → W →L[ℝ] ℝ}
    (h₁ : ∀ i, F i (w i.val) = 1) (h₀ : ∀ i j : t, i ≠ j → F i (w j.val) = 0)
    (ht : finrank ℝ (wrenchFlat w t) = 4)
    (ha : finrank ℝ (ℝ ∙ z ⊔ ℝ ∙ q : Submodule ℝ W) = 2)
    (hl : ℝ ∙ z ⊔ ℝ ∙ q ≤ wrenchFlat w t)
    (hp : ∀ i j : t, i ≠ j → w i.val ∉ (ℝ ∙ z ⊔ ℝ ∙ q) ⊔ ℝ ∙ w j.val)
    (i j : t) (hij : i ≠ j) (hi : F i z ≠ 0) :
    F i z * F j q ≠ F j z * F i q := by
  classical
  intro eq
  let r := (Finset.univ : Finset t).erase i
  have hr : 1 < (r.erase j).card := by
    have hj : j ∈ r := Finset.mem_erase.mpr ⟨hij.symm,Finset.mem_univ _⟩
    rw [Finset.card_erase_of_mem hj]
    unfold r
    rw [Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ,Fintype.card_coe]
    have := rank_le_card w t
    omega
  obtain ⟨a,b,ha',hb',hab⟩ := Finset.one_lt_card_iff.mp hr
  let A := (ℝ ∙ z ⊔ ℝ ∙ q : Submodule ℝ W)
  have hna : w a.val ∉ A := fun h => hp a b hab (mem_sup_left h)
  have he := four_frame ha ht hl (in_wrenchFlat w a.property) (in_wrenchFlat w b.property)
    hna (hp b a hab.symm)
  let f := F i z • F j - F j z • F i
  have ef (x) : f x = F i z * F j x - F j z * F i x := rfl
  have hk (k : t) (hk' : k ∈ r.erase j) : w k.val ∈ LinearMap.ker f.toLinearMap := by
    obtain ⟨hj,hk⟩ := Finset.mem_erase.mp hk'
    have hi' := (Finset.mem_erase.mp hk).1
    change f (w k.val) = 0
    rw [ef,h₀ j k hj.symm,h₀ i k hi'.symm,mul_zero,mul_zero,sub_self]
  have hle : wrenchFlat w t ≤ LinearMap.ker f.toLinearMap := by
    rw [← he]
    refine sup_le (sup_le (sup_le ?_ ?_) ((span_singleton_le_iff_mem _ _).mpr (hk a ha')))
      ((span_singleton_le_iff_mem _ _).mpr (hk b hb'))
    · apply (span_singleton_le_iff_mem _ _).mpr
      change f z = 0
      rw [ef,mul_comm,sub_self]
    · apply (span_singleton_le_iff_mem _ _).mpr
      change f q = 0
      rw [ef,eq,sub_self]
  have he' : f (w j.val) = 0 := hle (in_wrenchFlat w j.property)
  rw [ef,h₁,h₀ i j hij,mul_one,mul_zero,sub_zero] at he'
  exact hi he'

end LeanSolid.RigidBody.Grasping
