module

public import LeanSolid.RigidBody.GraspingRatio
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! A four-load frame transverse to the plane of two test directions. -/
@[expose] public section
noncomputable section
namespace LeanSolid.RigidBody.Grasping

open LeanSolid.Math Filter Set Module Submodule
open scoped Topology

local notation "V" => Vector 3
local notation "W" => SpatialWrench



variable {ι : Type*} {S : Set W} {P : Submodule ℝ W} {t : Finset ι}
  {w : ι → W} {x q r : W}


theorem frame_minor {F : t → W →L[ℝ] ℝ} {T : Submodule ℝ W}
    (h₁ : ∀ i : t, F i (w i.val) = 1) (h₀ : ∀ i j : t, i ≠ j → F i (w j.val) = 0)
    (hc : t.card = 4) (ht : finrank ℝ T = 4)
    (ha : finrank ℝ (ℝ ∙ q ⊔ ℝ ∙ r : Submodule ℝ W) = 2)
    (hl : ℝ ∙ q ⊔ ℝ ∙ r ≤ T) (hw : ∀ i : t, w i.val ∈ T)
    (hp : ∀ i j : t, i ≠ j → w i.val ∉ (ℝ ∙ q ⊔ ℝ ∙ r) ⊔ ℝ ∙ w j.val)
    (i j : t) (hij : i ≠ j) :
    F i q * F j r ≠ F j q * F i r := by
  classical
  let s := (Finset.univ : Finset t).erase i
  have hs : 1 < (s.erase j).card := by
    have hj : j ∈ s := Finset.mem_erase.mpr ⟨hij.symm,Finset.mem_univ _⟩
    rw [Finset.card_erase_of_mem hj]
    unfold s
    rw [Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ,Fintype.card_coe,hc]
    decide
  obtain ⟨a,b,ha',hb',hab⟩ := Finset.one_lt_card_iff.mp hs
  have he := four_frame ha ht hl (hw a) (hw b) (fun h => hp a b hab (mem_sup_left h))
    (hp b a hab.symm)
  have zero (f : W →L[ℝ] ℝ) (fq : f q = 0) (fr : f r = 0)
      (fk : ∀ k ∈ s.erase j, f (w k.val) = 0) (v : W) (hv : v ∈ T) : f v = 0 := by
    have le : T ≤ LinearMap.ker f.toLinearMap := by
      rw [← he]
      exact sup_le (sup_le (sup_le ((span_singleton_le_iff_mem _ _).mpr fq)
        ((span_singleton_le_iff_mem _ _).mpr fr))
        ((span_singleton_le_iff_mem _ _).mpr (fk a ha')))
        ((span_singleton_le_iff_mem _ _).mpr (fk b hb'))
    exact le hv
  have fi (k : t) (hk : k ∈ s.erase j) : F i (w k.val) = 0 :=
    h₀ i k (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1.symm
  have fj (k : t) (hk : k ∈ s.erase j) : F j (w k.val) = 0 :=
    h₀ j k (Finset.mem_erase.mp hk).1.symm
  intro eq
  have vanish (z : W) (ez : F i z * F j q = F j z * F i q)
      (er : F i z * F j r = F j z * F i r) : F i z = 0 := by
    let f := F i z • F j - F j z • F i
    have ef (y) : f y = F i z * F j y - F j z * F i y := rfl
    have hh := zero f (sub_eq_zero.mpr ez) (sub_eq_zero.mpr er)
      (fun k hk => by rw [ef,fi k hk,fj k hk,mul_zero,mul_zero,sub_self]) _ (hw j)
    rwa [ef,h₁,h₀ i j hij,mul_one,mul_zero,sub_zero] at hh
  have hh := zero (F i) (vanish q (mul_comm _ _) eq)
    (vanish r (by linarith) (mul_comm _ _)) fi _ (hw i)
  rw [h₁] at hh
  exact one_ne_zero hh

theorem reverse_avoid {A : Submodule ℝ W} {u v : W}
    (hu : u ∉ A) (hv : v ∉ A ⊔ ℝ ∙ u) : u ∉ A ⊔ ℝ ∙ v := by
  intro h
  obtain ⟨a,ha,b,hb,eq⟩ := Submodule.mem_sup.mp h
  obtain ⟨c,rfl⟩ := mem_span_singleton.mp hb
  by_cases hc : c = 0
  · rw [hc,zero_smul,add_zero] at eq
    exact hu (eq ▸ ha)
  apply hv
  apply (Submodule.smul_mem_iff _ hc).mp
  rw [eq_sub_of_add_eq' eq]
  exact Submodule.sub_mem _ (mem_sup_right (mem_span_singleton_self _)) (mem_sup_left ha)

theorem replaced_avoid {A : Submodule ℝ W} (j : t)
    (hx : x ∉ A) (avoid : ∀ i : t, w i.val ∉ A ⊔ ℝ ∙ x)
    (pair : ∀ i k : t, i ≠ k → w i.val ∉ A ⊔ ℝ ∙ w k.val)
    (v : ι → W) (hj : v j.val = x) (hk : ∀ l : t, l ≠ j → v l.val = w l.val) :
    ∀ i k : t, i ≠ k → v i.val ∉ A ⊔ ℝ ∙ v k.val := by
  intro i k ne
  by_cases hi : i = j
  · subst i
    rw [hj,hk k ne.symm]
    exact reverse_avoid hx (avoid k)
  rw [hk i hi]
  by_cases h : k = j
  · rw [h,hj]
    exact avoid i
  rw [hk k h]
  exact pair i k ne

theorem swapped_frame {F : t → W →L[ℝ] ℝ} {T : Submodule ℝ W}
    (h₁ : ∀ i : t, F i (w i.val) = 1) (h₀ : ∀ i j : t, i ≠ j → F i (w j.val) = 0)
    (rep : ∀ y ∈ T, ∑ i : t, F i y • w i.val = y)
    (j : t) (hx : 0 < F j x) (hs : 0 < F j q + F j r)
    (hp : ∀ l : t, l ≠ j → F l x * (F j q + F j r) < F j x * (F l q + F l r))
    (v : ι → W) (hj : v j.val = x) (hk : ∀ l : t, l ≠ j → v l.val = w l.val)
    (xt : x ∈ T) :
    ∃ G : t → W →L[ℝ] ℝ, (∀ i : t, G i (v i.val) = 1) ∧
      (∀ i k : t, i ≠ k → G i (v k.val) = 0) ∧
      (∀ y ∈ T, ∑ i : t, G i y • v i.val = y) ∧ ∀ l, 0 < G l q + G l r := by
  classical
  let g := (F j x)⁻¹ • F j
  let G := fun i : t => if i = j then g else F i - F i x • g
  have gj (z : W) : G j z = F j z / F j x := by
    simp [G,g,div_eq_inv_mul]
  have gi (i : t) (ne : i ≠ j) (z : W) :
      G i z = F i z - F i x * G j z := by simp [G,ne]
  have one : G j x = 1 := by rw [gj,div_self hx.ne']
  have van (l : t) (ne : l ≠ j) : G j (w l.val) = 0 := by rw [gj,h₀ _ _ ne.symm,zero_div]
  refine ⟨G,?_,?_,?_,?_⟩
  · intro i
    by_cases e : i = j
    · rwa [e,hj]
    rw [hk i e,gi i e,van _ e,mul_zero,sub_zero,h₁]
  · intro i k ne
    by_cases e : k = j
    · subst k
      rw [hj,gi i ne,one,mul_one,sub_self]
    rw [hk k e]
    by_cases f : i = j
    · rw [f,van _ e]
    rw [gi i f,van _ e,h₀ i k ne,mul_zero,sub_zero]
  · intro y hy
    have eq (i : t) : G i y • v i.val =
        (F i y • w i.val - G j y • (F i x • w i.val)) +
          (if i = j then G j y • x else 0) := by
      by_cases e : i = j
      · subst i
        rw [hj,ite_eq_left rfl,smul_smul,gj,div_mul_cancel₀ _ hx.ne',sub_self,zero_add]
      rw [hk _ e,ite_eq_right e,add_zero,gi _ e,sub_smul,smul_smul,mul_comm (F i x)]
    simp_rw [eq]
    rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.smul_sum,rep x xt,rep y hy]
    simp
  intro l
  by_cases e : l = j
  · rw [e,gj,gj,← add_div]
    exact div_pos hs hx
  rw [gi _ e,gi _ e,gj,gj]
  have a := (div_lt_iff₀ hx).mpr (show F l x * (F j q + F j r) <
      (F l q + F l r) * F j x by rw [mul_comm _ (F j x)]; exact hp _ e)
  rw [mul_add,add_div,mul_div_assoc,mul_div_assoc] at a
  linarith

theorem no_second_exchange {F : t → W →L[ℝ] ℝ} {T : Submodule ℝ W}
    (h₁ : ∀ i : t, F i (w i.val) = 1) (h₀ : ∀ i j : t, i ≠ j → F i (w j.val) = 0)
    (rep : ∀ y ∈ T, ∑ i : t, F i y • w i.val = y)
    (hc : t.card = 4) (ht : finrank ℝ T = 4)
    (ha : finrank ℝ (ℝ ∙ q ⊔ ℝ ∙ r : Submodule ℝ W) = 2)
    (hl : ℝ ∙ q ⊔ ℝ ∙ r ≤ T) (hw : ∀ i : t, w i.val ∈ T)
    (pair : ∀ i k : t, i ≠ k → w i.val ∉ (ℝ ∙ q ⊔ ℝ ∙ r) ⊔ ℝ ∙ w k.val)
    (hx : x ∉ ℝ ∙ q ⊔ ℝ ∙ r) (avoid : ∀ i : t, w i.val ∉ (ℝ ∙ q ⊔ ℝ ∙ r) ⊔ ℝ ∙ x)
    (xt : x ∈ T) (hm : RayAccess S (-x)) (hneg : -x ∈ S) (he : contactGerm S (-x) = T)
    (hq : q ∈ TestCone S P) (hr : r ∈ TestCone S P)
    (hs : ∀ l, 0 < F l q + F l r)
    (g : W →L[ℝ] ℝ) (hg : ∀ k : t, 0 < g (w k.val)) (gx : 0 < g x)
    (j : t) (hp : PivotTest S P w t j x)
    (v : ι → W) (hj : v j.val = x) (hk : ∀ l : t, l ≠ j → v l.val = w l.val)
    (pivot : ∀ᶠ y in 𝓝 (-x), y ∈ S → ∀ k : W →L[ℝ] ℝ,
      0 < k y → (∀ l : t, 0 < k (v l.val)) → ∃ a : t, PivotTest S P v t a y) : False := by
  have nn (l k : t) : 0 ≤ F l (w k.val) := by
    by_cases e : l = k
    · rw [e,h₁]; norm_num
    rw [h₀ _ _ e]
  have minor := frame_minor h₁ h₀ hc ht ha hl hw pair
  obtain ⟨pos,bound⟩ := positive_after_pivot hq hr hs h₀ nn minor g hg gx hp
  obtain ⟨G,g₁,g₀,gr,gs⟩ := swapped_frame h₁ h₀ rep j pos (hs j) bound v hj hk xt
  have hv (l : t) : v l.val ∈ T := by
    by_cases e : l = j
    · rwa [e,hj]
    rw [hk _ e]
    exact hw l
  obtain ⟨l,k,_,_,ne,eq⟩ := equal_ratio_of_opposite j hj.symm hm (by rwa [he]) hneg hq hr gs g₀ g₁
    (by rwa [he]) pivot
  exact frame_minor g₁ g₀ hc ht ha hl hv (replaced_avoid j hx avoid pair v hj hk) l k ne eq

end LeanSolid.RigidBody.Grasping
