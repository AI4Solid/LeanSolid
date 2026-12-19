module

public import LeanSolid.RigidBody.GraspingOblique
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Returning successive choices to the original four indices. -/
@[expose] public section
noncomputable section
namespace LeanSolid.RigidBody.Grasping

open LeanSolid.Math Filter Set Module Submodule
open scoped Topology

local notation "V" => Vector 3
local notation "W" => SpatialWrench



variable {ι : Type*} {S : Set W} {P : Submodule ℝ W} {t : Finset ι}
  {w : ι → W} {x q r : W}



variable [DecidableEq ι]

theorem transfer_two {κ : Type*} [DecidableEq κ] (e : ι ↪ κ) {i m : κ}
    {u : κ → W} (he : ∀ k, u (e k) = w k)
    (hp : TwoPivots S P (t.map e) i m u) :
    ∃ j : t, PivotTest S P w t j (u i) ∧
      ∀ g : W →L[ℝ] ℝ, 0 < g (u m) →
        (∀ k : t, 0 < g (Function.update w j.val (u i) k.val)) →
        ∃ l : t, PivotTest S P (Function.update w j.val (u i)) t l (u m) := by
  obtain ⟨⟨b,hb⟩,first,second⟩ := hp
  obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hb
  let j : t := ⟨a,ha⟩
  refine ⟨j,?_,?_⟩
  · intro k hk hl
    apply first k hk
    rintro ⟨c,hc⟩ ne
    obtain ⟨d,hd,rfl⟩ := Finset.mem_map.mp hc
    change 0 < k (u (e d))
    rw [he]
    exact hl ⟨d,hd⟩ (fun eq => ne (Subtype.ext (congrArg e (congrArg Subtype.val eq))))
  intro g gm good
  have gi : 0 < g (u i) := by simpa using good j
  have rest (k : t) (ne : k ≠ j) : 0 < g (w k.val) := by
    simpa [Function.update_of_ne (show k.val ≠ j.val from fun eq => ne (Subtype.ext eq))]
      using good k
  obtain ⟨⟨c,hc⟩,test⟩ := second g gi gm (by
    rintro ⟨d,hd⟩ ne
    obtain ⟨l,hl,rfl⟩ := Finset.mem_map.mp hd
    change 0 < g (u (e l))
    rw [he]
    exact rest ⟨l,hl⟩ (fun eq => ne (Subtype.ext (congrArg e (congrArg Subtype.val eq)))))
  rcases Finset.mem_insert.mp hc with rfl|hc'
  · refine ⟨j,?_⟩
    intro f fm h
    apply test f fm
    rintro ⟨d,hd⟩ ne
    obtain ⟨da,dm⟩ := Finset.mem_erase.mp ((Finset.mem_insert.mp hd).resolve_left
      (fun eq => ne (Subtype.ext eq)))
    obtain ⟨l,hl,rfl⟩ := Finset.mem_map.mp dm
    have neq : l ≠ j.val := fun eq => da (congrArg e eq)
    change 0 < f (u (e l))
    rw [he]
    simpa [Function.update_of_ne neq] using h ⟨l,hl⟩ (fun eq => neq (congrArg Subtype.val eq))
  obtain ⟨ca,cm⟩ := Finset.mem_erase.mp hc'
  obtain ⟨l,hl,rfl⟩ := Finset.mem_map.mp cm
  refine ⟨⟨l,hl⟩,?_⟩
  intro f fm h
  apply test f fm
  rintro ⟨d,hd⟩ ne
  rcases Finset.mem_insert.mp hd with rfl|hd'
  · simpa using h j (fun eq => ca (congrArg e (congrArg Subtype.val eq).symm))
  obtain ⟨da,dm⟩ := Finset.mem_erase.mp hd'
  obtain ⟨k,hk,rfl⟩ := Finset.mem_map.mp dm
  have neq : k ≠ j.val := fun eq => da (congrArg e eq)
  change 0 < f (u (e k))
  rw [he]
  simpa [Function.update_of_ne neq] using h ⟨k,hk⟩
    (fun eq => ne (Subtype.ext (congrArg e (congrArg Subtype.val eq))))

variable [Fintype ι]

theorem LocalSpans.no_oblique_frame (hd : finrank ℝ W = 6) (h : LocalSpans S (contactGerm S))
    (hw : ∀ i, w i ∈ S) (hs : StableSpans S w) (hn : ¬ SevenAvailable S)
    {s : Finset ι} (hsp : CircuitSupport w s) (hts : t ⊆ s) (hc : t.card = 4)
    (hp : finrank ℝ (wrenchFlat w s) = 5)
    (ht : finrank ℝ (wrenchFlat w t) = 4)
    (hgerm : ∀ j ∈ t, contactGerm S (w j) = wrenchFlat w t)
    (ha : finrank ℝ (ℝ ∙ q ⊔ ℝ ∙ r : Submodule ℝ W) = 2)
    (hl : ℝ ∙ q ⊔ ℝ ∙ r ≤ wrenchFlat w t)
    (pair : ∀ i k : t, i ≠ k → w i.val ∉ (ℝ ∙ q ⊔ ℝ ∙ r) ⊔ ℝ ∙ w k.val)
    (hx : x ∉ ℝ ∙ q ⊔ ℝ ∙ r) (avoid : ∀ i : t, w i.val ∉ (ℝ ∙ q ⊔ ℝ ∙ r) ⊔ ℝ ∙ x)
    (xs : x ∈ S) (ex : contactGerm S x = wrenchFlat w t)
    (hm : RayAccess S (-x)) (hneg : -x ∈ S) (he : contactGerm S (-x) = wrenchFlat w t)
    (hq : q ∈ TestCone S (wrenchFlat w s)) (hr : r ∈ TestCone S (wrenchFlat w s))
    (g : W →L[ℝ] ℝ) (hg : ∀ k ∈ t, 0 < g (w k)) (gx : 0 < g x) : False := by
  classical
  have mem (i : t) := in_wrenchFlat w i.property
  have sub := wrenchFlat_mono w hts
  have h4 : finrank ℝ (wrenchFlat w s ⊓ wrenchFlat w t : Submodule ℝ W) = 4 := by
    rwa [inf_eq_right.mpr sub]
  obtain ⟨F,h₁,h₀,rep⟩ := load_coordinates (w:=w) (t:=t) (ht.trans hc.symm)
  have nn (l k : t) : 0 ≤ F l (w k.val) := by
    by_cases e : l = k
    · rw [e,h₁]; norm_num
    rw [h₀ _ _ e]
  have minor := frame_minor h₁ h₀ hc ht ha hl mem pair
  have nonneg (z) (hz : z ∈ TestCone S (wrenchFlat w s)) (l : t) : 0 ≤ F l z := by
    apply test_nonnegative hz g
    intro a pa f ef u hu v hv pu nv
    apply h.local_sign hd hw hs hn hsp hts (D:=wrenchFlat w t) _ (by omega)
      hp h4 f _ ef _ hu hv pu nv
    · intro j hj
      rw [← hgerm _ hj]
      exact eventually_contactGerm S _
    intro j hj mj
    have jt := hsp.shared_only hts hc.ge hp le_rfl h4 hj mj
    exact add_pos_of_nonneg_of_pos (nn l ⟨j,jt⟩) (mul_pos pa (hg _ jt))
  have pos (l : t) : 0 < F l q + F l r := by
    obtain ⟨k,hk⟩ := Finset.card_pos.mp
      (show 0 < ((Finset.univ : Finset t).erase l).card by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_coe,hc]
        decide)
    by_contra! bad
    have eq : F l q = 0 := by linarith [nonneg q hq l,nonneg r hr l]
    have er : F l r = 0 := by linarith [nonneg q hq l,nonneg r hr l]
    exact minor l k (Finset.mem_erase.mp hk).1.symm (by rw [eq,er,zero_mul,mul_zero])
  have both (y) (hy : y ∈ S) (ey : contactGerm S y = wrenchFlat w t) :=
    transfer_two (w:=w) _ (fun _ => rfl)
      (h.prescribed_twice hd hw hs hn hsp hts hc.ge hp ht sub hgerm xs hy ex ey g hg gx)
  obtain ⟨j,pj,_⟩ := both _ hneg he
  have pg (i : t) := hg _ i.property
  apply no_second_exchange h₁ h₀ rep hc ht ha hl mem pair hx avoid
    (ex ▸ mem_contactGerm S _ xs) hm hneg he hq hr pos g pg gx j pj
    (Function.update w j.val x) (Function.update_self _ _ _)
    (fun l ne => Function.update_of_ne (fun eq => ne (Subtype.ext eq)) _ _)
  filter_upwards [h.near_four ht hneg he] with y ey hy
  obtain ⟨l,pl,second⟩ := both _ hy (ey hy)
  have eq := unique_first_pivot hq hr pos h₀ nn minor g pg gx pj pl
  subst l
  exact second

end LeanSolid.RigidBody.Grasping
