module

public import LeanSolid.RigidBody.GraspingFacet

/-! Confinement of three-point balances with transverse moment motion. -/
@[expose] public section
noncomputable section
namespace LeanSolid.RigidBody.Grasping

open LeanSolid.Math Filter Set Module Submodule
open scoped Topology

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [FiniteDimensional ℝ W] {ι : Type*} [Fintype ι] {w : ι → W} {S : Set W}

theorem LocalSpans.triangle_in_plane (hd : finrank ℝ W = 6) (h : LocalSpans S (contactGerm S))
    (hw : ∀ i, w i ∈ S) (hs : StableSpans S w) (hn : ¬ SevenAvailable S)
    (hc : IsPositiveSpanning (fun x : S => x.val))
    {s d t : Finset ι} (hsp : CircuitSupport w s) (hdf : CircuitSupport w d)
    (hts : t ⊆ s) (htd : t ⊆ d)
    (hp : finrank ℝ (wrenchFlat w s) = 5) (hq : finrank ℝ (wrenchFlat w d) = 5)
    (heq : wrenchFlat w s ⊓ wrenchFlat w d = wrenchFlat w t)
    (ht : finrank ℝ (wrenchFlat w t) = 4)
    {x y z : W} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
    (xn : x ≠ 0) (yn : y ≠ 0) (zn : z ≠ 0)
    (bal : x + y + z = 0) {p : ℝ → W} {v : W} (h0 : p 0 = x)
    (hv : HasDerivAt p v 0) (hm : ∀ᶠ u in 𝓝 (0 : ℝ), p u ∈ S)
    {Y : Type*} [AddCommGroup Y] [Module ℝ Y] (B : W →ₗ[ℝ] Y)
    (by' : B y = 0) (bz : B z = 0) (bv : B v ≠ 0) :
    x ∈ wrenchFlat w s := by
  classical
  by_contra hxs
  have hxt : x ∉ wrenchFlat w t := fun h => hxs (wrenchFlat_mono w hts h)
  have hbx : B x = 0 := by
    have hh := congrArg B bal
    simpa only [map_add,by',bz,add_zero,map_zero] using hh
  have hm' : ChangesRay S x := by
    refine ⟨p,v,hv,h0,hm,?_⟩
    intro hmem
    obtain ⟨r,rfl⟩ := mem_span_singleton.mp hmem
    exact bv (by rw [map_smul,hbx,smul_zero])
  obtain ⟨k,hk,hk'⟩ := h.anchor_separator hd hc hn hw hs hsp hdf hts htd hp hq heq ht
    x ⟨hx,fun le => hxt (le (mem_contactGerm S x hx))⟩ xn hm'
  obtain ⟨i,hi,hi'⟩ : ∃ i ∈ s, i ∉ t := by
    by_contra! hh
    have eq := Finset.Subset.antisymm (show s ⊆ t from fun _ hi => hh _ hi) hts
    rw [eq,ht] at hp
    contradiction
  obtain ⟨g,hg⟩ := hsp.positive_except hi
  have hr : finrank ℝ (wrenchFlat w s ⊓ wrenchFlat w d : Submodule ℝ W) = 4 := by rwa [heq]
  have aux (a b : W) (ha : a ∈ S) (hb : b ∈ S) (bn : b ≠ 0)
      (ba : B a = 0) (bb : B b = 0) (eq : x + a + b = 0) : k b ≤ 0 := by
    by_contra! hpos
    have hl : contactGerm S b ≤ wrenchFlat w t := by
      by_contra he
      exact hpos.not_ge (hk' b ⟨hb,he⟩)
    have he : contactGerm S b = wrenchFlat w t := by
      by_contra hne
      obtain ⟨j,hj⟩ := Finset.card_pos.mp (show 0 < t.card by
        have := rank_le_card w t; omega)
      have ht' : contactGerm S (w j) = wrenchFlat w t := by
        exact (h.small hw (fun l hlt => by
          rw [← heq]
          exact le_inf (hsp.localSpans h hw hs l (hts hlt)) (hdf.localSpans h hw hs l (htd hlt)))
          (by rw [ht]; decide) j hj).symm
      have hh := h.join _ hb _ (hw j) (by rwa [ht'])
      rw [ht',sup_eq_right.mpr hl,ht] at hh
      omega
    have hb' := hl (mem_contactGerm S b hb)
    have ha' : a ∉ wrenchFlat w s := by
      intro hh
      apply hxs
      rw [show x = -(a+b) from eq_neg_of_add_eq_zero_left (by rwa [← add_assoc])]
      exact neg_mem (Submodule.add_mem _ hh (wrenchFlat_mono w hts hb'))
    obtain ⟨l,hl',hlb⟩ := separate_from_zero_near (w := w) bn t g
      (fun j hj => hg j (hts hj) (ne_of_mem_of_not_mem hj hi'))
    obtain ⟨m,em,hm'⟩ := h.adjust hd hw hs hn hc hsp hdf hts htd
      (ht.ge.trans (rank_le_card w t)) hp hq hr l hl'
    rw [heq] at em hm'
    have mb := congrArg m eq
    rw [map_add,map_add,map_zero,em _ hb'] at mb
    have ma := hm' a ha (fun hh => ha' (wrenchFlat_mono w hts hh))
    have mx := hm' x hx hxt
    have lb : 0 < l b := lt_of_le_of_ne (by linarith) (Ne.symm hlb)
    exact bv (h.triangle_deriv hd hw hs hn hc hsp hdf hts htd hp hq heq ht hb he l hl' lb
      ha hxs eq h0 hv hm B ba bb)
  have h₁ := aux y z hy hz zn by' bz bal
  have h₂ := aux z y hz hy yn bz by' (by rwa [add_right_comm])
  have hh := congrArg k bal
  rw [map_add,map_add,map_zero] at hh
  linarith

theorem LocalSpans.triangle_four (hd : finrank ℝ W = 6) (h : LocalSpans S (contactGerm S))
    (hc : IsPositiveSpanning (fun x : S => x.val)) (hn : ¬ SevenAvailable S) :
    ∃ T : Submodule ℝ W, finrank ℝ T = 4 ∧ (∃ u ∈ S, contactGerm S u = T) ∧
      (∀ x ∈ Escapes S T, x ≠ 0 → ChangesRay S x →
        ∃ k : W →L[ℝ] ℝ, k x < 0 ∧ ∀ y ∈ Escapes S T, k y ≤ 0) ∧
      ∀ (B : W →ₗ[ℝ] ℝ) (x y z : W), x ∈ S → y ∈ S → z ∈ S → x ≠ 0 → y ≠ 0 → z ≠ 0 →
        x + y + z = 0 → B y = 0 → B z = 0 →
        ∀ (p : ℝ → W) (v : W), p 0 = x → HasDerivAt p v 0 →
          (∀ᶠ u in 𝓝 (0 : ℝ), p u ∈ S) → B v ≠ 0 → x ∈ T := by
  classical
  obtain ⟨a,ha⟩ := exists_finite_formClosure _ hc
  obtain ⟨u,hu,hg,hs⟩ := exists_stable_grasp (S := S) (fun i => i.val.property) ha
  obtain ⟨s,d,t,hsp,hdf,hts,htd,hp,hq,he,ht,hl⟩ :=
    h.anchors hd hu hs hg (no_small_closure hd hn hu)
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < t.card by have := rank_le_card u t; omega)
  refine ⟨_,ht,⟨u i,hu i,hl i hi⟩,h.anchor_separator hd hc hn hu hs hsp hdf hts htd hp hq he ht,?_⟩
  intro B x y z hx hy hz xn yn zn bal by' bz p v h0 hv hm bv
  rw [← he]
  exact ⟨h.triangle_in_plane hd hu hs hn hc hsp hdf hts htd hp hq he ht hx hy hz
      xn yn zn bal h0 hv hm B by' bz bv,
    h.triangle_in_plane hd hu hs hn hc hdf hsp htd hts hq hp (by rwa [inf_comm]) ht
      hx hy hz xn yn zn bal h0 hv hm B by' bz bv⟩



end LeanSolid.RigidBody.Grasping
