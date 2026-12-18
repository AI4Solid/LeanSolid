module

public import LeanSolid.RigidBody.GraspingConePlane
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Linarith

/-! Four wrenches suffice in dimension three when no wrench direction
is locally isolated. This avoids regularity assumptions on the locus of
maximal inscribed disks. -/
@[expose] public section
noncomputable section
namespace LeanSolid.RigidBody.Grasping

open LeanSolid.Math Filter Set Metric
open scoped Topology

open Module Submodule

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {ι : Type*} [Fintype ι] {w : ι → W}

private theorem positive_value (hc : IsFormClosure w) (f : W →ₗ[ℝ] ℝ)
    (hf : f ≠ 0) : ∃ i, 0 < f (w i) := by
  obtain ⟨x,hx⟩ : ∃ x, f x ≠ 0 := by
    by_contra! h
    exact hf (LinearMap.ext h)
  obtain ⟨a,ha,he⟩ := hc (-((f x)⁻¹ • x))
  rw [Fintype.linearCombination_apply,neg_neg] at he
  have hh := congrArg f he
  simp only [map_sum,map_smul,smul_eq_mul,inv_mul_cancel₀ hx] at hh
  by_contra! hn
  have hn' : ∑ i, a i * f (w i) ≤ 0 :=
    Finset.sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (ha i).le (hn i)
  linarith

variable [FiniteDimensional ℝ W]

/-- Two contacts strictly on opposite sides of a plane, with a positive
combination in the plane. -/
theorem crossing_pair (hd : finrank ℝ W = 3) (hc : IsFormClosure w)
    {P : Submodule ℝ W} (hp : finrank ℝ P = 2) :
    ∃ (i j : ι) (a b : ℝ), i ≠ j ∧ w i ∉ P ∧ w j ∉ P ∧
      0 < a ∧ 0 < b ∧ a • w i + b • w j ∈ P := by
  have ht : P < ⊤ := lt_top_of_finrank_lt_finrank (by omega)
  obtain ⟨f,hf,hker⟩ := P.exists_dual_map_eq_bot_of_lt_top ht inferInstance
  have hle : P ≤ LinearMap.ker f := by
    intro x hx
    rw [LinearMap.mem_ker,← Submodule.mem_bot ℝ,← hker]
    exact ⟨x,hx,rfl⟩
  have hlt : LinearMap.ker f < ⊤ := lt_top_iff_ne_top.mpr
    (fun he => hf (LinearMap.ker_eq_top.mp he))
  have hr := Submodule.finrank_lt_finrank_of_lt hlt
  rw [finrank_top] at hr
  have eq := Submodule.eq_of_le_of_finrank_le hle (by omega)
  obtain ⟨i,hi⟩ := positive_value hc f hf
  obtain ⟨j,hj⟩ := positive_value hc (-f) (neg_ne_zero.mpr hf)
  rw [LinearMap.neg_apply] at hj
  rw [eq]
  refine ⟨i,j,-f (w j),f (w i),?_,?_,?_,hj,hi,?_⟩
  · intro he; subst j; linarith
  · exact fun h => hi.ne' (LinearMap.mem_ker.mp h)
  · intro h; exact (neg_pos.mp hj).ne (LinearMap.mem_ker.mp h)
  · rw [LinearMap.mem_ker,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    ring

omit [Fintype ι] in
private theorem extends_plane {P Q : Submodule ℝ W} (hd : finrank ℝ W = 3)
    (hp : finrank ℝ P = 2) (hle : P ≤ Q) {x : W} (hx : x ∈ Q) (hn : x ∉ P) :
    Q = ⊤ := by
  have hlt : P < Q := lt_of_le_not_ge hle (fun e => hn (e hx))
  have hr := Submodule.finrank_lt_finrank_of_lt hlt
  exact Submodule.eq_top_of_finrank_eq (by have := Submodule.finrank_le Q; omega)

private theorem four_from_plane [DecidableEq ι] (hd : finrank ℝ W = 3)
    (hc : IsFormClosure w) {S : Set W} (hv : ∀ i, w i ∈ S)
    (hm : MovingRays S) (hs : StableSpans S w)
    {s : Finset ι} {b : ι → ℝ} (hb : ∀ i ∈ s, 0 < b i)
    (he : ∑ i ∈ s, b i • w i = 0) (hp : finrank ℝ (wrenchFlat w s) = 2) :
    ∃ t : Finset ι, t.card ≤ 4 ∧ IsFormClosure (fun i : t => w i.val) := by
  let P := wrenchFlat w s
  obtain ⟨i,j,a,c,hij,hi,hj,ha,hc',hz⟩ := crossing_pair hd hc hp
  let z := a • w i + c • w j
  have hn : z ≠ 0 := by
    intro h
    apply hs.separate hv hm hij
    apply (Submodule.smul_mem_iff _ ha.ne').mp
    rw [eq_neg_of_add_eq_zero_left h]
    exact neg_mem (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  obtain ⟨t,ht,hl,d,hpos,hsum⟩ := balance_on_span w s b hb he (P.neg_mem hz)
  have le := wrenchFlat_mono w ht
  have hcard : t.card ≤ 2 := by
    rw [← wrenchFlat_rank hl,← hp]
    exact Submodule.finrank_mono le
  have hni : i ∉ s := fun h => hi (in_wrenchFlat w h)
  have hnj : j ∉ s := fun h => hj (in_wrenchFlat w h)
  have htwo : t.card = 2 := by
    by_contra hne
    have hn₀ : t.card ≠ 0 := by
      intro h
      rw [Finset.card_eq_zero.mp h,Finset.sum_empty] at hsum
      exact hn (neg_eq_zero.mp hsum.symm)
    obtain ⟨k,rfl⟩ := Finset.card_eq_one.mp (show t.card = 1 by omega)
    have hk := ht (Finset.mem_singleton_self k)
    have dk := hpos k (Finset.mem_singleton_self k)
    rw [Finset.sum_singleton] at hsum
    let Q := span ℝ (w '' ({i,j} : Set ι))
    have hq : finrank ℝ Q ≤ 2 := by
      refine (finrank_span_le_ncard _ (((finite_singleton j).insert i).image w)).trans ?_
      rw [image_insert_eq,image_singleton]
      exact (ncard_insert_le _ _).trans (by simp)
    have qi : w i ∈ Q := subset_span (mem_image_of_mem w (by simp : i ∈ ({i,j} : Set ι)))
    have qj : w j ∈ Q := subset_span (mem_image_of_mem w (by simp : j ∈ ({i,j} : Set ι)))
    have qk : w k ∈ Q := by
      apply (Submodule.smul_mem_iff Q dk.ne').mp
      rw [hsum]
      exact Q.neg_mem (Q.add_mem (Q.smul_mem _ qi) (Q.smul_mem _ qj))
    have hk' : k ∉ ({i,j} : Set ι) := by
      simp [ne_of_mem_of_not_mem hk hni,ne_of_mem_of_not_mem hk hnj]
    have eq := hm.unique_plane (hv k) hp.le hq (stable_balanced_flat hs hb he hk)
      (hs.local_span k _ hk' qk)
    exact hi (eq.symm ▸ qi)
  have hp' := Submodule.eq_of_le_of_finrank_le le
    (by rw [hp,wrenchFlat_rank hl,htwo])
  let u := insert i (insert j t)
  have htu : t ⊆ u := (Finset.subset_insert j t).trans (Finset.subset_insert i _)
  have hfull : wrenchFlat w u = ⊤ := extends_plane hd hp
    (hp' ▸ wrenchFlat_mono w htu : wrenchFlat w s ≤ wrenchFlat w u)
    (in_wrenchFlat w (Finset.mem_insert_self _ _)) hi
  have hti : i ∉ t := fun h => hni (ht h)
  have htj : j ∉ t := fun h => hnj (ht h)
  have hin : i ∉ insert j t := by simp [hij,hti]
  let l := Function.update (Function.update d j c) i a
  have heq (k) (hk : k ∈ t) : l k = d k := by
    simp [l,Function.update_of_ne (ne_of_mem_of_not_mem hk hti),
      Function.update_of_ne (ne_of_mem_of_not_mem hk htj)]
  refine ⟨u,by simp [u,Finset.card_insert_of_notMem hin,Finset.card_insert_of_notMem htj,htwo],
    closure_of_full_balance w u l ?_ ?_ hfull⟩
  · intro k hk
    simp only [u,Finset.mem_insert] at hk
    rcases hk with rfl|rfl|hk
    · simpa [l] using ha
    · simpa [l,Function.update_of_ne hij.symm] using hc'
    · rw [heq k hk]; exact hpos k hk
  · unfold u
    rw [Finset.sum_insert hin,Finset.sum_insert htj,
      Finset.sum_congr rfl (fun k hk => congrArg (fun r : ℝ => r • w k) (heq k hk)),
      hsum,← add_assoc]
    simp [l,Function.update_of_ne hij.symm]

/-- Four available contacts suffice in a three-dimensional real wrench
space. Only local movement of the rays and global positive spanning are
needed. The available set need not be connected or globally smooth. -/
theorem four_of_moving_rays (hd : finrank ℝ W = 3) {S : Set W}
    (hm : MovingRays S) (hc : IsPositiveSpanning (fun x : S => x.val)) :
    ∃ u : Fin 4 → W, (∀ i, u i ∈ S) ∧ IsFormClosure u := by
  classical
  obtain ⟨t,ht⟩ := exists_finite_formClosure _ hc
  obtain ⟨u,hu,hg,hs⟩ := exists_stable_grasp (S := S) (fun i => i.val.property) ht
  have hcard := finrank_lt_card_of_formClosure hg (by omega)
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card t by omega)
  obtain ⟨s,b,hi,hb,hpos,he⟩ := small_balance hg i
  have hr := hm.rank (hu i) (stable_balanced_flat hs hpos he hi)
  have hle := Submodule.finrank_le (wrenchFlat u s)
  have hsmall : ∃ a : Finset t, a.card ≤ 4 ∧ IsFormClosure (fun j : a => u j.val) := by
    by_cases h : finrank ℝ (wrenchFlat u s) = 2
    · exact four_from_plane hd hg hu hm hs hpos he h
    exact ⟨s,by omega,closure_of_full_balance u s b hpos he
      (Submodule.eq_top_of_finrank_eq (by omega))⟩
  obtain ⟨a,ha,hclose⟩ := hsmall
  have hl := finrank_lt_card_of_formClosure hclose (by omega)
  have eq : Fintype.card a = 4 := by rw [Fintype.card_coe] at hl ⊢; omega
  let e := (Fintype.equivFinOfCardEq eq).symm
  refine ⟨fun j => u (e j).val,fun j => hu _,?_⟩
  intro x
  obtain ⟨f,hf,hz⟩ := hclose x
  refine ⟨fun j => f (e j),fun j => hf _,?_⟩
  rw [Fintype.linearCombination_apply] at hz ⊢
  exact (e.sum_comp (fun j => f j • u j.val)).trans hz

end LeanSolid.RigidBody.Grasping
