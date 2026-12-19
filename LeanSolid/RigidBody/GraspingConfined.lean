module

public import LeanSolid.RigidBody.GraspingResidual
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-! Local confinement on the positive side of the shared contact cone. -/
@[expose] public section
noncomputable section
namespace LeanSolid.RigidBody.Grasping

open LeanSolid.Math Filter Set Module Submodule
open scoped Topology

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [FiniteDimensional ℝ W] {ι : Type*} [Fintype ι] {w : ι → W} {S : Set W}
  {L : W → Submodule ℝ W}


omit [Fintype ι] [FiniteDimensional ℝ W] in
theorem CircuitSupport.shared_only {s t : Finset ι} (h : CircuitSupport w s)
    (ht : t ⊆ s) (ht4 : 4 ≤ t.card) (hp : finrank ℝ (wrenchFlat w s) = 5)
    {Q : Submodule ℝ W} (hl : wrenchFlat w t ≤ Q)
    (hr : finrank ℝ (wrenchFlat w s ⊓ Q : Submodule ℝ W) = 4)
    {j : ι} (hj : j ∈ s) (hq : w j ∈ Q) : j ∈ t := by
  classical
  by_contra hne
  obtain ⟨i,hi,hi'⟩ : ∃ i ∈ s, w i ∉ Q := by
    by_contra! hh
    have le : wrenchFlat w s ≤ Q := span_le.mpr (by rintro _ ⟨k,hk,rfl⟩; exact hh k hk)
    rw [inf_eq_left.mpr le,hp] at hr
    contradiction
  obtain ⟨hc,b,hb,he⟩ := h
  have hs : insert j t = s.erase i := by
    apply Finset.eq_of_subset_of_card_le
    · intro k hk
      rcases Finset.mem_insert.mp hk with rfl|hk
      · exact Finset.mem_erase.mpr ⟨fun eq => hi' (eq ▸ hq),hj⟩
      exact Finset.mem_erase.mpr ⟨fun eq => hi' (hl (in_wrenchFlat w (eq ▸ hk))),ht hk⟩
    rw [Finset.card_insert_of_notMem hne,Finset.card_erase_of_mem hi]
    omega
  have hm : -(b i • w i) ∈ Q := by
    rw [← eq_neg_of_add_eq_zero_left ((Finset.sum_erase_add _ _ hi).trans he),← hs]
    apply Submodule.sum_mem
    intro k hk
    apply Submodule.smul_mem
    rcases Finset.mem_insert.mp hk with rfl|hk
    · exact hq
    exact hl (in_wrenchFlat w hk)
  exact hi' ((Submodule.smul_mem_iff _ (hb i hi).ne').mp (neg_mem_iff.mp hm))

theorem LocalSpans.positive_germ (hd : finrank ℝ W = 6) (h : LocalSpans S L)
    (hw : ∀ i, w i ∈ S) (hs : StableSpans S w) (hn : ¬ SevenAvailable S)
    (hc : IsPositiveSpanning (fun x : S => x.val))
    {s d t : Finset ι} (hsp : CircuitSupport w s) (hdf : CircuitSupport w d)
    (hts : t ⊆ s) (htd : t ⊆ d) (ht4 : 4 ≤ t.card)
    (hp5 : finrank ℝ (wrenchFlat w s) = 5)
    (h4 : finrank ℝ (wrenchFlat w s ⊓ wrenchFlat w d : Submodule ℝ W) = 4)
    (g : W →L[ℝ] ℝ) (hg : ∀ i ∈ t, 0 < g (w i))
    {x : W} (hx : x ∈ wrenchFlat w s) (hp : 0 < g x) :
    contactGerm S x ≤ wrenchFlat w s := by
  let P := wrenchFlat w s
  obtain ⟨f,hf,hker⟩ := P.exists_dual_map_eq_bot_of_lt_top
    (lt_top_of_finrank_lt_finrank (by rw [hd]; exact lt_of_eq_of_lt hp5 (by decide))) inferInstance
  have hle : P ≤ LinearMap.ker f := by
    intro y hy
    rw [LinearMap.mem_ker,← Submodule.mem_bot ℝ,← hker]
    exact ⟨y,hy,rfl⟩
  have hlt : LinearMap.ker f < ⊤ := lt_top_iff_ne_top.mpr
    (fun he => hf (LinearMap.ker_eq_top.mp he))
  have hr := Submodule.finrank_lt_finrank_of_lt hlt
  rw [finrank_top,hd] at hr
  have eq := Submodule.eq_of_le_of_finrank_le hle (by change _ ≤ finrank ℝ (wrenchFlat w s); omega)
  have hf' (y : W) : y ∈ wrenchFlat w s ↔ f y = 0 := by
    change y ∈ P ↔ _
    rw [eq,LinearMap.mem_ker]
  have hh (k : W →L[ℝ] ℝ) (hk : k ≠ 0) (he : ∀ y, y ∈ wrenchFlat w s ↔ k y = 0) :
      ∀ᶠ z in 𝓝 x, z ∈ S → k z ≤ 0 := by
    obtain ⟨y,hy⟩ : ∃ y : S, k y.val < 0 := by
      by_contra! hnone
      exact (not_positiveSpanning_iff_separator _).mpr
        ⟨-k,neg_ne_zero.mpr hk,fun i => neg_nonpos.mpr (hnone i)⟩ hc
    let F := fun z => g ((-k y.val) • z + k z • y.val)
    have hF : Continuous F := by unfold F; fun_prop
    have hpos : 0 < F x := by
      simp only [F,(he x).mp hx,zero_smul,add_zero,map_smul,smul_eq_mul]
      exact mul_pos (neg_pos.mpr hy) hp
    filter_upwards [(hF.tendsto x).eventually (lt_mem_nhds hpos)] with z hz hzs
    exact le_of_not_gt fun hkz => hz.not_ge (h.residual_sign hd hw hs hn hsp hdf hts htd
      ht4 hp5 h4 k g he (fun _ hi hu => hg _ (hsp.shared_only hts ht4 hp5
        (wrenchFlat_mono w htd) h4 hi hu)) hzs y.property hkz hy)
  have hne : f.toContinuousLinearMap ≠ 0 := fun he =>
    hf (LinearMap.ext fun y => DFunLike.congr_fun he y)
  apply contactGerm_le
  filter_upwards [hh f.toContinuousLinearMap hne hf',
    hh (-f.toContinuousLinearMap) (neg_ne_zero.mpr hne)
      (fun y => (hf' y).trans neg_eq_zero.symm)] with z h₁ h₂ hz
  exact (hf' z).mpr (le_antisymm (h₁ hz) (neg_nonpos.mp (h₂ hz)))


omit [Fintype ι] [FiniteDimensional ℝ W] in
theorem separate_from_zero_near {x : W} (hx : x ≠ 0) (t : Finset ι)
    (g : W →L[ℝ] ℝ) (hg : ∀ i ∈ t, 0 < g (w i)) :
    ∃ k : W →L[ℝ] ℝ, (∀ i ∈ t, 0 < k (w i)) ∧ k x ≠ 0 := by
  by_cases he : g x = 0
  · obtain ⟨l,_,hl⟩ := exists_dual_vector ℝ x (norm_ne_zero_iff.mpr hx)
    have hh : ∀ᶠ a : ℝ in 𝓝 0, ∀ i : t, 0 < g (w i.val) + a * l (w i.val) := by
      apply eventually_all.mpr
      intro i
      have hc : Continuous (fun a : ℝ => g (w i.val) + a * l (w i.val)) := by fun_prop
      exact (hc.tendsto 0).eventually (lt_mem_nhds (by simpa using hg i i.property))
    obtain ⟨a,ha,hne⟩ := ((hh.filter_mono (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))).and
      self_mem_nhdsWithin).exists
    refine ⟨g + a • l,fun i hi => ha ⟨i,hi⟩,?_⟩
    change g x + a * l x ≠ 0
    rw [he,zero_add,hl]
    exact mul_ne_zero (show a ≠ 0 from hne) (norm_ne_zero_iff.mpr hx)
  exact ⟨g,hg,he⟩

theorem LocalSpans.one_confined (hd : finrank ℝ W = 6) (h : LocalSpans S L)
    (hc : IsPositiveSpanning (fun x : S => x.val)) (hn : ¬ SevenAvailable S) :
    ∃ T : Submodule ℝ W, finrank ℝ T = 4 ∧
      ∀ x ≠ (0 : W), MovingOpposite S x →
        contactGerm S x ≤ T ∨ contactGerm S (-x) ≤ T := by
  classical
  obtain ⟨a,ha⟩ := exists_finite_formClosure _ hc
  obtain ⟨u,hu,hg,hs⟩ := exists_stable_grasp (S := S) (fun i => i.val.property) ha
  obtain ⟨s,d,t,hsp,hdf,hts,htd,hp,hq,he,ht,hl⟩ :=
    h.anchors hd hu hs hg (no_small_closure hd hn hu)
  have hr : finrank ℝ (wrenchFlat u s ⊓ wrenchFlat u d : Submodule ℝ W) = 4 := by rwa [he]
  have ht4 := ht.ge.trans (rank_le_card u t)
  have hr' : finrank ℝ (wrenchFlat u d ⊓ wrenchFlat u s : Submodule ℝ W) = 4 := by rwa [inf_comm]
  obtain ⟨i,hi,hi'⟩ : ∃ i ∈ s, i ∉ t := by
    by_contra! hh
    have eq := Finset.Subset.antisymm (show s ⊆ t from fun _ hi => hh _ hi) hts
    rw [eq,ht] at hp
    contradiction
  obtain ⟨g,hg'⟩ := hsp.positive_except hi
  refine ⟨_,hr,?_⟩
  intro x hx hm
  have h₁ := h.opposite_mem hd hu hs hn hsp hdf hts htd ht4 hp hr hm
  have h₂ := h.opposite_mem hd hu hs hn hdf hsp htd hts ht4 hq hr' hm
  obtain ⟨k,hk,hne⟩ := separate_from_zero_near (w := u) hx t g
    (fun j hj => hg' j (hts hj) (ne_of_mem_of_not_mem hj hi'))
  have both (y : W) (hy : y ∈ wrenchFlat u s) (hz : y ∈ wrenchFlat u d) (hk' : 0 < k y) :
      contactGerm S y ≤ wrenchFlat u s ⊓ wrenchFlat u d :=
    le_inf (h.positive_germ hd hu hs hn hc hsp hdf hts htd ht4 hp hr k hk hy hk')
      (h.positive_germ hd hu hs hn hc hdf hsp htd hts ht4 hq hr' k hk hz hk')
  rcases lt_or_gt_of_ne hne with hneg|hpos
  · exact Or.inr (both _ (neg_mem h₁) (neg_mem h₂) (by rw [map_neg]; exact neg_pos.mpr hneg))
  exact Or.inl (both _ h₁ h₂ hpos)

end LeanSolid.RigidBody.Grasping
