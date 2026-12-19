module

public import LeanSolid.RigidBody.GraspingTransfer
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Choosing four contacts that remain independent after projection and exchange. -/
@[expose] public section
noncomputable section
namespace LeanSolid.RigidBody.Grasping

open LeanSolid.Math Filter Set Module Submodule
open scoped Topology

local notation "V" => Vector 3
local notation "W" => SpatialWrench



variable {ι : Type*} {S : Set W} {P : Submodule ℝ W} {t : Finset ι}
  {w : ι → W} {x q r : W}




variable [Fintype ι]

theorem LocalSpans.choose_frame (h : LocalSpans S (contactGerm S))
    (hw : ∀ i, w i ∈ S) (hs : StableSpans S w)
    {s : Finset ι} (hsp : CircuitSupport w s) (hc : t.card = 4)
    (ht : finrank ℝ (wrenchFlat w t) = 4)
    (hg : ∀ j ∈ t, contactGerm S (w j) = wrenchFlat w t)
    (A B : Submodule ℝ W) (ha : finrank ℝ A = 2) (hb : finrank ℝ B ≤ 3) :
    ∃ u : ι → W, (∀ i, u i ∈ S) ∧ StableSpans S u ∧ CircuitSupport u s ∧
      wrenchFlat u s = wrenchFlat w s ∧ wrenchFlat u t = wrenchFlat w t ∧
      (∀ j ∈ t, contactGerm S (u j) = wrenchFlat u t) ∧
      (∀ i k : t, i ≠ k → u i.val ∉ A ⊔ ℝ ∙ u k.val) ∧ ∀ i : t, u i.val ∉ B := by
  classical
  have hi : LinearIndependent ℝ (fun i : t => w i.val) := by
    rw [linearIndependent_iff_card_eq_finrank_span,Fintype.card_coe,Set.finrank,
      ← wrenchFlat_range,hc,ht]
  have ct : Continuous (fun u : ι → W => fun i : t => u i.val) :=
    continuous_pi fun _ => continuous_apply _
  have near : ∀ᶠ u in 𝓝 w, ∀ i : t, u i.val ∈ S → contactGerm S (u i.val) = wrenchFlat w t :=
    eventually_all.mpr fun i => ((continuous_apply i.val).tendsto w).eventually
      (h.near_four ht (hw _) (hg _ i.property))
  obtain ⟨O,ho,hopen,hm⟩ := mem_nhds_iff.mp
    ((hsp.persist hs).and (((ct.tendsto w).eventually hi.eventually).and near))
  let : IsClosed (B : Set W) := B.isClosed_of_finiteDimensional
  let π := B.mkQ.toContinuousLinearMap
  obtain ⟨v,hv,vo,_,proj⟩ := stable_projection (Y := W ⧸ B) π hw hopen hm
  have off (i : t) : v i.val ∉ B := by
    intro bad
    have eq : π (v i.val) = 0 := (Submodule.Quotient.mk_eq_zero B).mpr bad
    have le : contactGerm S (v i.val) ≤ B := by
      apply contactGerm_le
      filter_upwards [proj i.val ∅ (by simp) (linearIndepOn_empty _ _) (by simpa using eq)]
        with y hy sy
      apply (Submodule.Quotient.mk_eq_zero B).mp
      change π y = 0
      simpa using hy sy
    have hh := Submodule.finrank_mono le
    rw [(ho vo).2.2 i (hv _),ht] at hh
    omega
  have far : ∀ᶠ u in 𝓝 v, ∀ i : t, u i.val ∉ B :=
    eventually_all.mpr fun i => ((continuous_apply i.val).tendsto v).eventually
      (B.isClosed_of_finiteDimensional.isOpen_compl.mem_nhds (off i))
  obtain ⟨U,hU,uo,vm⟩ := mem_nhds_iff.mp ((eventually_mem_set.mpr (hopen.mem_nhds vo)).and far)
  obtain ⟨u,hu,um,hst,pair⟩ := stable_mod_plane hv uo vm A ha
  obtain ⟨ou,avoid⟩ := hU um
  obtain ⟨ps,ind,localEq⟩ := ho ou
  obtain ⟨es,cs⟩ := ps hu
  have eq (i : t) := localEq i (hu _)
  have et : wrenchFlat u t = wrenchFlat w t := by
    apply Submodule.eq_of_le_of_finrank_le
    · apply span_le.mpr
      rintro _ ⟨j,hj,rfl⟩
      rw [← localEq ⟨j,hj⟩ (hu _)]
      exact mem_contactGerm S _ (hu j)
    rw [wrenchFlat_rank ind,hc,ht]
  refine ⟨u,hu,hst,cs,es,et,fun j hj => (eq ⟨j,hj⟩).trans et.symm,?_,avoid⟩
  intro i k ne
  exact pair _ _ (fun e => ne (Subtype.ext e)) (by rw [eq i,ht]) (by rw [eq k,ht])

theorem LocalSpans.opposite_in_plane (hd : finrank ℝ W = 6) (h : LocalSpans S (contactGerm S))
    (hw : ∀ i, w i ∈ S) (hs : StableSpans S w) (hn : ¬ SevenAvailable S)
    {s : Finset ι} (hsp : CircuitSupport w s) (hts : t ⊆ s) (hc : t.card = 4)
    (hp : finrank ℝ (wrenchFlat w s) = 5)
    (ht : finrank ℝ (wrenchFlat w t) = 4)
    (hgerm : ∀ j ∈ t, contactGerm S (w j) = wrenchFlat w t)
    (ha : finrank ℝ (ℝ ∙ q ⊔ ℝ ∙ r : Submodule ℝ W) = 2)
    (hl : ℝ ∙ q ⊔ ℝ ∙ r ≤ wrenchFlat w t)
    (xs : x ∈ S) (ex : contactGerm S x = wrenchFlat w t)
    (mx : RayAccess S x) (hm : RayAccess S (-x))
    (hneg : -x ∈ S) (he : contactGerm S (-x) = wrenchFlat w t)
    (hq : q ∈ TestCone S (wrenchFlat w s)) (hr : r ∈ TestCone S (wrenchFlat w s)) :
    x ∈ ℝ ∙ q ⊔ ℝ ∙ r := by
  classical
  by_contra bad
  let A := (ℝ ∙ q ⊔ ℝ ∙ r : Submodule ℝ W)
  have nz : x ≠ 0 := by rintro rfl; exact bad (zero_mem _)
  have hb : finrank ℝ (A ⊔ ℝ ∙ x : Submodule ℝ W) ≤ 3 := by
    have e := finrank_sup_add_finrank_inf_eq A (ℝ ∙ x)
    rw [finrank_span_singleton nz,show finrank ℝ A = 2 from ha] at e
    omega
  obtain ⟨u,hu,st,cs,es,et,eg,pair,off⟩ := h.choose_frame hw hs hsp hc ht hgerm A _ ha hb
  have pu : finrank ℝ (wrenchFlat u s) = 5 := by rwa [es]
  have tu : finrank ℝ (wrenchFlat u t) = 4 := by rwa [et]
  obtain ⟨i,hi,hi'⟩ : ∃ i ∈ s, i ∉ t := by
    by_contra! hh
    have eq := Finset.Subset.antisymm (show s ⊆ t from fun _ hj => hh _ hj) hts
    rw [eq,tu] at pu
    contradiction
  obtain ⟨l,lp⟩ := cs.positive_except hi
  obtain ⟨g,hg,ne⟩ := separate_from_zero_near (w:=u) nz t l
    (fun j hj => lp j (hts hj) (ne_of_mem_of_not_mem hj hi'))
  have rule (y : W) (sy : y ∈ S) (ey : contactGerm S y = wrenchFlat w t)
      (my : RayAccess S (-y)) (sn : -y ∈ S) (en : contactGerm S (-y) = wrenchFlat w t)
      (eq : ℝ ∙ y = ℝ ∙ x) (ny : y ∉ A) (gy : 0 < g y) : False :=
    h.no_oblique_frame hd hu st hn cs hts hc pu tu eg ha (by rwa [et]) pair ny
      (by rw [eq]; exact off) sy (by rwa [et]) my sn (by rwa [et])
      (by rwa [es]) (by rwa [es]) g hg gy
  rcases ne.lt_or_gt with neg|pos
  · exact rule _ hneg he (by simpa) (by simpa) (by simpa) (by
      apply le_antisymm
      · exact (span_singleton_le_iff_mem _ _).mpr (neg_mem (mem_span_singleton_self _))
      exact (span_singleton_le_iff_mem _ _).mpr (neg_mem_iff.mp (mem_span_singleton_self _)))
      (fun hy => bad (neg_mem_iff.mp hy)) (by rwa [map_neg,neg_pos])
  exact rule _ xs ex hm hneg he rfl bad pos

end LeanSolid.RigidBody.Grasping
