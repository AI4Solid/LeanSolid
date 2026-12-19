module

public import LeanSolid.RigidBody.GraspingRankGap
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-! Compact dual witnesses pass the two-hyperplane obstruction from
finite stable families to the whole set of available wrenches. -/
@[expose] public section
noncomputable section
namespace LeanSolid.RigidBody.Grasping

open LeanSolid.Math Filter Set Metric Module Submodule
open scoped Topology

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [FiniteDimensional ℝ W] {ι : Type*} {S : Set W}


def AvoidsPair (w : ι → W) : Prop :=
  ∀ p : ↥(sphere (0 : W →L[ℝ] ℝ) 1) × ↥(sphere (0 : W →L[ℝ] ℝ) 1), ∃ i, p.1.val (w i) ≠ 0 ∧ p.2.val (w i) ≠ 0

theorem avoidsPair_open : IsOpen {w : ι → W | AvoidsPair w} := by
  let : CompactSpace ↥(sphere (0 : W →L[ℝ] ℝ) 1) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let bad := {z : (ι → W) × (↥(sphere (0 : W →L[ℝ] ℝ) 1) × ↥(sphere (0 : W →L[ℝ] ℝ) 1)) | ∀ i,
    z.2.1.val (z.1 i) = 0 ∨ z.2.2.val (z.1 i) = 0}
  have hbad : IsClosed bad := by
    unfold bad
    rw [ofPred_forall]
    apply isClosed_iInter
    intro i
    rw [ofPred_or]
    apply IsClosed.union
    · exact isClosed_eq ((continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).clm_apply
        ((continuous_apply i).comp continuous_fst)) continuous_const
    · exact isClosed_eq ((continuous_subtype_val.comp (continuous_snd.comp continuous_snd)).clm_apply
        ((continuous_apply i).comp continuous_fst)) continuous_const
  have he : Prod.fst '' bad = {w : ι → W | AvoidsPair w}ᶜ := by
    ext w
    constructor
    · rintro ⟨⟨_,p⟩,hp,rfl⟩ h
      obtain ⟨i,h₁,h₂⟩ := h p
      exact (hp i).elim h₁ h₂
    · intro hn
      change ¬ AvoidsPair w at hn
      unfold AvoidsPair at hn
      push Not at hn
      obtain ⟨p,hp⟩ := hn
      exact ⟨(w,p),fun i => or_iff_not_imp_left.mpr (hp i),rfl⟩
  rw [← isClosed_compl_iff,← he]
  exact isClosedMap_fst_of_compactSpace _ hbad

theorem avoidsPair_finite (h : AvoidsPair (fun x : S => x.val)) :
    ∃ t : Finset S, AvoidsPair (fun i : t => i.val.val) := by
  let : CompactSpace ↥(sphere (0 : W →L[ℝ] ℝ) 1) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let V := fun i : S => {p : ↥(sphere (0 : W →L[ℝ] ℝ) 1) × ↥(sphere (0 : W →L[ℝ] ℝ) 1) | p.1.val i ≠ 0 ∧ p.2.val i ≠ 0}
  have ho (i) : IsOpen (V i) := by
    unfold V
    rw [ofPred_and]
    apply IsOpen.inter
    · exact isOpen_ne_fun ((continuous_subtype_val.comp continuous_fst).clm_apply
        continuous_const) continuous_const
    · exact isOpen_ne_fun ((continuous_subtype_val.comp continuous_snd).clm_apply
        continuous_const) continuous_const
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover V ho (fun p _ => mem_iUnion.mpr (h p))
  refine ⟨t,fun p => ?_⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp (ht (mem_univ p))
  obtain ⟨hi,hx⟩ := mem_iUnion.mp hi
  exact ⟨⟨i,hi⟩,hx⟩

theorem unit_orthogonal (P : Submodule ℝ W) (hp : P ≠ ⊤) :
    ∃ f : ↥(sphere (0 : W →L[ℝ] ℝ) 1), ∀ x ∈ P, f.val x = 0 := by
  obtain ⟨f,hf,hker⟩ := P.exists_dual_map_eq_bot_of_lt_top
    (lt_top_iff_ne_top.mpr hp) inferInstance
  let g := f.toContinuousLinearMap
  have hg : g ≠ 0 := fun he => hf (LinearMap.ext fun x => DFunLike.congr_fun he x)
  have hh : ‖g‖⁻¹ • g ∈ sphere (0 : W →L[ℝ] ℝ) 1 := by
    rw [mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg g)),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hg)]
  refine ⟨⟨_,hh⟩,fun x hx => ?_⟩
  have he : f x = 0 := by rw [← mem_bot ℝ,← hker]; exact ⟨x,hx,rfl⟩
  change ‖g‖⁻¹ * f x = 0
  rw [he,mul_zero]

theorem seven_off_double (hd : finrank ℝ W = 6) {L : W → Submodule ℝ W}
    (h : LocalSpans S L) (hap : AvoidsPair (fun x : S => x.val))
    (hc : IsPositiveSpanning (fun x : S => x.val)) :
    ∃ u : Fin 7 → W, (∀ i, u i ∈ S) ∧ IsFormClosure u := by
  classical
  obtain ⟨s,hs⟩ := avoidsPair_finite hap
  obtain ⟨r,hr⟩ := exists_finite_formClosure _ hc
  let t := s ∪ r
  let w := fun i : t => i.val.val
  have ha : AvoidsPair w := by
    intro p
    obtain ⟨i,hi⟩ := hs p
    exact ⟨⟨i.val,Finset.mem_union_left _ i.property⟩,hi⟩
  have hw : IsFormClosure w := by
    apply (isFormClosure_iff_nonnegative _).mpr
    intro x
    obtain ⟨a,ha',he⟩ := hr x
    let f : r → t := fun i => ⟨i.val,Finset.mem_union_right _ i.property⟩
    have hin : Function.Injective f := fun i j hij => Subtype.ext (congrArg (fun x : t => x.val) hij)
    refine ⟨Function.extend f a 0,?_,?_⟩
    · intro i
      by_cases hi : ∃ j, f j = i
      · obtain ⟨j,rfl⟩ := hi
        rw [hin.extend_apply]
        exact (ha' j).le
      · simp [Function.extend,hi]
    rw [Fintype.linearCombination_apply] at he ⊢
    rw [← he]
    symm
    apply Fintype.sum_of_injective f hin
    · intro j hj
      simp [Function.extend,show ¬ ∃ i, f i = j from hj]
    · intro i
      rw [hin.extend_apply]
  obtain ⟨u,hu,⟨hg,hap'⟩,hst⟩ := exists_stable_in_open (v := w)
    (S := S) (fun i => i.val.property) ((isOpen_setOf_formClosure (ι := t) (E := W)).inter avoidsPair_open) ⟨hw,ha⟩
  have hh : ∃ a : Finset t, a.card ≤ 7 ∧ IsFormClosure (fun i : a => u i.val) := by
    by_contra hne
    obtain ⟨P,Q,hp,hq,_,hcover,_⟩ := h.obstruction hd hu hst hg hne
    obtain ⟨f,hf⟩ := unit_orthogonal P (by intro he; rw [he,finrank_top,hd] at hp; contradiction)
    obtain ⟨g,hg'⟩ := unit_orthogonal Q (by intro he; rw [he,finrank_top,hd] at hq; contradiction)
    obtain ⟨i,hi,hj⟩ := hap' (f,g)
    exact (hcover i).elim (fun hn => hi (hf _ hn)) (fun hn => hj (hg' _ hn))
  obtain ⟨a,ha,hclose⟩ := hh
  have hl := finrank_lt_card_of_formClosure hclose (by omega)
  have eq : Fintype.card a = 7 := by rw [Fintype.card_coe] at hl ⊢; omega
  let e := (Fintype.equivFinOfCardEq eq).symm
  refine ⟨fun j => u (e j).val,fun j => hu _,?_⟩
  intro x
  obtain ⟨f,hf,hz⟩ := hclose x
  refine ⟨fun j => f (e j),fun j => hf _,?_⟩
  rw [Fintype.linearCombination_apply] at hz ⊢
  exact (e.sum_comp (fun j => f j • u j.val)).trans hz


end LeanSolid.RigidBody.Grasping
