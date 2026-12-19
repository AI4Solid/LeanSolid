module

public import LeanSolid.RigidBody.GraspingCore
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Topology.Baire.Lemmas

/-! A restriction on possible exceptions to seven-finger closure.
A fixed closing family gives a finite collection of forbidden flats. -/
@[expose] public section
noncomputable section
namespace LeanSolid.RigidBody.Grasping

open LeanSolid.Math Filter Set Metric Module Submodule
open scoped Topology

variable {ι : Type*} {w : ι → SpatialWrench}

/-- A finger outside all proper spans of the reference family can be
completed using only six members of that family. -/
theorem seven_off_flats (s : Finset ι) (hc : IsFormClosure (fun i : s => w i))
    (j : ι) (hj : ∀ t : Finset s, w j ∈ wrenchFlat (fun i : s => w i) t →
      wrenchFlat (fun i : s => w i) t = ⊤) :
    ∃ f : Fin 7 → ι, IsFormClosure (fun k => w (f k)) := by
  classical
  let u := fun i : s => w i
  obtain ⟨a,ha,he⟩ := hc (w j)
  rw [Fintype.linearCombination_apply] at he
  obtain ⟨t,_,hl,b,hb,he'⟩ := exists_independent_positive_combination u Finset.univ _
    a (fun i _ => (ha i).le) he
  have hm : -w j ∈ wrenchFlat u t := by
    rw [← he']
    exact Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (in_wrenchFlat u hi)
  have ht : wrenchFlat u t = ⊤ := hj t (neg_mem_iff.mp hm)
  have hd := wrenchFlat_rank hl
  rw [ht,finrank_top,show finrank ℝ SpatialWrench = 6 by
    simp [SpatialWrench,Module.finrank_prod,LeanSolid.Math.Vector]] at hd
  let f : Option t → ι := fun k => k.elim j (fun i => i.val.val)
  let W := fun k => w (f k)
  have hh : IsFormClosure W := by
    apply (isFormClosure_iff _).mpr
    constructor
    · rw [← LinearMap.range_eq_top,Fintype.range_linearCombination]
      apply top_unique
      rw [wrenchFlat_range] at ht
      rw [← ht]
      apply span_mono
      rintro _ ⟨i,rfl⟩
      exact ⟨some i,rfl⟩
    · refine ⟨fun k => k.elim 1 (fun i => b i.val),?_,?_⟩
      · rintro (_|i)
        · exact one_pos
        · exact hb _ i.property
      rw [Fintype.linearCombination_apply,Fintype.sum_option]
      change (1 : ℝ) • w j + ∑ i : t, b i.val • u i.val = 0
      rw [← Finset.sum_coe_sort t (fun i => b i • u i)] at he'
      rw [one_smul,he',add_neg_cancel]
  have hn : Fintype.card (Option t) = 7 := by simp [← hd]
  let e := (Fintype.equivFinOfCardEq hn).symm
  refine ⟨f ∘ e,?_⟩
  intro x
  obtain ⟨g,hg,hz⟩ := hh x
  refine ⟨fun k => g (e k),fun k => hg _,?_⟩
  rw [Fintype.linearCombination_apply] at hz ⊢
  exact (e.sum_comp (fun k => g k • W k)).trans hz

theorem seven_or_finite_cover (hw : IsPositiveSpanning w) :
    (∃ f : Fin 7 → ι, IsFormClosure (fun k => w (f k))) ∨
      ∃ P : Finset (Submodule ℝ SpatialWrench), P.card ≤ 4096 ∧
        (∀ U ∈ P, U ≠ ⊤) ∧ ∀ i, ∃ U ∈ P, w i ∈ U := by
  classical
  obtain ⟨s,hs,hc⟩ := exists_spatial_formClosure_card_le_twelve w hw
  let F := wrenchFlat (fun i : s => w i)
  let T := Finset.univ.filter fun t : Finset s => F t ≠ ⊤
  by_cases hh : ∀ i, ∃ t ∈ T, w i ∈ F t
  · right
    refine ⟨T.image F,Finset.card_image_le.trans ?_,?_,?_⟩
    · apply (Finset.card_le_univ _).trans
      rw [Fintype.card_finset,Fintype.card_coe]
      exact (Nat.pow_le_pow_right (by decide : 0 < 2) hs).trans (by decide)
    · intro U hU
      obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hU
      exact (Finset.mem_filter.mp ht).2
    · intro i
      obtain ⟨t,ht,hi⟩ := hh i
      exact ⟨_,Finset.mem_image_of_mem F ht,hi⟩
  push Not at hh
  obtain ⟨i,hi⟩ := hh
  left
  apply seven_off_flats s hc i
  intro t ht
  by_contra hn
  exact hi t (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩) ht

/-- A chart on the contact parameters. Positions and normals may span
multiple charts. Analyticity is required only for the wrench map. -/
def AnalyticWrenches [TopologicalSpace ι] (w : ι → SpatialWrench) : Prop :=
  ∀ i : ι, ∃ (U : Set (Vector 2)) (p : Vector 2 → ι), IsOpen U ∧ IsPreconnected U ∧
    ContinuousOn p U ∧ p '' U ∈ 𝓝 i ∧ AnalyticOnNhd ℝ (w ∘ p) U

theorem analytic_seven [TopologicalSpace ι] [ConnectedSpace ι] [BaireSpace ι]
    (hw : IsPositiveSpanning w) (hc : Continuous w) (ha : AnalyticWrenches w) :
    ∃ f : Fin 7 → ι, IsFormClosure (fun k => w (f k)) := by
  classical
  rcases seven_or_finite_cover hw with hh|⟨P,_,hp,hcover⟩
  · exact hh
  let S := fun j : ↥P => w ⁻¹' (j.val : Set SpatialWrench)
  have hS : ⋃ j, S j = univ := by
    apply eq_univ_of_forall
    intro i
    obtain ⟨U,hU,hi⟩ := hcover i
    exact mem_iUnion.mpr ⟨⟨U,hU⟩,hi⟩
  obtain ⟨j,hj⟩ := nonempty_interior_of_iUnion_of_closed
    (fun j : ↥P => j.val.isClosed_of_finiteDimensional.preimage hc) hS
  obtain ⟨f,hf,hker⟩ := j.val.exists_dual_map_eq_bot_of_lt_top
    (lt_top_iff_ne_top.mpr (hp _ j.property)) inferInstance
  let T := {x | f (w x) = 0}
  have hn : (interior T).Nonempty := hj.mono (interior_mono (show S j ⊆ T from by
    intro x hx
    change f (w x) = 0
    rw [← Submodule.mem_bot ℝ,← hker]
    exact ⟨w x,hx,rfl⟩))
  have ht : IsClosed (interior T) := by
    apply isClosed_of_closure_subset
    intro i hi
    obtain ⟨U,p,ho,hu,hp',hmem,hd⟩ := ha i
    obtain ⟨_,⟨y,hy,rfl⟩,hy'⟩ := mem_closure_iff_nhds.mp hi _ hmem
    have hfg : AnalyticOnNhd ℝ (fun z => f (w (p z))) U :=
      fun x hx => (f.toContinuousLinearMap.analyticAt _).comp (hd x hx)
    have he : (fun z => f (w (p z))) =ᶠ[𝓝 y] (fun _ => 0) :=
      (hp'.continuousAt (ho.mem_nhds hy)).eventually (mem_interior_iff_mem_nhds.mp hy')
    have he' := hfg.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hu hy he
    apply mem_interior_iff_mem_nhds.mpr
    apply mem_of_superset hmem
    rintro _ ⟨x,hx,rfl⟩
    exact he' hx
  have hu := IsClopen.eq_univ (show IsClopen (interior T) from ⟨ht,isOpen_interior⟩) hn
  have hz (i) : f (w i) = 0 := interior_subset (s := T) (show i ∈ interior T by rw [hu]; trivial)
  exfalso
  apply hf
  apply LinearMap.ext
  intro x
  obtain ⟨s,a,_,he⟩ := hw x
  rw [← he,map_sum]
  simp [map_smul,hz]

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "e" => EuclideanSpace.equiv (Fin 3) ℝ

/-- An independent seven-finger theorem for analytic contact data.
It needs no sphere assumption, even in the coplanar case. -/
theorem analytic_surface_seven {K : Set V} (D : GraspAtlas K)
    (hc : IsCompact K) (hne : K.Nonempty) (hb : IsConnected (frontier K))
    (ha : ¬ HasRotationAxis K) (o : Vector 3) (n : frontier K → V)
    (hn : ∀ x : frontier K, ∀ v, atlasFinger D x.val v ↔ v = n x)
    (hw : Continuous (fun x : frontier K => spatialFinger o (e x.val) (e (n x))))
    (hd : AnalyticWrenches (fun x : frontier K => spatialFinger o (e x.val) (e (n x)))) :
    ∃ f : Fin 7 → frontier K, (∀ i, atlasFinger D (f i) (n (f i))) ∧
      IsFormClosure (fun i => spatialFinger o (e (f i).val) (e (n (f i)))) := by
  let : ConnectedSpace (frontier K) := isConnected_iff_connectedSpace.mp hb
  let : CompactSpace (frontier K) := isCompact_iff_compactSpace.mp
    (hc.of_isClosed_subset isClosed_frontier hc.isClosed.frontier_subset)
  have hs := (spatial_twelve_fingers D hc hne o).1.mpr ha
  have h : IsPositiveSpanning (fun x : frontier K => spatialFinger o (e x.val) (e (n x))) := by
    by_contra hh
    obtain ⟨g,hg,hz⟩ := (not_positiveSpanning_iff_separator _).mp hh
    apply (not_positiveSpanning_iff_separator _).mpr _ hs
    refine ⟨g,hg,?_⟩
    rintro ⟨⟨p,v⟩,hp⟩
    have hfr : p ∈ frontier K := hp.choose
    have he : v = n ⟨p,hfr⟩ := (hn _ _).mp hp
    subst v
    exact hz ⟨p,hfr⟩
  obtain ⟨f,hf⟩ := analytic_seven h hw hd
  exact ⟨f,fun i => (hn _ _).mpr rfl,hf⟩

end LeanSolid.RigidBody.Grasping
