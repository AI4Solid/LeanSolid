module

public import LeanSolid.RigidBody.GraspingFacePencil
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Tactic.Linarith

/-! Polyhedra need not be convex. Off finitely many edge lines the
boundary has planar patches with finitely many unit normals. -/
@[expose] public section
noncomputable section
namespace LeanSolid.RigidBody.Grasping

open LeanSolid.Math Filter Set Metric Module Submodule
open scoped Topology NNReal RealInnerProductSpace

local notation "V" => EuclideanSpace ℝ (Fin 3)
variable {K : Set V} {p n v : V}

/-- Interior of a flat face, with its physical inward unit normal. -/
def FlatAt (K : Set V) (p n : V) : Prop :=
  ‖n‖ = 1 ∧ ∀ᶠ x in 𝓝 p, x ∈ K ↔ ⟪n,p⟫ ≤ ⟪n,x⟫

structure PolySurface (K : Set V) where
  solid : closure (interior K) = K
  normals : Finset V
  edges : Finset (V × V)
  cover : ∀ p ∈ frontier K, (∃ n ∈ normals, FlatAt K p n) ∨
    ∃ l ∈ edges, ∃ t : ℝ, p = l.1 + t • l.2

theorem avoid_edges (E : Finset (V × V)) (v : V) :
    Dense {x : V | ∀ l ∈ E, ∀ s t : ℝ, x + t • v ≠ l.1 + s • l.2} := by
  let P := fun l : ↥E => span ℝ ({l.val.2,v} : Set V)
  let U := fun l : ↥E => {x : V | x - l.val.1 ∈ P l}ᶜ
  have ho (l) : IsOpen (U l) := ((P l).isClosed_of_finiteDimensional.preimage
    (continuous_id.sub continuous_const)).isOpen_compl
  have hd (l) : Dense (U l) := by
    have hlt : finrank ℝ (P l) < finrank ℝ V := by
      have hh := finrank_span_le_ncard (R := ℝ) _ ((finite_singleton v).insert l.val.2)
      have hle := ncard_insert_le l.val.2 ({v} : Set V)
      rw [ncard_singleton] at hle
      exact lt_of_le_of_lt (hh.trans hle) (by simp)
    obtain ⟨y,hy⟩ : ∃ y, y ∉ P l := by
      by_contra! h
      have he : P l = ⊤ := top_unique fun x _ => h x
      rw [he,finrank_top] at hlt
      exact lt_irrefl _ hlt
    intro x
    by_cases hx : x ∈ U l
    · exact subset_closure hx
    have hh : x - l.val.1 ∈ P l := not_not.mp hx
    apply mem_closure_of_tendsto (f := fun t : ℝ => x + t • y) (b := 𝓝[≠] 0)
    · exact ((show Continuous (fun t : ℝ => x + t • y) by fun_prop).tendsto' 0 x
        (by simp)).mono_left nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin] with t ht
    intro h
    apply hy
    apply (Submodule.smul_mem_iff (P l) (show t ≠ 0 from ht)).mp
    have he : x + t • y - l.val.1 ∈ P l := h
    simpa using (P l).sub_mem he hh
  apply (dense_iInter_of_isOpen ho hd).mono
  intro x hx l hl s t he
  apply mem_iInter.mp hx ⟨l,hl⟩
  change x - l.1 ∈ span ℝ ({l.2,v} : Set V)
  rw [show x - l.1 = s • l.2 - t • v by rw [eq_sub_of_add_eq he]; abel]
  exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (subset_span (by simp)))
    (Submodule.smul_mem _ _ (subset_span (by simp)))

theorem PolySurface.travel (D : PolySurface K) (hc : IsClosed K)
    (x : V) (hx : x ∈ K)
    (he : ∀ l ∈ D.edges, ∀ s t : ℝ, x + t • v ≠ l.1 + s • l.2)
    (T : ℝ) (hT : 0 ≤ T)
    (hs : ∀ t ∈ Icc 0 T, ∀ n ∈ D.normals, FlatAt K (x + t • v) n → 0 ≤ ⟪n,v⟫) :
    x + T • v ∈ K := by
  let f := fun t : ℝ => x + t • v
  have hf : Continuous f := by unfold f; fun_prop
  let S := Icc 0 T ∩ f ⁻¹' K
  have hk : IsCompact S := isCompact_Icc.inter_right (hc.preimage hf)
  have hz : 0 ∈ S := ⟨⟨le_rfl,hT⟩,by simpa [f] using hx⟩
  obtain ⟨t,ht,hmax⟩ := hk.exists_isMaxOn ⟨0,hz⟩ continuous_id.continuousOn
  by_contra hn
  have hlt : t < T := lt_of_le_of_ne ht.1.2 (fun h => hn (h ▸ (show f t ∈ K from ht.2)))
  have he' : ∀ᶠ u in 𝓝[>] t, f u ∉ K := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hlt)] with u hu hu'
    exact fun hk' => (show t < u from hu).not_ge (hmax ⟨⟨ht.1.1.trans (le_of_lt hu),
      le_of_lt hu'⟩,hk'⟩)
  have hfr : f t ∈ frontier K := by
    refine ⟨subset_closure ht.2,fun h => ?_⟩
    obtain ⟨_,hn',hm⟩ := (he'.and ((hf.tendsto t).mono_left nhdsWithin_le_nhds
      (mem_interior_iff_mem_nhds.mp h) : ∀ᶠ u in 𝓝[>] t, f u ∈ K)).exists
    exact hn' hm
  rcases D.cover _ hfr with ⟨n,hn',ha⟩|⟨l,hl,s,hl'⟩
  · obtain ⟨u,hu,hu',hu''⟩ := (he'.and ((show ∀ᶠ u in 𝓝[>] t, t < u from self_mem_nhdsWithin).and
      (((hf.tendsto t).mono_left nhdsWithin_le_nhds).eventually ha.2))).exists
    apply hu
    apply hu''.mpr
    simp only [f,inner_add_right,real_inner_smul_right]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (le_of_lt hu') (hs t ht.1 n hn' ha)) _
  · exact he l hl s t hl'

theorem PolySurface.tangent (D : PolySurface K) (hc : IsClosed K) (hp : p ∈ frontier K)
    (F : V → V) (hf : Continuous F)
    (hs : ∀ x n, FlatAt K x n → 0 ≤ ⟪n,F x⟫) :
    F p ∈ tangentConeAt ℝ≥0 K p := by
  have hsign : ∀ᶠ x in 𝓝 p, ∀ n ∈ D.normals, FlatAt K x n → 0 ≤ ⟪n,F p⟫ := by
    apply (eventually_all_finset D.normals).mpr
    intro n _
    by_cases he : 0 ≤ ⟪n,F p⟫
    · exact Eventually.of_forall fun _ _ => he
    filter_upwards [(continuous_const.inner hf).continuousAt.eventually
      (gt_mem_nhds (lt_of_not_ge he))] with x hx
    exact fun h => False.elim ((hs x n h).not_gt hx)
  obtain ⟨d,hd,hds⟩ := Metric.eventually_nhds_iff.mp hsign
  let G := {x : V | ∀ l ∈ D.edges, ∀ s t : ℝ, x + t • F p ≠ l.1 + s • l.2}
  have hg : Dense G := avoid_edges _ _
  have hh : p ∈ closure (interior K ∩ G) := by
    apply closure_minimal (hg.open_subset_closure_inter isOpen_interior) isClosed_closure
    rw [D.solid]
    exact hc.frontier_subset hp
  have ht : Tendsto (fun t : ℝ≥0 => (t : ℝ) • F p) (𝓝 0) (𝓝 0) := by
    simpa using (show Continuous (fun t : ℝ≥0 => (t : ℝ) • F p) by fun_prop).tendsto 0
  apply mem_tangentConeAt_of_add_smul_mem (c := fun t : ℝ≥0 => t)
    (tendsto_id'.mpr (nhdsGT_le_nhdsNE (0 : ℝ≥0)))
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ht (ball_mem_nhds _ (half_pos hd)))] with T hT
  change p + (T : ℝ) • F p ∈ K
  have hb : ‖(T : ℝ) • F p‖ < d/2 := by simpa [mem_ball] using hT
  by_contra hn
  have ho : ∀ᶠ x in 𝓝 p, x + (T : ℝ) • F p ∉ K :=
    (continuous_id.add continuous_const).continuousAt.eventually (hc.isOpen_compl.mem_nhds hn)
  obtain ⟨x,⟨hx,hout⟩,hi,hx'⟩ := (mem_closure_iff_frequently.mp hh).and_eventually
    ((show ∀ᶠ x in 𝓝 p, x ∈ ball p (d/2) from ball_mem_nhds p (half_pos hd)).and ho) |>.exists
  apply hx'
  apply D.travel hc x (interior_subset hx) hout _ T.coe_nonneg
  intro t ht' n hn' ha
  apply hds _ n hn' ha
  rw [dist_eq_norm,add_sub_right_comm]
  have hle : ‖t • F p‖ ≤ ‖(T : ℝ) • F p‖ := by
    rw [norm_smul,norm_smul,Real.norm_of_nonneg ht'.1,Real.norm_of_nonneg T.coe_nonneg]
    exact mul_le_mul_of_nonneg_right ht'.2 (norm_nonneg _)
  have hix : ‖x-p‖ < d/2 := by simpa [mem_ball,dist_eq_norm] using hi
  exact (norm_add_le _ _).trans_lt (by linarith)

theorem FlatAt.front (h : FlatAt K p n) : p ∈ frontier K := by
  refine ⟨subset_closure (h.2.self_of_nhds.mpr le_rfl),fun hp => ?_⟩
  have hm : IsLocalMin (innerSL ℝ n) p := by
    filter_upwards [h.2,mem_interior_iff_mem_nhds.mp hp] with x hx hx'
    exact hx.mp hx'
  have hz := hm.hasFDerivAt_eq_zero (innerSL ℝ n).hasFDerivAt
  have hn : ⟪n,n⟫ = 0 := DFunLike.congr_fun hz n
  simp [h.1] at hn

theorem FlatAt.slide (h : FlatAt K p n) (hv : ⟪n,v⟫ = 0) :
    ∀ᶠ t : ℝ in 𝓝 0, FlatAt K (p + t • v) n := by
  have ht : Tendsto (fun t : ℝ => p + t • v) (𝓝 0) (𝓝 p) :=
    (show Continuous (fun t : ℝ => p + t • v) by fun_prop).tendsto' _ _ (by simp)
  filter_upwards [ht.eventually h.2.eventually_nhds] with t hh
  exact ⟨h.1,by simpa only [inner_add_right,real_inner_smul_right,hv,mul_zero,add_zero] using hh⟩

end LeanSolid.RigidBody.Grasping
