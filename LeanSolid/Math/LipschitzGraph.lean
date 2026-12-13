module

public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Local epigraphs in the coordinate convention of PDEAtlas
(Atlas/Geometric/GraphBoundary.lean, revision 5667695). -/
@[expose] public section
open Set Filter
open scoped Topology
namespace LeanSolid.Math

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "T" => EuclideanSpace ℝ (Fin (n - 1))

/-- Local graph condition only. Openness and boundedness are separate hypotheses. -/
def HasLipschitzGraphBoundary (Ω : Set E) : Prop :=
  ∀ x ∈ frontier Ω, ∃ e : E ≃L[ℝ] (T × ℝ), ∃ g : T → ℝ,
    (∃ K, ∃ U ∈ 𝓝 (e x).1, LipschitzOnWith K g U) ∧ (e x).2 = g (e x).1 ∧
    ∀ᶠ y in 𝓝 x, y ∈ Ω ↔ g (e y).1 < (e y).2

/-- Extending each scalar height globally leaves its patch unchanged. -/
theorem HasLipschitzGraphBoundary.global_heights {Ω : Set E} (h : HasLipschitzGraphBoundary Ω)
    {x : E} (hx : x ∈ frontier Ω) :
    ∃ e : E ≃L[ℝ] (T × ℝ), ∃ g : T → ℝ, (∃ K, LipschitzWith K g) ∧
      (e x).2 = g (e x).1 ∧ ∀ᶠ y in 𝓝 x, y ∈ Ω ↔ g (e y).1 < (e y).2 := by
  obtain ⟨e, f, ⟨K, U, hU, hf⟩, he, hp⟩ := h x hx
  obtain ⟨g, hg, eq⟩ := hf.extend_real
  refine ⟨e, g, ⟨K, hg⟩, he.trans (eq (mem_of_mem_nhds hU)), ?_⟩
  filter_upwards [hp, e.continuous.fst.continuousAt.preimage_mem_nhds hU] with y hy hyU
  rw [hy, eq (show (e y).1 ∈ U from hyU)]

/-- A chart records only its open patch and local geometric description. -/
structure LipschitzPatch (Ω : Set E) where
  region : Set E
  isOpen : IsOpen region
  coord : E ≃L[ℝ] (T × ℝ)
  height : T → ℝ
  bound : NNReal
  lip : LipschitzWith bound height
  agrees : ∀ x ∈ region, x ∈ Ω ↔ height (coord x).1 < (coord x).2

theorem HasLipschitzGraphBoundary.finite_cover {Ω : Set E}
    (h : HasLipschitzGraphBoundary Ω) (hb : Bornology.IsBounded Ω) :
    ∃ s : Finset (LipschitzPatch Ω), frontier Ω ⊆ ⋃ p ∈ s, p.region := by
  have hcompact : IsCompact (frontier Ω) :=
    hb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  apply hcompact.elim_finite_subcover LipschitzPatch.region LipschitzPatch.isOpen
  intro x hx
  obtain ⟨e, g, ⟨K, hg⟩, _, hp⟩ := h.global_heights hx
  obtain ⟨U, hU, ho, hxU⟩ := mem_nhds_iff.mp hp
  exact mem_iUnion.mpr ⟨⟨U, ho, e, g, K, hg, fun _ hy => hU hy⟩, hxU⟩

theorem LipschitzPatch.frontier_iff {Ω : Set E} (p : LipschitzPatch Ω)
    (ho : IsOpen Ω) {x : E} (hx : x ∈ p.region) :
    x ∈ frontier Ω ↔ p.height (p.coord x).1 = (p.coord x).2 := by
  rw [frontier, ho.interior_eq, Set.mem_sdiff]
  constructor
  · rintro ⟨hcl, hn⟩
    refine le_antisymm ?_ (le_of_not_gt (fun h => hn ((p.agrees x hx).mpr h)))
    by_contra! hlt
    have h := isOpen_lt p.coord.continuous.snd
      (p.lip.continuous.comp p.coord.continuous.fst)
    obtain ⟨z, ⟨hz, hz'⟩, hzΩ⟩ := mem_closure_iff.mp hcl _
      (p.isOpen.inter h) ⟨hx, hlt⟩
    exact (not_lt_of_ge (le_of_lt hz')) ((p.agrees z hz).mp hzΩ)
  · intro he
    refine ⟨?_, fun h => (ne_of_lt ((p.agrees x hx).mp h)) he⟩
    let q : ℝ → E := fun t => p.coord.symm ((p.coord x).1, t)
    have hq : Continuous q := p.coord.symm.continuous.comp (continuous_const.prodMk continuous_id)
    have hqx : q (p.coord x).2 = x := by simp [q]
    rw [mem_closure_iff]
    intro U hU hxU
    have hmem : (p.coord x).2 ∈ closure (Ioi (p.coord x).2) := by simp
    obtain ⟨t, ht, hgt⟩ := mem_closure_iff.mp hmem _
      ((hU.inter p.isOpen).preimage hq) (show q (p.coord x).2 ∈ U ∩ p.region by
        rw [hqx]; exact ⟨hxU, hx⟩)
    refine ⟨q t, ht.1, (p.agrees _ ht.2).mpr ?_⟩
    simpa only [q, ContinuousLinearEquiv.apply_symm_apply, he] using
      (show (p.coord x).2 < t from hgt)

end LeanSolid.Math
