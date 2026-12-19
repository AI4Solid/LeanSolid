module

public import LeanSolid.RigidBody.GraspingSpin

/-! Passing local dimensions and rotation constraints from a dense family. -/
@[expose] public section
noncomputable section
namespace LeanSolid.RigidBody.Grasping

open LeanSolid.Math Filter Set Module Submodule
open scoped Topology RealInnerProductSpace
local notation "V" => Vector 3
local notation "W" => SpatialWrench
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "e" => EuclideanSpace.equiv (Fin 3) ℝ



variable {S R : Set W}

theorem germ_dense (sub : R ⊆ S) (dense : S ⊆ closure R) (x : W) :
    contactGerm R x = contactGerm S x := by
  apply le_antisymm
  · apply contactGerm_le
    filter_upwards [eventually_contactGerm S x] with y hy h
    exact hy (sub h)
  apply contactGerm_le
  filter_upwards [eventually_eventually_nhds.mpr (eventually_contactGerm R x)] with y hy sy
  apply closure_minimal (Subset.refl (contactGerm R x : Set W))
    (contactGerm R x).isClosed_of_finiteDimensional
  apply _root_.mem_closure_iff.mpr
  intro U hu yu
  obtain ⟨O,ho,op,yo⟩ := mem_nhds_iff.mp hy
  obtain ⟨z,⟨zu,zo⟩,zr⟩ := _root_.mem_closure_iff.mp (dense sy) (U ∩ O) (hu.inter op) ⟨yu,yo⟩
  exact ⟨z,zu,ho zo zr⟩

theorem RegularContacts.dense_spans (h : RegularContacts R) (sub : R ⊆ S)
    (dense : S ⊆ closure R) : LocalSpans S (contactGerm S) := by
  have below (x) (sx : x ∈ S) : ∃ y ∈ R, contactGerm R y ≤ contactGerm S x := by
    rw [← germ_dense sub dense x]
    obtain ⟨U,hu,op,xu⟩ := mem_nhds_iff.mp (eventually_contactGerm_le R x)
    obtain ⟨y,yu,yr⟩ := _root_.mem_closure_iff.mp (dense sx) U op xu
    exact ⟨y,yr,hu yu⟩
  have same (x) (sx : x ∈ S) (rank : finrank ℝ (contactGerm S x) = 3) :
      ∃ y ∈ R, contactGerm S x = contactGerm R y := by
    obtain ⟨y,yr,le⟩ := below _ sx
    exact ⟨y,yr,(Submodule.eq_of_le_of_finrank_le le (rank.le.trans (h.rank y yr))).symm⟩
  apply localSpans_of_null S linePair linePair_symm
  · intro x sx
    have closed : IsClosed {z : W | linePair z z = 0} := by
      have ct : Continuous (fun z : W => z.1 ⬝ᵥ z.2 + z.2 ⬝ᵥ z.1) := by
        simp only [dotProduct]
        fun_prop
      exact isClosed_eq ct continuous_const
    apply closure_minimal _ closed (dense sx)
    intro z zr
    obtain ⟨p,n,rfl,_⟩ := h z zr
    change linePair _ _ = 0
    rw [linePair_center,aboutPoint_apply,sub_self,dotProduct_zero]
  · intro x sx
    obtain ⟨y,yr,le⟩ := below _ sx
    exact (h.rank _ yr).trans (Submodule.finrank_mono le)
  · intro x sx rank
    obtain ⟨y,yr,eq⟩ := same _ sx rank
    rw [eq] at rank ⊢
    exact fun v hv => h.orthogonal _ yr rank v v hv hv
  · intro x sx rank
    obtain ⟨y,yr,eq⟩ := same _ sx rank
    rw [eq] at rank ⊢
    exact h.maximal _ yr rank
  intro x sx z sz rx rz ne
  obtain ⟨u,ur,eu⟩ := same _ sx rx
  obtain ⟨v,vr,ev⟩ := same _ sz rz
  rw [eu] at rx ne ⊢
  rw [ev] at rz ne ⊢
  exact le_antisymm (h.spans.meet _ ur _ vr rx rz) (h.spans.join _ ur _ vr ne)

/-- Only the dense subfamily needs symmetric motion at every ray. -/
structure DenseRates (S : Set W) : Prop where
  witness : ∃ R : Set W, R ⊆ S ∧ S ⊆ closure R ∧ ∀ x ∈ R, SymmetricRay R x

theorem denseRates_of_all (h : ∀ x ∈ S, SymmetricRay S x) : DenseRates S :=
  ⟨S,Subset.rfl,subset_closure,h⟩

theorem DenseRates.spans (h : DenseRates S) : LocalSpans S (contactGerm S) := by
  obtain ⟨R,sub,dense,hs⟩ := h.witness
  have hr : RegularContacts R := by
    intro x hx
    obtain ⟨q,n,hn,heq,D,_,move⟩ := hs x hx
    refine ⟨q,n,heq,hn,?_⟩
    intro v hv
    obtain ⟨a,d,ha,hd,da,dd,hm⟩ := move v hv
    exact ⟨a,d,ha,da,hd ▸ dd.continuousAt.tendsto,hm⟩
  exact hr.dense_spans sub dense

theorem DenseRates.radial_unique (h : DenseRates S) {x : W}
    {c a b : V} (ha : a ≠ 0) (hr : finrank ℝ (contactGerm S x) ≤ 4)
    (hp : facePencil a ≤ radialSplit (contactGerm S x) c)
    (hb : (b,crossProduct c b) ∈ contactGerm S x) : b ∈ ℝ ∙ a := by
  obtain ⟨R,sub,dense,hs⟩ := h.witness
  rw [← germ_dense sub dense x] at hr hp hb
  exact spin_radial_unique hs ha hr hp hb

end LeanSolid.RigidBody.Grasping
