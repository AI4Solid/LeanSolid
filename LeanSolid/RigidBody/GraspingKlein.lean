module

public import LeanSolid.RigidBody.GraspingGerm
public import LeanSolid.RigidBody.GraspingFacePencil

/-! Classification of contact spaces using moments about the contact point. -/
@[expose] public section
noncomputable section
namespace LeanSolid.RigidBody.Grasping

open LeanSolid.Math Filter Set Module Submodule
open scoped Topology

local notation "V" => Vector 3
local notation "W" => SpatialWrench

def aboutPoint (p : V) : W →ₗ[ℝ] V :=
  LinearMap.snd ℝ V V - (crossProduct p).comp (LinearMap.fst ℝ V V)

def throughPoint (p : V) := LinearMap.ker (aboutPoint p)

theorem aboutPoint_apply (p : V) (w : W) :
    aboutPoint p w = w.2 - crossProduct p w.1 := rfl

theorem throughPoint_rank (p : V) : finrank ℝ (throughPoint p) = 3 := by
  have hh := (aboutPoint p).finrank_range_add_finrank_ker
  have he : Function.Surjective (aboutPoint p) := fun m => ⟨(0,m),by simp [aboutPoint_apply]⟩
  rw [LinearMap.range_eq_top.mpr he,finrank_top] at hh
  unfold throughPoint
  rw [show finrank ℝ W = 6 by simp [SpatialWrench,LeanSolid.Math.Vector,finrank_prod],
    show finrank ℝ V = 3 by simp [LeanSolid.Math.Vector]] at hh
  omega

theorem cross_zero_span {n v : V} (hn : n ≠ 0) (hz : crossProduct n v = 0) :
    v ∈ ℝ ∙ n := by
  have hh := cross_cross_eq_smul_sub_smul n v n
  rw [hz,map_zero,LinearMap.zero_apply] at hh
  apply (Submodule.smul_mem_iff _ (show n ⬝ᵥ n ≠ 0 from
    fun h => hn (dotProduct_self_eq_zero.mp h))).mp
  rw [sub_eq_zero.mp hh.symm]
  exact Submodule.smul_mem _ _ (mem_span_singleton_self _)

theorem parallel_scalar {E : Type*} [AddCommGroup E] [Module ℝ E]
    (A D : E →ₗ[ℝ] V) (h : ∀ w, crossProduct (A w) (D w) = 0)
    (hr : 2 ≤ finrank ℝ (LinearMap.range A)) :
    ∃ c : ℝ, ∀ w, D w = c • A w := by
  classical
  have hex : ∃ u, A u ≠ 0 := by
    by_contra! he
    have ha : A = 0 := LinearMap.ext he
    rw [ha,LinearMap.range_zero,finrank_bot] at hr
    omega
  obtain ⟨u,hu⟩ := hex
  obtain ⟨c,hc⟩ := mem_span_singleton.mp (cross_zero_span hu (h u))
  let F := D - c • A
  have hf : ∀ w, crossProduct (A w) (F w) = 0 := by
    intro w
    simp [F,map_sub,map_smul,h,cross_self]
  have hu' : F u = 0 := sub_eq_zero.mpr hc.symm
  have aux : ∀ v, F v = 0 → ∀ w, crossProduct (A v) (F w) = 0 := by
    intro v hv w
    simpa [map_add,hv,hf] using hf (v+w)
  have ex : ∃ v, A v ∉ ℝ ∙ A u := by
    by_contra! he
    have hl : LinearMap.range A ≤ ℝ ∙ A u := by
      rintro _ ⟨v,rfl⟩
      exact he v
    have hh := Submodule.finrank_mono hl
    rw [finrank_span_singleton hu] at hh
    omega
  obtain ⟨v,hv⟩ := ex
  have hz : ∀ w, crossProduct (A v) (F w) = 0 → F w = 0 := by
    intro w hw
    obtain ⟨a,ha⟩ := mem_span_singleton.mp (cross_zero_span hu (aux u hu' w))
    rw [← ha,map_smul] at hw
    rcases smul_eq_zero.mp hw with he|he
    · rw [← ha,he,zero_smul]
    · exact (hv (cross_zero_span hu (by rw [← cross_anticomm,he,neg_zero]))).elim
  exact ⟨c,fun w => sub_eq_zero.mp (hz w (aux v (hz v (hf v)) w))⟩

theorem classify_contact_space (P : Submodule ℝ W) (p n : V) (hn : n ≠ 0)
    (hd : finrank ℝ P = 3)
    (hr : 2 ≤ finrank ℝ (LinearMap.range ((aboutPoint p).comp P.subtype)))
    (ht : ∀ w ∈ P, n ⬝ᵥ aboutPoint p w = 0)
    (hi : ∀ w ∈ P, w.1 ⬝ᵥ w.2 = 0) :
    P = facePencil n ∨ ∃ q, P = throughPoint q := by
  let A := (aboutPoint p).comp P.subtype
  let D := (crossProduct n).comp ((LinearMap.fst ℝ V V).comp P.subtype)
  have hz : ∀ w, crossProduct (A w) (D w) = 0 := by
    intro w
    change crossProduct (aboutPoint p w.val) (crossProduct n w.val.1) = 0
    rw [cross_cross_eq_smul_sub_smul',ht _ w.property,dotProduct_comm,aboutPoint_apply,
      dotProduct_sub,hi _ w.property,dot_cross_self]
    simp
  obtain ⟨c,hc⟩ := parallel_scalar A D hz hr
  have he : ∀ w ∈ P, crossProduct n w.1 = c • (w.2 - crossProduct p w.1) :=
    fun w hw => hc ⟨w,hw⟩
  by_cases h : c = 0
  · left
    apply Submodule.eq_of_le_of_finrank_le _ (by rw [hd,facePencil_rank hn])
    intro w hw
    have hh := he w hw
    rw [h,zero_smul] at hh
    refine ⟨cross_zero_span hn hh,?_⟩
    change n ⬝ᵥ w.2 = 0
    have ht' := ht w hw
    rw [aboutPoint_apply,dotProduct_sub,triple_product_permutation,
      ← cross_anticomm n w.1,hh,neg_zero,dotProduct_zero,sub_zero] at ht'
    exact ht'
  refine Or.inr ⟨p + c⁻¹ • n,Submodule.eq_of_le_of_finrank_le ?_ (by rw [hd,throughPoint_rank])⟩
  intro w hw
  change w.2 - crossProduct (p + c⁻¹ • n) w.1 = 0
  rw [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,he w hw,
    inv_smul_smul₀ h,add_sub_cancel,sub_self]

theorem through_join (p q : V) (he : throughPoint p ≠ throughPoint q) :
    finrank ℝ (throughPoint p ⊔ throughPoint q : Submodule ℝ W) = 5 := by
  have hn : p - q ≠ 0 := sub_ne_zero.mpr (fun h => he (by rw [h]))
  let w : W := (p-q,crossProduct p (p-q))
  have hw : w ≠ 0 := fun h => hn (congrArg Prod.fst h)
  have hi : throughPoint p ⊓ throughPoint q = ℝ ∙ w := by
    apply le_antisymm
    · intro x hx
      have ha : x.2 = crossProduct p x.1 := sub_eq_zero.mp hx.1
      have hb : x.2 = crossProduct q x.1 := sub_eq_zero.mp hx.2
      obtain ⟨a,ha'⟩ := mem_span_singleton.mp (cross_zero_span hn (v := x.1)
        (by rw [map_sub,LinearMap.sub_apply,← ha,← hb,sub_self]))
      exact mem_span_singleton.mpr ⟨a,Prod.ext ha' (by
        change a • crossProduct p (p-q) = x.2
        rw [← map_smul,ha',ha])⟩
    · apply (span_singleton_le_iff_mem _ _).mpr
      refine ⟨sub_self _,?_⟩
      change crossProduct p (p-q) - crossProduct q (p-q) = 0
      rw [← LinearMap.sub_apply,← map_sub,cross_self]
  have h := Submodule.finrank_sup_add_finrank_inf_eq (throughPoint p) (throughPoint q)
  rw [hi,finrank_span_singleton hw,throughPoint_rank,throughPoint_rank] at h
  omega

theorem face_through_join (p n : V) (hn : n ≠ 0) :
    finrank ℝ (facePencil n ⊔ throughPoint p : Submodule ℝ W) = 5 := by
  let w : W := (n,crossProduct p n)
  have hw : w ≠ 0 := fun h => hn (congrArg Prod.fst h)
  have hi : facePencil n ⊓ throughPoint p = ℝ ∙ w := by
    apply le_antisymm
    · intro x hx
      have ha : x.2 = crossProduct p x.1 := sub_eq_zero.mp hx.2
      obtain ⟨a,ha'⟩ := mem_span_singleton.mp (show x.1 ∈ ℝ ∙ n from hx.1.1)
      exact mem_span_singleton.mpr ⟨a,Prod.ext ha' (by
        change a • crossProduct p n = x.2
        rw [← map_smul,ha',ha])⟩
    · apply (span_singleton_le_iff_mem _ _).mpr
      exact ⟨⟨mem_span_singleton_self n,dot_cross_self p n⟩,sub_self _⟩
  have h := Submodule.finrank_sup_add_finrank_inf_eq (facePencil n) (throughPoint p)
  rw [hi,finrank_span_singleton hw,facePencil_rank hn,throughPoint_rank] at h
  exact Nat.add_right_cancel (show _ + 1 = 5 + 1 from h)

end LeanSolid.RigidBody.Grasping
