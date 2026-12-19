module

public import LeanSolid.RigidBody.GraspingReplay
public import LeanSolid.RigidBody.GraspingMomentPath
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Projected velocities of a contact with symmetric normal rate. -/
@[expose] public section
noncomputable section
namespace LeanSolid.RigidBody.Grasping

open LeanSolid.Math Filter Set Module Submodule
open scoped Topology

local notation "V" => Vector 3
local notation "W" => SpatialWrench


variable {ι : Type*} [Fintype ι] {S : Set W} {x : W}

theorem SymmetricRay.projected_plane (h : SymmetricRay S x) (hx : x ∈ S)
    (F : W →L[ℝ] (ι → ℝ)) (hz : F x = 0)
    (hk : ∀ v ∈ contactGerm S x, F v = 0 → v ∈ ℝ ∙ x) :
    ∃ B : Submodule ℝ (ι → ℝ), finrank ℝ B = 2 ∧
      ∀ y ∈ B, ∃ q : ℝ → W, q 0 = x ∧ ContinuousAt q 0 ∧ (∀ᶠ t in 𝓝 (0 : ℝ), q t ∈ S) ∧
        HasDerivAt (F ∘ q) y 0 := by
  obtain ⟨p,n,hn,rfl,D,hs,hm⟩ := h
  let A : V →ₗ[ℝ] W := (LinearMap.id : V →ₗ[ℝ] V).prod (crossProduct p)
  let C : V →ₗ[ℝ] W := (0 : V →ₗ[ℝ] V).prod (-crossProduct n)
  have c (v : V) : C v = (0,crossProduct v n) := by
    change (0,-crossProduct n v) = _
    rw [cross_anticomm]
  have kill (u : V) (hu : ∀ v : V, n ⬝ᵥ v = 0 → u ⬝ᵥ v = 0) : F (A u) = 0 := by
    have eq : crossProduct n u = 0 := by
      apply dotProduct_self_eq_zero.mp
      rw [triple_product_permutation,triple_product_permutation]
      exact hu _ (dot_cross_self _ _)
    obtain ⟨r,hr⟩ := mem_span_singleton.mp (cross_zero_span hn eq)
    rw [← hr,map_smul,map_smul,show F (A n) = 0 from hz,smul_zero]
  let B : facePlane n →ₗ[ℝ] (ι → ℝ) :=
    { toFun := fun v => F (A (D v.val) + C v.val)
      map_add' := by
        intro v w
        have eq := kill (D (v.val + w.val) - (D v.val + D w.val)) (by
          intro u hu
          rw [sub_dotProduct,add_dotProduct,hs (v.val + w.val) u (v+w).property hu,
            hs _ u v.property hu,hs _ u w.property hu,dotProduct_add,sub_self])
        rw [map_sub,map_sub,sub_eq_zero] at eq
        simp only [Submodule.coe_add,map_add]
        rw [map_add,map_add] at eq
        rw [eq]
        abel
      map_smul' := by
        intro a v
        have eq := kill (D (a • v.val) - a • D v.val) (by
          intro u hu
          rw [sub_dotProduct,smul_dotProduct,hs (a • v.val) u (a • v).property hu,
            hs _ u v.property hu,dotProduct_smul,sub_self])
        rw [map_sub,map_sub,sub_eq_zero,map_smul,map_smul] at eq
        simp only [Submodule.coe_smul_of_tower,map_add,map_smul,RingHom.id_apply,smul_add]
        rw [eq] }
  have move (v : facePlane n) : ∃ q : ℝ → W, q 0 = (n,crossProduct p n) ∧
      (∀ᶠ t in 𝓝 (0 : ℝ), q t ∈ S) ∧ HasDerivAt q (A (D v.val) + C v.val) 0 := by
    obtain ⟨a,b,ha,hb,da,db,mem⟩ := hm _ v.property
    have dh := (continuousCrossProduct.hasFDerivAt_of_bilinear da.hasFDerivAt db.hasFDerivAt).hasDerivAt
    refine ⟨fun t => (b t,crossProduct (a t) (b t)),by simp [ha,hb],mem,?_⟩
    rw [c]
    have res : HasDerivAt (fun t => (b t,crossProduct (a t) (b t)))
        (D v.val,crossProduct (a 0) ((ContinuousLinearMap.toSpanSingleton ℝ (D v.val)) 1) +
          crossProduct ((ContinuousLinearMap.toSpanSingleton ℝ v.val) 1) (b 0)) 0 := db.prodMk dh
    simp only [ha,hb,ContinuousLinearMap.toSpanSingleton_apply,one_smul] at res
    change HasDerivAt _ (D v.val + (0 : V),crossProduct p (D v.val) + crossProduct v.val n) _
    rwa [add_zero]
  have inj : Function.Injective B := by
    apply (injective_iff_map_eq_zero B).mpr
    intro v hv
    obtain ⟨q,eq,mem,der⟩ := move v
    have rate := germ_rate der (eq.symm ▸ hx) mem
    rw [eq] at rate
    obtain ⟨r,hr⟩ := mem_span_singleton.mp (hk _ rate hv)
    rw [c] at hr
    have hh := congrArg (aboutPoint p) hr
    change r • crossProduct p n - crossProduct p (r • n) =
      crossProduct p (D v.val) + crossProduct v.val n - crossProduct p (D v.val + 0) at hh
    rw [map_smul,sub_self,add_zero,add_sub_cancel_left] at hh
    have he := cross_zero_span hn (show crossProduct n v.val = 0 by
      rw [← cross_anticomm,← hh,neg_zero])
    obtain ⟨s,es⟩ := mem_span_singleton.mp he
    have ort : n ⬝ᵥ v.val = 0 := v.property
    rw [← es,dotProduct_smul] at ort
    have zs := (mul_eq_zero.mp ort).resolve_right (fun e => hn (dotProduct_self_eq_zero.mp e))
    exact Subtype.ext (by rw [← es,zs,zero_smul]; rfl)
  refine ⟨LinearMap.range B, (LinearMap.finrank_range_of_inj inj).trans (facePlane_rank hn),?_⟩
  rintro _ ⟨v,rfl⟩
  obtain ⟨q,eq,mem,der⟩ := move v
  exact ⟨q,eq,der.continuousAt,mem,F.hasFDerivAt.comp_hasDerivAt 0 der⟩

/-- The two alternatives supply the same projected velocities in rank four. -/
def RayAccess (S : Set W) (x : W) : Prop :=
  SymmetricRay S x ∨ (ChangesRay S x ∧ ∃ o, MomentPatch S x o)

theorem RayAccess.changes (h : RayAccess S x) (hx : x ≠ 0) : ChangesRay S x :=
  h.elim (fun r => r.smooth.changes hx) And.left

theorem RayAccess.no_joint_maximum (h : RayAccess S x) (rank : finrank ℝ (contactGerm S x) = 4) (hx : x ∈ S)
    (F : W →L[ℝ] (ι → ℝ)) (hz : F x = 0)
    (hk : ∀ v ∈ contactGerm S x, F v = 0 → v ∈ ℝ ∙ x)
    {a : ι → ℝ} (ha : Function.Injective a)
    (hp : ∀ᶠ y in 𝓝 x, y ∈ S → (∃ i, 0 < F y i) → JointMaximum a (F y)) : False := by
  obtain ⟨B,hr,move⟩ : ∃ B : Submodule ℝ (ι → ℝ), finrank ℝ B = 2 ∧
      ∀ y ∈ B, ∃ q : ℝ → W, q 0 = x ∧ ContinuousAt q 0 ∧
        (∀ᶠ t in 𝓝 (0 : ℝ), q t ∈ S) ∧ HasDerivAt (F ∘ q) y 0 := by
    rcases h with sym | ⟨_,o,m⟩
    · exact sym.projected_plane hx F hz hk
    exact m.projected_plane hx rank F hz hk
  have hb : finrank ℝ B ≤ 1 := by
    apply jointMaximum_rank_bound B ha
    intro v hv
    obtain ⟨q,eq,ct,mem,der⟩ := move v hv
    refine ⟨F ∘ q,der,by simp [eq,hz],?_⟩
    have ht : Tendsto q (𝓝 0) (𝓝 x) := eq ▸ ct.tendsto
    apply Eventually.filter_mono nhdsWithin_le_nhds
    filter_upwards [ht.eventually hp,mem] with t he hm
    exact he hm
  omega


end LeanSolid.RigidBody.Grasping
