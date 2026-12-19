module

public import LeanSolid.RigidBody.GraspingPencil
public import LeanSolid.RigidBody.GraspingMomentTilt
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Parallel normal lines through an open patch of a planar face. -/
@[expose] public section
noncomputable section
namespace LeanSolid.RigidBody.Grasping

open LeanSolid.Math Filter Set Metric Module Submodule
open scoped Topology

local notation "V" => Vector 3

def faceDot (n : V) : V →ₗ[ℝ] ℝ :=
    { toFun := fun x => n ⬝ᵥ x
      map_add' := fun _ _ => dotProduct_add _ _ _
      map_smul' := fun _ _ => dotProduct_smul _ _ _ }

def facePlane (n : V) := LinearMap.ker (faceDot n)

def facePencil (n : V) := (ℝ ∙ n).prod (facePlane n)

theorem facePlane_rank {n : V} (hn : n ≠ 0) : finrank ℝ (facePlane n) = 2 := by
  unfold facePlane
  generalize hf : faceDot n = f
  have hne : f ≠ 0 := by
    intro he
    rw [he] at hf
    exact hn (dotProduct_self_eq_zero.mp (DFunLike.congr_fun hf n))
  have hh := Module.Dual.finrank_ker_add_one_of_ne_zero hne
  have hd : finrank ℝ V = 3 := by simp [LeanSolid.Math.Vector]
  omega

theorem product_rank (P Q : Submodule ℝ V) :
    finrank ℝ (P.prod Q) = finrank ℝ P + finrank ℝ Q := by
  rw [(P.prodEquiv Q).finrank_eq,Module.finrank_prod]

theorem facePencil_rank {n : V} (hn : n ≠ 0) : finrank ℝ (facePencil n) = 3 := by
  rw [facePencil,product_rank,finrank_span_singleton hn,facePlane_rank hn]

theorem pencil_same {n m : V} (hn : n ≠ 0) (hm : m ≠ 0) (h : m ∈ ℝ ∙ n) :
    facePencil n = facePencil m := by
  have hl := Submodule.eq_of_le_of_finrank_le ((span_singleton_le_iff_mem m (ℝ ∙ n)).mpr h)
    (by rw [finrank_span_singleton hm,finrank_span_singleton hn])
  obtain ⟨a,ha⟩ := mem_span_singleton.mp h
  have hp : facePlane n ≤ facePlane m := by
    intro x hx
    change m ⬝ᵥ x = 0
    rw [← ha,smul_dotProduct,show n ⬝ᵥ x = 0 from hx,smul_zero]
  rw [facePencil,facePencil,hl,Submodule.eq_of_le_of_finrank_le hp
    (by rw [facePlane_rank hn,facePlane_rank hm])]

theorem facePencil_join {n m : V} (hn : n ≠ 0) (hm : m ≠ 0)
    (hne : facePencil n ≠ facePencil m) :
    finrank ℝ (facePencil n ⊔ facePencil m : Submodule ℝ SpatialWrench) = 5 := by
  have hnm : m ∉ ℝ ∙ n := fun h => hne (pencil_same hn hm h)
  have h₁ : (ℝ ∙ n) < (ℝ ∙ n) ⊔ (ℝ ∙ m) := lt_of_le_not_ge le_sup_left
    (fun h => hnm ((span_singleton_le_iff_mem m (ℝ ∙ n)).mp (le_trans le_sup_right h)))
  have h₂ : facePlane m < facePlane n ⊔ facePlane m := by
    refine lt_of_le_not_ge le_sup_right fun h => ?_
    let u := crossProduct n m
    have hu : crossProduct u n ∈ facePlane n := dot_cross_self _ _
    have he : m ⬝ᵥ crossProduct u n = 0 := (le_trans le_sup_left h) hu
    rw [triple_product_permutation] at he
    have hz : u = 0 := dotProduct_self_eq_zero.mp he
    have hh := cross_cross_eq_smul_sub_smul n m n
    rw [show crossProduct n m = 0 from hz,map_zero,LinearMap.zero_apply] at hh
    apply hnm
    apply (Submodule.smul_mem_iff _ (show n ⬝ᵥ n ≠ 0 from
      fun h => hn (dotProduct_self_eq_zero.mp h))).mp
    rw [sub_eq_zero.mp hh.symm]
    exact Submodule.smul_mem _ _ (mem_span_singleton_self _)
  have ha := Submodule.finrank_sup_add_finrank_inf_eq (ℝ ∙ n) (ℝ ∙ m)
  have hb := Submodule.finrank_lt_finrank_of_lt h₁
  have hc := Submodule.finrank_lt_finrank_of_lt h₂
  have hd := Submodule.finrank_le (facePlane n ⊔ facePlane m : Submodule ℝ V)
  rw [finrank_span_singleton hn,finrank_span_singleton hm] at ha
  rw [finrank_span_singleton hn] at hb
  rw [facePlane_rank hm] at hc
  rw [show finrank ℝ V = 3 by simp [LeanSolid.Math.Vector]] at hd
  rw [facePencil,facePencil,prod_sup_prod,product_rank]
  omega

theorem surface_pencil {S : Set SpatialWrench}
    (hs : ∀ w ∈ S, w.1 ≠ 0 ∧ w.1 ⬝ᵥ w.2 = 0 ∧
      ∀ y : V, w.1 ⬝ᵥ y = 0 → ∀ᶠ t : ℝ in 𝓝 0, (w.1,w.2 + t • y) ∈ S) :
    PencilFamily S (fun w => facePencil w.1) where
  rank := fun _ h => facePencil_rank (hs _ h).1
  join := fun _ h _ h' => facePencil_join (hs _ h).1 (hs _ h').1
  point := fun _ h => ⟨mem_span_singleton_self _,(hs _ h).2.1⟩
  move := by
    rintro ⟨n,m⟩ hw P hP
    obtain ⟨hn,hm,ho⟩ := hs _ hw
    have hm' : (n,m) ∈ P := hP.self_of_nhds hw
    have hy (y : V) (he : n ⬝ᵥ y = 0) : ((0,y) : SpatialWrench) ∈ P := by
      have ht : Tendsto (fun t : ℝ => (n,m+t • y)) (𝓝 0) (𝓝 (n,m)) := by
        simpa using (show Continuous (fun t : ℝ => (n,m+t • y)) by fun_prop).tendsto 0
      obtain ⟨t,⟨hh,hx⟩,hne⟩ := (((ht.eventually hP).and (ho y he)).filter_mono
        (nhdsWithin_le_nhds (s := {0}ᶜ)) |>.and self_mem_nhdsWithin).exists
      apply (Submodule.smul_mem_iff P (show t ≠ 0 from hne)).mp
      simpa using P.sub_mem (hh hx) hm'
    have hn' : ((n,0) : SpatialWrench) ∈ P := by simpa using P.sub_mem hm' (hy m hm)
    rintro ⟨x,y⟩ ⟨hx,hy'⟩
    change x ∈ ℝ ∙ n at hx
    obtain ⟨a,rfl⟩ := mem_span_singleton.mp hx
    simpa using P.add_mem (P.smul_mem a hn') (hy y hy')

end LeanSolid.RigidBody.Grasping
