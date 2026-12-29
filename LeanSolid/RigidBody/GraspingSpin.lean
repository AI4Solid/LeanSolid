module

public import LeanSolid.RigidBody.GraspingTransverse
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Infinitesimal rotations preserving the local wrench space. -/
@[expose] public section
noncomputable section
namespace LeanSolid.RigidBody.Grasping

open LeanSolid.Math Filter Set Module Submodule
open scoped Topology

local notation "V" => Vector 3
local notation "W" => SpatialWrench

/-- The normal rate is symmetric on the tangent plane. No unit-length
normalization is needed. -/
def SymmetricRay (S : Set W) (x : W) : Prop :=
  ∃ p n : V, n ≠ 0 ∧ x = (n,crossProduct p n) ∧ ∃ D : V → V,
    (∀ u v, n ⬝ᵥ u = 0 → n ⬝ᵥ v = 0 → D u ⬝ᵥ v = D v ⬝ᵥ u) ∧
    ∀ v : V, n ⬝ᵥ v = 0 → ∃ a b : ℝ → V,
      a 0 = p ∧ b 0 = n ∧ HasDerivAt a v 0 ∧ HasDerivAt b (D v) 0 ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), (b t,crossProduct (a t) (b t)) ∈ S

def spinLoad (c a : V) : W →ₗ[ℝ] W :=
  let F := (crossProduct a).comp (LinearMap.fst ℝ V V)
  F.prod ((crossProduct a).comp (aboutPoint c) + (crossProduct c).comp F)

theorem spinLoad_apply (c a p n : V) :
    spinLoad c a (n,crossProduct p n) =
      (crossProduct a n,crossProduct p (crossProduct a n) +
        crossProduct (crossProduct a (p-c)) n) := by
  apply Prod.ext
  · rfl
  change crossProduct a (crossProduct p n - crossProduct c n) +
    crossProduct c (crossProduct a n) = _
  rw [cross_cross,map_sub,map_sub,LinearMap.sub_apply,LinearMap.sub_apply,map_sub]
  abel_nf

variable {S : Set W} {x : W} {P : Submodule ℝ W}

theorem germ_rate {q : ℝ → W} {v : W} (hd : HasDerivAt q v 0)
    (hx : q 0 ∈ S) (hm : ∀ᶠ t in 𝓝 (0 : ℝ), q t ∈ S) : v ∈ contactGerm S (q 0) := by
  have hh := hd.continuousAt.tendsto.eventually (eventually_contactGerm S (q 0))
  apply (contactGerm S (q 0)).isClosed_of_finiteDimensional.mem_of_tendsto hd.tendsto_slope
  filter_upwards [Eventually.filter_mono nhdsWithin_le_nhds (hh.and hm)] with t ht
  rw [slope_def_module]
  exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (ht.1 ht.2) (mem_contactGerm S _ hx))

theorem SymmetricRay.spin_mem (h : SymmetricRay S x) (hx : x ∈ S)
    (hp : contactGerm S x ≤ P) (c a : V)
    (ha : ∀ y ∈ P, a ⬝ᵥ aboutPoint c y = 0) : spinLoad c a x ∈ P := by
  obtain ⟨p,n,hn,rfl,D,hs,hm⟩ := h
  have h₀ := hp (mem_contactGerm S _ hx)
  have rate (v : V) (hv : n ⬝ᵥ v = 0) :
      (D v,crossProduct p (D v) + crossProduct v n) ∈ P := by
    obtain ⟨b,d,hb,hd,db,dd,hmem⟩ := hm v hv
    have dh := (continuousCrossProduct.hasFDerivAt_of_bilinear db.hasFDerivAt dd.hasFDerivAt).hasDerivAt
    let q := fun t => (d t,crossProduct (b t) (d t))
    have eq : q 0 = (n,crossProduct p n) := by simp [q,hb,hd]
    have hr := germ_rate (q := q) (v := (D v,crossProduct (b 0) ((ContinuousLinearMap.toSpanSingleton ℝ (D v)) 1) + crossProduct ((ContinuousLinearMap.toSpanSingleton ℝ v) 1) (d 0))) (dd.prodMk dh) (eq.symm ▸ hx) hmem
    rw [eq] at hr
    change (D v,crossProduct (b 0) ((ContinuousLinearMap.toSpanSingleton ℝ (D v)) 1) +
      crossProduct ((ContinuousLinearMap.toSpanSingleton ℝ v) 1) (d 0)) ∈ _ at hr
    simp only [hb,hd,ContinuousLinearMap.toSpanSingleton_apply,one_smul] at hr
    exact hp hr
  let u := crossProduct a (p-c)
  have hu : n ⬝ᵥ u = 0 := by
    have hh := ha _ h₀
    rw [aboutPoint_apply] at hh
    unfold u
    rw [triple_product_permutation,map_sub,LinearMap.sub_apply]
    exact hh
  let z := D u - crossProduct a n
  have hz (v : V) (hv : n ⬝ᵥ v = 0) : z ⬝ᵥ v = 0 := by
    have hh := ha _ (rate v hv)
    change a ⬝ᵥ (crossProduct p (D v) + crossProduct v n - crossProduct c (D v)) = 0 at hh
    rw [add_sub_right_comm,← LinearMap.sub_apply,← map_sub,dotProduct_add,
      triple_product_permutation a (p-c),triple_product_permutation (p-c),
      triple_product_permutation a v,← cross_anticomm a n,dotProduct_neg] at hh
    unfold z
    rw [sub_dotProduct,hs u v hu hv,dotProduct_comm (crossProduct a n),sub_eq_add_neg]
    exact hh
  have hmz : crossProduct n z = 0 := by
    apply dotProduct_self_eq_zero.mp
    rw [triple_product_permutation,triple_product_permutation]
    exact hz _ (dot_cross_self _ _)
  obtain ⟨r,hr⟩ := mem_span_singleton.mp (cross_zero_span hn hmz)
  have hd : D u = crossProduct a n + r • n := by rw [hr]; unfold z; abel
  have hh := P.sub_mem (rate u hu) (P.smul_mem r h₀)
  rw [spinLoad_apply]
  rw [hd,map_add,map_smul] at hh
  change (crossProduct a n + r • n - r • n,
    crossProduct p (crossProduct a n) + r • crossProduct p n +
      crossProduct u n - r • crossProduct p n) ∈ P at hh
  rw [add_sub_cancel_right,add_sub_right_comm,add_sub_cancel_right] at hh
  exact hh

theorem spin_invariant (h : ∀ w ∈ S, SymmetricRay S w)
    (c a : V) (ha : ∀ y ∈ contactGerm S x, a ⬝ᵥ aboutPoint c y = 0)
    {y : W} (hy : y ∈ contactGerm S x) : spinLoad c a y ∈ contactGerm S x := by
  suffices contactGerm S x ≤ (contactGerm S x).comap (spinLoad c a) from this hy
  apply contactGerm_le
  filter_upwards [eventually_contactGerm_le S x] with w hw hs
  exact (h w hs).spin_mem hs hw c a ha

theorem spin_radial_unique (h : ∀ w ∈ S, SymmetricRay S w)
    {c a b : V} (ha : a ≠ 0) (hr : finrank ℝ (contactGerm S x) ≤ 4)
    (hp : facePencil a ≤ radialSplit (contactGerm S x) c)
    (hb : (b,crossProduct c b) ∈ contactGerm S x) : b ∈ ℝ ∙ a := by
  let T := contactGerm S x
  let B := (aboutPoint c).comp T.subtype
  let F := (LinearMap.ker B).map ((LinearMap.fst ℝ V V).comp T.subtype)
  have hdim : finrank ℝ F + finrank ℝ (LinearMap.range B) ≤ 4 := by
    have hh := (radialSplit_rank T c).trans hr
    unfold radialSplit at hh
    rwa [product_rank] at hh
  have hf : ℝ ∙ a ≤ F := by
    intro v hv
    exact (hp (show (v,0) ∈ facePencil a from ⟨hv,zero_mem _⟩)).1
  have hm : facePlane a ≤ LinearMap.range B := by
    intro v hv
    exact (hp (show (0,v) ∈ facePencil a from ⟨zero_mem _,hv⟩)).2
  have fb : b ∈ F := ⟨⟨_,hb⟩,sub_self _,rfl⟩
  by_contra hne
  have lt : ℝ ∙ a < F := lt_of_le_not_ge hf (fun he => hne (he fb))
  have hh := Submodule.finrank_lt_finrank_of_lt lt
  rw [finrank_span_singleton ha] at hh
  have eq : facePlane a = LinearMap.range B := Submodule.eq_of_le_of_finrank_le hm
    (by rw [facePlane_rank ha]; omega)
  have hz (y : W) (hy : y ∈ T) : a ⬝ᵥ aboutPoint c y = 0 := by
    change aboutPoint c y ∈ facePlane a
    rw [eq]
    exact ⟨⟨y,hy⟩,rfl⟩
  have hw := spin_invariant h c a hz hb
  rw [spinLoad_apply,sub_self,map_zero,map_zero,LinearMap.zero_apply,add_zero] at hw
  have hc : crossProduct a b ∈ F := ⟨⟨_,hw⟩,sub_self _,rfl⟩
  have hm' := Submodule.finrank_mono hm
  rw [facePlane_rank ha] at hm'
  have lt' : ℝ ∙ a < ℝ ∙ a ⊔ ℝ ∙ b := lt_of_le_not_ge le_sup_left
    (fun le => hne (le (mem_sup_right (mem_span_singleton_self _))))
  have hh' := Submodule.finrank_lt_finrank_of_lt lt'
  rw [finrank_span_singleton ha] at hh'
  have he : ℝ ∙ a ⊔ ℝ ∙ b = F := Submodule.eq_of_le_of_finrank_le
    (sup_le hf ((span_singleton_le_iff_mem _ _).mpr fb)) (by omega)
  rw [← he] at hc
  obtain ⟨u,hu,v,hv,he'⟩ := Submodule.mem_sup.mp hc
  obtain ⟨s,rfl⟩ := mem_span_singleton.mp hu
  obtain ⟨t,rfl⟩ := mem_span_singleton.mp hv
  apply hne
  apply cross_zero_span ha
  apply dotProduct_self_eq_zero.mp
  conv_lhs => lhs; rw [← he']
  simp [add_dotProduct,smul_dotProduct,dot_self_cross,dot_cross_self]

end LeanSolid.RigidBody.Grasping
