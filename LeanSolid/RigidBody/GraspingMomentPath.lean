module

public import LeanSolid.RigidBody.GraspingTriad
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Moment motion at an isolated contact without differentiating the normal field. -/
@[expose] public section
noncomputable section
namespace LeanSolid.RigidBody.Grasping

open LeanSolid.Math Filter Set Module Submodule
open scoped Topology

local notation "V" => Vector 3
local notation "W" => SpatialWrench


variable {ι : Type*} [Fintype ι] {S : Set W} {x : W}


def MomentPath (S : Set W) (x : W) (c : V) (m : V) : Prop :=
  ∃ p : ℝ → W, p 0 = x ∧ ContinuousAt p 0 ∧ (∀ᶠ t in 𝓝 (0 : ℝ), p t ∈ S) ∧
    HasDerivAt ((aboutPoint c) ∘ p) m 0

structure MomentPatch (S : Set W) (x : W) (c : V) : Prop where
  radial : aboutPoint c x = 0
  normal : x.1 ≠ 0
  reach : ∀ m ∈ facePlane x.1, MomentPath S x c m
  unique : finrank ℝ (contactGerm S x) = 4 →
    ∀ y ∈ contactGerm S x, aboutPoint c y = 0 → y ∈ ℝ ∙ x

local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "e" => EuclideanSpace.equiv (Fin 3) ℝ

variable {K : Set E} {A : E → E → Prop} {b c : E}

theorem IsolatedTouch.moment_patch (hb : IsolatedTouch K c b) (hc : IsClosed K)
    (h : ∀ x ∈ frontier K, HasLocalContactModel K A x)
    (rates : DenseRates (contactRays K A)) :
    MomentPatch (contactRays K A) (ballRay c b) (e c) := by
  have nz : e (c-b) ≠ 0 := by
    rw [map_ne_zero_iff _ (e).injective,sub_ne_zero]
    exact dist_pos.mp hb.2.1
  refine ⟨by rw [ballRay_center,aboutPoint_apply]; exact sub_self _,nz,?_,?_⟩
  · intro m hm
    change e (c-b) ⬝ᵥ m = 0 at hm
    obtain ⟨q,n,M,hq,hn,hM,eq,legal⟩ := hb.moment hc h m
      (by rw [← neg_sub c b,map_neg,neg_dotProduct,hm,neg_zero])
    let p := fun t => spatialFinger 0 (e (q t)) (e (n t))
    have ht : Tendsto p (𝓝 0) (𝓝 (ballRay c b)) := by
      have ct : Continuous (fun z : E × E => spatialFinger 0 (e z.1) (e z.2)) := by
        change Continuous (fun z : E × E => (e z.2,continuousCrossProduct (e z.1-0) (e z.2)))
        fun_prop
      exact (ct.tendsto (b,c-b)).comp (hq.prodMk_nhds hn)
    have p0 : p 0 = ballRay c b := by
      by_contra ne
      have out := ht.eventually (isOpen_ne_fun (f:=id) (g:=fun _ => p 0)
        continuous_id continuous_const |>.mem_nhds (Ne.symm ne))
      exact out.self_of_nhds rfl
    refine ⟨p,p0,by rw [ContinuousAt,p0]; exact ht,?_,?_⟩
    · filter_upwards [legal] with t lt
      exact ⟨q t,n t,lt.1,lt.2,rfl⟩
    rw [hasDerivAt_iff_tendsto_slope]
    apply (hM.mono_left (nhdsWithin_le_nhds (s:={(0 : ℝ)}ᶜ))).congr'
    filter_upwards [self_mem_nhdsWithin] with t ne
    have torqueEq (s) : aboutPoint (e c) (p s) = s • M s := by
      rw [← eq]
      simp [p,aboutPoint_apply,spatialFinger,torque,map_sub]
    rw [slope_def_module,Function.comp_apply,Function.comp_apply,torqueEq,torqueEq,
      sub_zero,zero_smul,sub_zero,inv_smul_smul₀ (show t ≠ 0 from ne)]
  intro rank y hy zero
  have conf := locallyConfined_of_germ_le (b:=b) (c:=c) (K:=K) (A:=A) le_rfl
  have ey : y = (y.1,crossProduct (e c) y.1) :=
    Prod.ext rfl (sub_eq_zero.mp zero)
  obtain ⟨a,ha⟩ := mem_span_singleton.mp (rates.radial_unique nz rank.le
    (hb.pencil_le_split hc h conf) (show (y.1,crossProduct (e c) y.1) ∈
      contactGerm (contactRays K A) (ballRay c b) by rwa [← ey]))
  apply mem_span_singleton.mpr
  refine ⟨a,?_⟩
  rw [ballRay_center]
  refine Prod.ext ha ?_
  change a • crossProduct (e c) (e (c-b)) = y.2
  rw [← map_smul (crossProduct (e c)),ha]; exact (sub_eq_zero.mp zero).symm

variable {o : V}

/-- A rank-four germ with just one radial line admits a linear section of the
moment map. Thus projections that kill the radial line factor through moments. -/
theorem MomentPatch.section_map (h : MomentPatch S x o) (hx : x ∈ S)
    (rank : finrank ℝ (contactGerm S x) = 4) :
    ∃ L : V →L[ℝ] W, (∀ m, L m ∈ contactGerm S x) ∧
      (∀ m, aboutPoint o (L m) = m) ∧
      ∀ y ∈ contactGerm S x, y - L (aboutPoint o y) ∈ ℝ ∙ x := by
  let T := contactGerm S x
  let B := (aboutPoint o).comp T.subtype
  let z : T := ⟨x,mem_contactGerm S x hx⟩
  have nz : z ≠ 0 := fun he => h.normal (congrArg (fun v : T => v.val.1) he)
  have le : LinearMap.ker B ≤ ℝ ∙ z := by
    intro v hv
    obtain ⟨a,ha⟩ := mem_span_singleton.mp (h.unique rank v.val v.property hv)
    exact mem_span_singleton.mpr ⟨a,Subtype.ext ha⟩
  have dim := Submodule.finrank_mono le
  rw [finrank_span_singleton nz] at dim
  have eq := B.finrank_range_add_finrank_ker
  change finrank ℝ T = 4 at rank
  have top : LinearMap.range B = ⊤ := Submodule.eq_of_le_of_finrank_le le_top (by
    rw [finrank_top,show finrank ℝ V = 3 by simp [LeanSolid.Math.Vector]]
    omega)
  obtain ⟨l,hl⟩ := B.exists_rightInverse_of_surjective top
  let L := (T.subtype.comp l).toContinuousLinearMap
  have mem (m) : L m ∈ T := (l m).property
  have right (m) : aboutPoint o (L m) = m := DFunLike.congr_fun hl m
  refine ⟨L,mem,right,?_⟩
  intro y hy
  exact h.unique rank _ (T.sub_mem hy (mem _)) (by rw [map_sub,right,sub_self])

theorem MomentPatch.projected_plane (h : MomentPatch S x o) (hx : x ∈ S)
    (rank : finrank ℝ (contactGerm S x) = 4)
    (F : W →L[ℝ] (ι → ℝ)) (hz : F x = 0)
    (hk : ∀ v ∈ contactGerm S x, F v = 0 → v ∈ ℝ ∙ x) :
    ∃ B : Submodule ℝ (ι → ℝ), finrank ℝ B = 2 ∧
      ∀ y ∈ B, ∃ q : ℝ → W, q 0 = x ∧ ContinuousAt q 0 ∧
        (∀ᶠ t in 𝓝 (0 : ℝ), q t ∈ S) ∧ HasDerivAt (F ∘ q) y 0 := by
  obtain ⟨L,mem,right,rem⟩ := h.section_map hx rank
  let D := F.comp L
  let B := D.toLinearMap.comp (facePlane x.1).subtype
  have inj : Function.Injective B := by
    apply (injective_iff_map_eq_zero B).mpr
    intro m hm
    obtain ⟨a,ha⟩ := mem_span_singleton.mp (hk _ (mem m.val) hm)
    apply Subtype.ext
    change m.val = 0
    rw [← right m.val,← ha,map_smul,h.radial,smul_zero]
  refine ⟨LinearMap.range B,(LinearMap.finrank_range_of_inj inj).trans (facePlane_rank h.normal),?_⟩
  rintro _ ⟨m,rfl⟩
  obtain ⟨q,eq,ct,legal,der⟩ := h.reach m.val m.property
  refine ⟨q,eq,ct,legal,?_⟩
  have ht : Tendsto q (𝓝 0) (𝓝 x) := eq ▸ ct.tendsto
  apply (D.hasFDerivAt.comp_hasDerivAt 0 der).congr_of_eventuallyEq
  filter_upwards [ht.eventually (eventually_contactGerm S x),legal] with t ht' st
  obtain ⟨a,ha⟩ := mem_span_singleton.mp (rem _ (ht' st))
  have eq' := congrArg F ha
  rw [map_smul,hz,smul_zero,map_sub] at eq'
  exact sub_eq_zero.mp eq'.symm

theorem ChangesRay.scale (h : ChangesRay (contactRays K A) x) {a : ℝ} (ha : 0 < a) :
    ChangesRay (contactRays K A) (a • x) := by
  obtain ⟨p,v,der,eq,legal,ne⟩ := h
  refine ⟨fun t => a • p t,a • v,(a • ContinuousLinearMap.id ℝ W).hasFDerivAt.comp_hasDerivAt 0 der,
    by simp [eq],legal.mono (fun _ h => contactRays_smul h ha),?_⟩
  intro mem
  obtain ⟨r,hr⟩ := mem_span_singleton.mp mem
  rw [smul_comm] at hr
  exact ne (mem_span_singleton.mpr ⟨r,smul_right_injective _ ha.ne' hr⟩)

theorem MomentPatch.scale (h : MomentPatch (contactRays K A) x o) {a : ℝ} (ha : 0 < a) :
    MomentPatch (contactRays K A) (a • x) o := by
  have eq : contactGerm (contactRays K A) (a • x) = contactGerm (contactRays K A) x := by
    apply le_antisymm _ (germ_unscale ha le_rfl)
    apply germ_unscale (inv_pos.mpr ha)
    rw [inv_smul_smul₀ ha.ne']
  refine ⟨by rw [map_smul,h.radial,smul_zero],smul_ne_zero ha.ne' h.normal,?_,?_⟩
  · intro m hm
    change (a • x.1) ⬝ᵥ m = 0 at hm
    rw [smul_dotProduct,smul_eq_mul] at hm
    have ht : a⁻¹ • m ∈ facePlane x.1 := by
      change x.1 ⬝ᵥ (a⁻¹ • m) = 0
      rw [dotProduct_smul,(mul_eq_zero.mp hm).resolve_left ha.ne',smul_zero]
    obtain ⟨p,p0,ct,mem,der⟩ := h.reach _ ht
    refine ⟨fun t => a • p t,by simp [p0],by fun_prop,
      mem.mono (fun _ hv => contactRays_smul hv ha),?_⟩
    have dd : HasDerivAt (fun t => a • aboutPoint o (p t)) (a • a⁻¹ • m) 0 :=
      (a • ContinuousLinearMap.id ℝ V).hasFDerivAt.comp_hasDerivAt 0 der
    rw [smul_inv_smul₀ ha.ne'] at dd
    simpa only [Function.comp_def,map_smul] using dd
  rw [eq]
  intro rank y hy hy0
  obtain ⟨r,hr⟩ := mem_span_singleton.mp (h.unique rank y hy hy0)
  exact mem_span_singleton.mpr ⟨r / a,by rwa [smul_smul,div_mul_cancel₀ _ ha.ne']⟩

end LeanSolid.RigidBody.Grasping
