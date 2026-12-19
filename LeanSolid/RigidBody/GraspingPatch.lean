module

public import LeanSolid.RigidBody.GraspingKlein
public import LeanSolid.RigidBody.GraspingContactCharts

import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Local moment spaces of regular surface contacts with continuous normals. -/
@[expose] public section
noncomputable section
namespace LeanSolid.RigidBody.Grasping

open LeanSolid.Math Filter Set Module Submodule
open scoped Topology

local notation "V" => Vector 3
local notation "W" => SpatialWrench

structure ContactPatch (S : Set W) (p n : V) : Prop where
  normal : n ≠ 0
  move : ∀ v : V, n ⬝ᵥ v = 0 → ∃ a b : ℝ → V,
    a 0 = p ∧ HasDerivAt a v 0 ∧ Tendsto b (𝓝 0) (𝓝 n) ∧
    ∀ᶠ t in 𝓝 0, (b t,crossProduct (a t) (b t)) ∈ S

variable {S : Set W} {p n : V} {P : Submodule ℝ W}

theorem ContactPatch.reach (h : ContactPatch S p n)
    (hl : contactGerm S (n,crossProduct p n) ≤ P) :
    facePlane n ≤ LinearMap.range ((aboutPoint p).comp P.subtype) := by
  intro m hm
  have hz : n ⬝ᵥ m = 0 := hm
  have hn : n ⬝ᵥ n ≠ 0 := fun e => h.normal (dotProduct_self_eq_zero.mp e)
  let v := (n ⬝ᵥ n)⁻¹ • crossProduct n m
  have hv : n ⬝ᵥ v = 0 := by simp [v,dotProduct_smul,dot_self_cross]
  have he : crossProduct v n = m := by
    simp [v,map_smul,cross_cross_eq_smul_sub_smul,dotProduct_comm m n,hz,inv_smul_smul₀ hn]
  obtain ⟨a,b,ha,da,hb,hs⟩ := h.move v hv
  let F := fun z : V × V => continuousCrossProduct z.1 z.2
  have cf : Continuous F := by unfold F; fun_prop
  have ta : Tendsto a (𝓝 0) (𝓝 p) := ha ▸ da.continuousAt.tendsto
  have tw := hb.prodMk_nhds ((cf.tendsto (p,n)).comp (ta.prodMk_nhds hb))
  have tg := tw.eventually (eventually_contactGerm S (n,crossProduct p n))
  have td := hasDerivAt_iff_tendsto_slope.mp da
  have tm := (cf.tendsto (v,n)).comp (td.prodMk_nhds (hb.mono_left nhdsWithin_le_nhds))
  rw [← he]
  apply (LinearMap.range ((aboutPoint p).comp P.subtype)).isClosed_of_finiteDimensional.mem_of_tendsto tm
  filter_upwards [Eventually.filter_mono nhdsWithin_le_nhds (tg.and hs)] with t ht
  refine ⟨⟨t⁻¹ • (b t,crossProduct (a t) (b t)),P.smul_mem _ (hl (ht.1 ht.2))⟩,?_⟩
  change aboutPoint p (t⁻¹ • (b t,crossProduct (a t) (b t))) =
    crossProduct (slope a 0 t) (b t)
  simp [slope_def_module,ha,map_smul,aboutPoint_apply,map_sub,smul_sub]

theorem ContactPatch.rank (h : ContactPatch S p n)
    (hx : (n,crossProduct p n) ∈ S)
    (hl : contactGerm S (n,crossProduct p n) ≤ P) :
    3 ≤ finrank ℝ P ∧ (finrank ℝ P = 3 →
      LinearMap.range ((aboutPoint p).comp P.subtype) = facePlane n) := by
  let A := (aboutPoint p).comp P.subtype
  let u : P := ⟨(n,crossProduct p n),hl (mem_contactGerm S _ hx)⟩
  have hu : u ≠ 0 := fun he => h.normal (congrArg (fun z : P => z.val.1) he)
  have hk : ℝ ∙ u ≤ LinearMap.ker A := (span_singleton_le_iff_mem _ _).mpr (sub_self _)
  have ha := Submodule.finrank_mono hk
  rw [finrank_span_singleton hu] at ha
  have hb : facePlane n ≤ LinearMap.range A := h.reach hl
  have hc := Submodule.finrank_mono hb
  rw [facePlane_rank h.normal] at hc
  have hd := A.finrank_range_add_finrank_ker
  refine ⟨by omega,fun he => (Submodule.eq_of_le_of_finrank_le hb ?_).symm⟩
  rw [facePlane_rank h.normal]
  omega

def RegularContacts (S : Set W) : Prop :=
  ∀ x ∈ S, ∃ p n, x = (n,crossProduct p n) ∧ ContactPatch S p n

theorem RegularContacts.rank (h : RegularContacts S) (x : W) (hx : x ∈ S) :
    3 ≤ finrank ℝ (contactGerm S x) := by
  obtain ⟨p,n,rfl,hp⟩ := h x hx
  exact (hp.rank hx le_rfl).1

def linePair : W →ₗ[ℝ] W →ₗ[ℝ] ℝ where
  toFun x := (faceDot x.1).comp (LinearMap.snd ℝ V V) +
    (faceDot x.2).comp (LinearMap.fst ℝ V V)
  map_add' x y := by
    apply LinearMap.ext
    intro z
    change (x.1+y.1) ⬝ᵥ z.2 + (x.2+y.2) ⬝ᵥ z.1 =
      x.1 ⬝ᵥ z.2 + x.2 ⬝ᵥ z.1 + (y.1 ⬝ᵥ z.2 + y.2 ⬝ᵥ z.1)
    rw [add_dotProduct,add_dotProduct]
    ring
  map_smul' c x := by
    apply LinearMap.ext
    intro z
    change (c • x.1) ⬝ᵥ z.2 + (c • x.2) ⬝ᵥ z.1 =
      c • (x.1 ⬝ᵥ z.2 + x.2 ⬝ᵥ z.1)
    rw [smul_dotProduct,smul_dotProduct,smul_add]

theorem linePair_symm (x y : W) : linePair x y = linePair y x := by
  change x.1 ⬝ᵥ y.2 + x.2 ⬝ᵥ y.1 = y.1 ⬝ᵥ x.2 + y.2 ⬝ᵥ x.1
  rw [dotProduct_comm x.1,dotProduct_comm x.2,add_comm]

theorem linePair_center (p n : V) (y : W) :
    linePair (n,crossProduct p n) y = n ⬝ᵥ aboutPoint p y := by
  change n ⬝ᵥ y.2 + crossProduct p n ⬝ᵥ y.1 = _
  rw [aboutPoint_apply,dotProduct_sub,dotProduct_comm _ y.1,
    triple_product_permutation y.1,triple_product_permutation n,
    ← cross_anticomm y.1 n,dotProduct_neg,sub_eq_add_neg]

theorem RegularContacts.orthogonal (h : RegularContacts S) (x : W) (_hx : x ∈ S)
    (hd : finrank ℝ (contactGerm S x) = 3) (u v : W)
    (hu : u ∈ contactGerm S x) (hv : v ∈ contactGerm S x) : linePair u v = 0 := by
  rw [linePair_symm]
  suffices contactGerm S x ≤ LinearMap.ker (linePair v) from this hu
  apply contactGerm_le
  filter_upwards [eventually_contactGerm_le S x] with y hy hys
  obtain ⟨p,n,rfl,hp⟩ := h y hys
  change linePair v _ = 0
  rw [linePair_symm,linePair_center]
  have ha := (hp.rank hys hy).2 hd
  change aboutPoint p v ∈ facePlane n
  rw [← ha]
  exact ⟨⟨v,hv⟩,rfl⟩

theorem linePair_inj : Function.Injective linePair := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  have h₁ : x.1 ⬝ᵥ x.1 + x.2 ⬝ᵥ (0 : V) = 0 := DFunLike.congr_fun hx (0,x.1)
  have h₂ : x.1 ⬝ᵥ (0 : V) + x.2 ⬝ᵥ x.2 = 0 := DFunLike.congr_fun hx (x.2,0)
  rw [dotProduct_zero,add_zero] at h₁
  rw [dotProduct_zero,zero_add] at h₂
  exact Prod.ext (dotProduct_self_eq_zero.mp h₁) (dotProduct_self_eq_zero.mp h₂)

theorem RegularContacts.maximal (h : RegularContacts S) (x : W) (hx : x ∈ S)
    (hd : finrank ℝ (contactGerm S x) = 3) (u : W)
    (hu : ∀ v ∈ contactGerm S x, linePair u v = 0) : u ∈ contactGerm S x := by
  let L := contactGerm S x
  have hl : L.map linePair ≤ L.dualAnnihilator := by
    rintro _ ⟨y,hy,rfl⟩
    exact (L.mem_dualAnnihilator _).mpr (h.orthogonal x hx hd y · hy)
  have eq := Submodule.eq_of_le_of_finrank_le hl (by
    rw [← (L.equivMapOfInjective linePair linePair_inj).finrank_eq]
    have ha := Subspace.finrank_add_finrank_dualAnnihilator_eq L
    rw [show finrank ℝ W = 6 by simp [SpatialWrench,LeanSolid.Math.Vector,finrank_prod]] at ha
    change finrank ℝ L = 3 at hd
    rw [hd] at ha ⊢
    exact (Nat.add_left_cancel (show 3 + _ = 3 + 3 from ha)).le)
  have hh : linePair u ∈ L.dualAnnihilator := (L.mem_dualAnnihilator _).mpr hu
  rw [← eq] at hh
  obtain ⟨y,hy,he⟩ := hh
  exact linePair_inj he ▸ hy

theorem RegularContacts.classify (h : RegularContacts S) (x : W) (hx : x ∈ S)
    (hd : finrank ℝ (contactGerm S x) = 3) :
    (∃ n, n ≠ 0 ∧ contactGerm S x = facePencil n) ∨
    ∃ p, contactGerm S x = throughPoint p := by
  obtain ⟨p,n,rfl,hp⟩ := h x hx
  have he := (hp.rank hx le_rfl).2 hd
  have hi : ∀ w ∈ contactGerm S (n,crossProduct p n), w.1 ⬝ᵥ w.2 = 0 := by
    intro w hw
    have hz : w.1 ⬝ᵥ w.2 + w.2 ⬝ᵥ w.1 = 0 := h.orthogonal _ hx hd w w hw hw
    rw [dotProduct_comm w.2] at hz
    linarith
  have ht : ∀ w ∈ contactGerm S (n,crossProduct p n), n ⬝ᵥ aboutPoint p w = 0 := by
    intro w hw
    change aboutPoint p w ∈ facePlane n
    rw [← he]
    exact ⟨⟨w,hw⟩,rfl⟩
  exact (classify_contact_space _ p n hp.normal hd (by rw [he,facePlane_rank hp.normal]) ht hi).imp_left
    fun e => ⟨n,hp.normal,e⟩

theorem RegularContacts.spans (h : RegularContacts S) : LocalSpans S (contactGerm S) := by
  apply localSpans_of_null S linePair linePair_symm _ h.rank _ h.maximal
  · intro y hy z hz ry rz he
    rcases h.classify y hy ry with ⟨n,hn,en⟩ | ⟨p,ep⟩ <;>
      rcases h.classify z hz rz with ⟨m,hm,em⟩ | ⟨q,eq⟩
    · rw [en,em] at he ⊢
      exact facePencil_join hn hm he
    · rw [en,eq]
      exact face_through_join q n hn
    · rw [ep,em,sup_comm]
      exact face_through_join p m hm
    · rw [ep,eq] at he ⊢
      exact through_join p q he
  · intro x hx
    obtain ⟨p,n,rfl,_⟩ := h x hx
    rw [linePair_center,aboutPoint_apply,sub_self,dotProduct_zero]
  · intro y hy ry w hw
    exact h.orthogonal y hy ry w w hw hw

theorem RegularContacts.seven (h : RegularContacts S)
    (ha : AvoidsPair (fun x : S => x.val))
    (hc : IsPositiveSpanning (fun x : S => x.val)) :
    ∃ u : Fin 7 → W, (∀ i, u i ∈ S) ∧ IsFormClosure u :=
  seven_off_double (by simp [SpatialWrench,LeanSolid.Math.Vector,finrank_prod]) h.spans ha hc

end LeanSolid.RigidBody.Grasping
