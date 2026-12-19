module

public import LeanSolid.RigidBody.GraspingPolySurface
import Mathlib.Tactic.FinCases
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! Seven fingers suffice for polyhedra. Only relative interiors of
facets are used. No regularity of the insphere contacts is required. -/
@[expose] public section
noncomputable section
namespace LeanSolid.RigidBody.Grasping

open LeanSolid.Math Filter Set Metric Module Submodule
open scoped Topology NNReal RealInnerProductSpace

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "e" => EuclideanSpace.equiv (Fin 3) ℝ
variable {K : Set V} {p n : V}

def flatWrenches (K : Set V) (o : Vector 3) : Set SpatialWrench :=
  {w | ∃ p n, FlatAt K p n ∧ w = spatialFinger o (e p) (e n)}

theorem flat_pencils (K : Set V) (o : Vector 3) :
    PencilFamily (flatWrenches K o) (fun w => facePencil w.1) := by
  apply surface_pencil
  rintro _ ⟨p,n,h,rfl⟩
  have hn : e n ≠ 0 := (map_ne_zero_iff _ (e).injective).mpr
    (norm_ne_zero_iff.mp (by rw [h.1]; exact one_ne_zero))
  refine ⟨hn,dot_cross_self _ _,?_⟩
  intro y hy
  change e n ⬝ᵥ y = 0 at hy
  obtain ⟨v,hv⟩ := tilt_offset hn (show e n ⬝ᵥ -y = 0 by rw [dotProduct_neg,hy,neg_zero])
  let u := v - ⟪n,v⟫ • n
  have hu : ⟪n,u⟫ = 0 := by simp [u,inner_sub_right,real_inner_smul_right,h.1]
  have hcross : crossProduct (e u) (e n) = y := by
    rw [← cross_anticomm]
    simp [u,map_sub,map_smul,hv,cross_self]
  filter_upwards [h.slide hu] with t ht
  refine ⟨_,_,ht,?_⟩
  change (e n,torque o (e p) (e n) + t • y) = _
  simp [spatialFinger,torque,map_add,map_smul,add_sub_right_comm,hcross]

theorem PolySurface.inward (D : PolySurface K) (hc : IsClosed K)
    (o l a : Vector 3) (hs : ∀ p n, FlatAt K p n → 0 ≤ e n ⬝ᵥ rigidVelocity o l a (e p)) :
    ∀ p ∈ frontier K, (e).symm (rigidVelocity o l a (e p)) ∈ tangentConeAt ℝ≥0 K p := by
  intro p hp
  apply D.tangent hc hp (fun x => (e).symm (rigidVelocity o l a (e x)))
  · unfold rigidVelocity
    exact (e).symm.continuous.comp (continuous_const.add
      ((crossProduct a).toContinuousLinearMap.continuous.comp ((e).continuous.sub continuous_const)))
  intro x n hn
  have he (u : Vector 3) : ⟪n,(e).symm u⟫ = e n ⬝ᵥ u := by
    simp [PiLp.inner_apply,dotProduct,mul_comm]
  rw [he]
  exact hs x n hn

theorem PolySurface.axis (D : PolySurface K) (hc : IsCompact K) (hne : K.Nonempty)
    (o l a : Vector 3) (hs : ∀ p n, FlatAt K p n → 0 ≤ e n ⬝ᵥ rigidVelocity o l a (e p))
    (hn : l ≠ 0 ∨ a ≠ 0) :
    a ≠ 0 ∧ ∃ z, ∀ x t, (e).symm (rotationOrbit z a x t) ∈ K ↔ (e).symm x ∈ K := by
  obtain ⟨x,hx⟩ := hne
  obtain ⟨path,hp,hpath⟩ := exists_rigidVelocityTrajectory o l a (e x)
  have ht := D.inward hc.isClosed o l a hs
  have hm := rigidTrajectory_mem_of_tangency K hc.isClosed o l a ht path hpath
    (by simpa [hp] using hx)
  have hb : Bornology.IsBounded (e '' K) := (hc.image (e).continuous).isBounded
  have hmem (t : ℝ) (h : 0 ≤ t) : path t ∈ e '' K :=
    ⟨_,hm t h,(e).apply_symm_apply _⟩
  obtain ⟨ha,z,hz⟩ := exists_rotation_axis_of_bounded_trajectory _ hb o l a hn path hmem hpath
  refine ⟨ha,z,rotationOrbit_mem_iff_of_frontier_posTangentConeAt K hc.isClosed z a ha ?_⟩
  simpa only [hz] using ht

theorem flat_axial (hc : IsClosed K) {o a : Vector 3} (ha : a ≠ 0)
    (hs : ∀ x t, (e).symm (rotationOrbit o a x t) ∈ K ↔ (e).symm x ∈ K)
    (hp : FlatAt K p n) : a ⬝ᵥ torque o (e p) (e n) = 0 := by
  let u := crossProduct a (e p - o)
  have hd : HasDerivAt (rotationOrbit o a (e p)) u 0 := by
    apply hasDerivAt_pi.mpr
    intro j
    simpa only [u,rotationOrbit_zero,rigidVelocity,zero_add] using
      rotationOrbit_isTrajectory o a (e p) ha 0 j
  let γ := (e).symm ∘ rotationOrbit o a (e p)
  have hr : HasDerivAt γ ((e).symm u) 0 := (e).symm.hasFDerivAt.comp_hasDerivAt 0 hd
  have hz : γ 0 = p := by simp [γ]
  have hm : IsLocalMin (innerSL ℝ n ∘ γ) 0 := by
    have ht : Tendsto γ (𝓝 0) (𝓝 p) := hz ▸ hr.continuousAt
    filter_upwards [ht.eventually hp.2] with t ht'
    change ⟪n,γ 0⟫ ≤ ⟪n,γ t⟫
    rw [hz]
    exact ht'.mp ((hs _ _).mpr (by simpa using hc.frontier_subset hp.front))
  have hh : ⟪n,(e).symm u⟫ = 0 :=
    hm.hasDerivAt_eq_zero ((innerSL ℝ n).hasFDerivAt.comp_hasDerivAt 0 hr)
  rw [torque,triple_product_permutation,triple_product_permutation]
  simpa [u,PiLp.inner_apply,dotProduct,mul_comm] using hh

theorem PolySurface.no_axis (D : PolySurface K) (hc : IsCompact K) (hne : K.Nonempty) :
    ¬ HasRotationAxis K := by
  rintro ⟨o,a,ha,hs⟩
  let P := LinearMap.ker ((faceDot a).comp (LinearMap.snd ℝ (Vector 3) (Vector 3)))
  have hh (p n) (hp : FlatAt K p n) : facePencil (e n) ≤ P := by
    apply (flat_pencils K o).move (spatialFinger o (e p) (e n)) ⟨p,n,hp,rfl⟩
    filter_upwards with w hw
    obtain ⟨q,m,hm,rfl⟩ := hw
    exact flat_axial hc.isClosed ha hs hm
  have hz (v : Vector 3) : crossProduct a v = 0 := by
    by_contra h
    have hx : ∀ p n, FlatAt K p n → 0 ≤ e n ⬝ᵥ rigidVelocity o (crossProduct a v) 0 (e p) := by
      intro p n hp
      have h0 : a ⬝ᵥ crossProduct v (e n) = 0 :=
        hh p n hp (show ((0,crossProduct v (e n)) : SpatialWrench) ∈ facePencil (e n)
          from ⟨zero_mem _,dot_cross_self _ _⟩)
      rw [triple_product_permutation,triple_product_permutation] at h0
      simp [rigidVelocity,h0]
    exact (D.axis hc hne _ _ _ hx (Or.inl h)).1 rfl
  apply ha
  have h₁ := hz ![1,0,0]
  have h₂ := hz ![0,1,0]
  rw [cross_apply] at h₁ h₂
  funext i
  fin_cases i
  · simpa using congrFun h₂ 2
  · simpa using congrFun h₁ 2
  · simpa using congrFun h₁ 1

/-- Corollary 2. A compact polyhedral solid admits seven contacts in
open faces. In particular, no choice of vertex forces is needed. -/
theorem polyhedron_seven (D : PolySurface K) (hc : IsCompact K) (hne : K.Nonempty)
    (o : Vector 3) :
    ∃ p n : Fin 7 → V, (∀ i, FlatAt K (p i) (n i)) ∧
      IsFormClosure (fun i => spatialFinger o (e (p i)) (e (n i))) := by
  have hs : IsPositiveSpanning (fun w : flatWrenches K o => w.val) := by
    by_contra hn
    let J := FingerIndex (FlatAt K)
    have hh : ¬ IsPositiveSpanning
        (fun i : J => spatialFinger o (e i.val.1) (e i.val.2)) := by
      obtain ⟨f,hf,hneg⟩ := (not_positiveSpanning_iff_separator _).mp hn
      apply (not_positiveSpanning_iff_separator _).mpr
      exact ⟨f,hf,fun i => hneg ⟨_,i.val.1,i.val.2,i.property,rfl⟩⟩
    obtain ⟨l,a,ha,hside⟩ := exists_oneSided_twist_of_not_positiveSpanning o
      (fun i : J => e i.val.1) (fun i : J => e i.val.2) hh
    have hw : ∀ p n, FlatAt K p n → 0 ≤ e n ⬝ᵥ rigidVelocity o (-l) (-a) (e p) := by
      intro p n hp
      simp only [rigidVelocity,map_neg,LinearMap.neg_apply]
      rw [← neg_add,dotProduct_neg,neg_nonneg]
      exact hside ⟨(p,n),hp⟩
    obtain ⟨ha',z,hz⟩ := D.axis hc hne _ _ _ hw (ha.imp neg_ne_zero.mpr neg_ne_zero.mpr)
    exact D.no_axis hc hne ⟨z,-a,ha',hz⟩
  obtain ⟨w,hw,hw'⟩ := seven_of_pencils
    (by simp [SpatialWrench,Module.finrank_prod,LeanSolid.Math.Vector]) (flat_pencils K o) hs
  choose p n hp he using hw
  exact ⟨p,n,hp,by rwa [← funext he]⟩

end LeanSolid.RigidBody.Grasping
