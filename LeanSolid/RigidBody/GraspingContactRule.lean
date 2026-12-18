module

public import LeanSolid.RigidBody.GraspingSpatialPieces
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.FunProp

/-! Exact incident-face contact rules and the obstruction from a continuous
rotation symmetry. No approximation by smooth contact graphs is needed. -/
@[expose] public section
noncomputable section
namespace LeanSolid.RigidBody.Grasping

open LeanSolid.Math Filter Set Metric
open scoped RealInnerProductSpace Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Exact permitted normal set at a point, with the inward signed
defining functions scaled to have unit gradient there. At a smooth point
or convex corner the allowed choices are the incident face normals.
At a reentrant edge all convex combinations of both are allowed. -/
def IncidentRule (K : Set E) (A : E → E → Prop) (p : E) : Prop :=
  (∃ (J : Type) (_ : Fintype J) (_ : Nonempty J) (n : J → E) (f : J → E → ℝ),
    (∀ i, ‖n i‖ = 1 ∧ HasFDerivAt (f i) (innerSL ℝ (n i)) p) ∧
    (∃ w, ∀ i, 0 < ⟪n i,w⟫) ∧
    (∀ᶠ x in 𝓝 p, x ∈ K ↔ ∀ i, f i p ≤ f i x) ∧
    (∀ v, A p v ↔ ∃ i, v = n i)) ∨
  (∃ (n m : E) (f g : E → ℝ), ‖n‖ = 1 ∧ ‖m‖ = 1 ∧ n ≠ -m ∧
    HasFDerivAt f (innerSL ℝ n) p ∧ HasFDerivAt g (innerSL ℝ m) p ∧
    (∀ᶠ x in 𝓝 p, ContinuousAt f x ∧ ContinuousAt g x) ∧
    (∀ᶠ x in 𝓝 p, x ∈ K ↔ f p ≤ f x ∨ g p ≤ g x) ∧
    (∀ v, A p v ↔ ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b = 1 ∧ v = a • n + b • m))

theorem IncidentRule.piece {K : Set E} {A : E → E → Prop} {p : E}
    (h : IncidentRule K A p) : BoundaryPiece K A p := by
  rcases h with ⟨J,hJ,hne,n,f,hf,hw,he,ha⟩|⟨n,m,f,g,hn,hm,ho,hd,hg,_,he,ha⟩
  · exact Or.inl ⟨J,hJ,hne,n,f,fun i => ⟨(hf i).1,(hf i).2,(ha _).mpr ⟨i,rfl⟩⟩,hw,he⟩
  · exact Or.inr ⟨n,m,f,g,hn,hm,ho,hd,hg,he,
      fun a b hp hq hab => (ha _).mpr ⟨a,b,hp,hq,hab,rfl⟩⟩

/-- Along any two-sided differentiable path on the frontier, each
admissible normal annihilates the velocity. On a reentrant union both
defining functions have a local maximum along this path. -/
theorem IncidentRule.tangent {K : Set E} {A : E → E → Prop} {p v u : E}
    (h : IncidentRule K A p) (hc : IsClosed K) (hv : A p v)
    {γ : ℝ → E} (hz : γ 0 = p) (hd : HasDerivAt γ u 0)
    (hs : ∀ t, γ t ∈ frontier K) : ⟪v,u⟫ = 0 := by
  have ht : Tendsto γ (𝓝 0) (𝓝 p) := hz ▸ hd.continuousAt
  rcases h with ⟨J,_,_,n,f,hf,_,he,ha⟩|⟨n,m,f,g,_,_,_,hf,hg,hc',he,ha⟩
  · obtain ⟨i,rfl⟩ := (ha _).mp hv
    have hl : IsLocalMin (f i ∘ γ) 0 := by
      change ∀ᶠ t in 𝓝 0, f i (γ 0) ≤ f i (γ t)
      rw [hz]
      exact (ht.eventually he).mono fun t h' => (h'.mp (hc.frontier_subset (hs t))) i
    exact hl.hasDerivAt_eq_zero ((hf i).2.comp_hasDerivAt_of_eq 0 hd hz.symm)
  · obtain ⟨a,b,_,_,_,rfl⟩ := (ha _).mp hv
    have hmax : ∀ᶠ t in 𝓝 0, f (γ t) ≤ f p ∧ g (γ t) ≤ g p := by
      filter_upwards [ht.eventually hc',ht.eventually he.eventually_nhds] with t hcont hx
      by_contra! hn
      apply (hs t).2
      rw [mem_interior_iff_mem_nhds]
      by_cases hlt : f p < f (γ t)
      · filter_upwards [hx,hcont.1.eventually (lt_mem_nhds hlt)] with y hy h'
        exact hy.mpr (.inl h'.le)
      · filter_upwards [hx,hcont.2.eventually (lt_mem_nhds (hn (le_of_not_gt hlt)))] with y hy h'
        exact hy.mpr (.inr h'.le)
    have h₁ : IsLocalMax (f ∘ γ) 0 := by
      change ∀ᶠ t in 𝓝 0, f (γ t) ≤ f (γ 0)
      rw [hz]; exact hmax.mono fun _ h' => h'.1
    have h₂ : IsLocalMax (g ∘ γ) 0 := by
      change ∀ᶠ t in 𝓝 0, g (γ t) ≤ g (γ 0)
      rw [hz]; exact hmax.mono fun _ h' => h'.2
    have h₃ : ⟪n,u⟫ = 0 := h₁.hasDerivAt_eq_zero (hf.comp_hasDerivAt_of_eq 0 hd hz.symm)
    have h₄ : ⟪m,u⟫ = 0 := h₂.hasDerivAt_eq_zero (hg.comp_hasDerivAt_of_eq 0 hd hz.symm)
    simp [inner_add_left,real_inner_smul_left,h₃,h₄]

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "e₃" => EuclideanSpace.equiv (Fin 3) ℝ

variable {K : Set V} {A : V → V → Prop}

theorem rotation_frontier {o a : Vector 3}
    (hs : ∀ x t, (e₃).symm (rotationOrbit o a x t) ∈ K ↔ (e₃).symm x ∈ K)
    (hc : IsClosed K) {p : V} (hp : p ∈ frontier K) (t : ℝ) :
    (e₃).symm (rotationOrbit o a (e₃ p) t) ∈ frontier K := by
  let R := fun x => (e₃).symm (rotationOrbit o a (e₃ x) t)
  have he (x) : R x ∈ K ↔ x ∈ K := by
    simpa only [R,ContinuousLinearEquiv.symm_apply_apply] using hs (e₃ x) t
  have hr : Continuous R := by
    have ht : Continuous (fun x : Vector 3 => rotationOrbit o a x t) := by
      unfold rotationOrbit axialPart
      simp only [cross_apply,dotProduct,Fin.sum_univ_three]
      fun_prop
    exact (e₃).symm.continuous.comp (ht.comp (e₃).continuous)
  refine ⟨subset_closure ((he p).mpr (hc.frontier_subset hp)),fun h => hp.2 ?_⟩
  rw [mem_interior_iff_mem_nhds] at h ⊢
  exact (hr.continuousAt.eventually (show ∀ᶠ y in 𝓝 (R p), y ∈ K from h)).mono
    fun y hy => (he y).mp hy

/-- Continuous rotational symmetry obstructs positive spanning for the
exact face and dihedral rules, even when the selected contact is on a ridge. -/
theorem spatial_pieces_iff (hc : IsCompact K) (hne : K.Nonempty)
    (h : ∀ p ∈ frontier K, IncidentRule K A p) (hf : ∀ p v, A p v → p ∈ frontier K)
    (origin : Vector 3) :
    IsPositiveSpanning (fun i : FingerIndex A => spatialFinger origin (e₃ i.val.1) (e₃ i.val.2))
      ↔ ∀ o a : Vector 3, a ≠ 0 →
        ¬ ∀ x t, (e₃).symm (rotationOrbit o a x t) ∈ K ↔ (e₃).symm x ∈ K := by
  refine ⟨?_,fun hn => (spatial_twelve_of_pieces hc hne (fun p hp => (h p hp).piece)
    origin hn).1⟩
  intro hspan o a ha hs
  apply not_positiveSpanning_of_oneSided_twist origin (fun i : FingerIndex A => e₃ i.val.1)
    (fun i => e₃ i.val.2) (crossProduct a (origin - o)) a (Or.inr ha) _ hspan
  intro i
  let p := i.val.1
  have hp := hf _ _ i.property
  let u := crossProduct a (e₃ p - o)
  have hd : HasDerivAt (rotationOrbit o a (e₃ p)) u 0 := by
    apply hasDerivAt_pi.mpr
    intro j
    simpa only [u,rotationOrbit_zero,rigidVelocity,zero_add] using
      rotationOrbit_isTrajectory o a (e₃ p) ha 0 j
  have hr := (e₃).symm.hasFDerivAt.comp_hasDerivAt 0 hd
  have ht := (h p hp).tangent hc.isClosed i.property (γ := (e₃).symm ∘ rotationOrbit o a (e₃ p))
    (by simp [p]) hr (rotation_frontier hs hc.isClosed hp)
  change ⟪i.val.2,(e₃).symm u⟫ = 0 at ht
  have he : crossProduct a (origin - o) + crossProduct a (e₃ p - origin) = u := by
    rw [← map_add]
    unfold u
    congr 1
    abel
  change e₃ i.val.2 ⬝ᵥ (crossProduct a (origin - o) + crossProduct a (e₃ p - origin)) ≤ 0
  rw [he]
  simpa [PiLp.inner_apply,dotProduct,mul_comm] using ht.le

end LeanSolid.RigidBody.Grasping
