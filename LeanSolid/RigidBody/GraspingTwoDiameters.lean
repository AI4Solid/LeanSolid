module

public import LeanSolid.RigidBody.GraspingConfined
public import LeanSolid.RigidBody.GraspingRadialCover
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! Two distinct diameters with isolated endpoints. -/
@[expose] public section
noncomputable section
namespace LeanSolid.RigidBody.Grasping

open LeanSolid.Math Filter Set Module Submodule
open scoped Topology

local notation "V" => Vector 3
local notation "W" => SpatialWrench
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "e" => EuclideanSpace.equiv (Fin 3) ℝ

variable {K : Set E} {A : E → E → Prop} {b c d : E}

def ballRay (c b : E) := spatialFinger 0 (e b) (e (c-b))

theorem ballRay_center (c b : E) :
    ballRay c b = (e (c-b),crossProduct (e c) (e (c-b))) := by
  have hz : crossProduct (e c) (e (c-b)) - crossProduct (e b) (e (c-b)) = 0 := by
    rw [← LinearMap.sub_apply,← map_sub,← map_sub,cross_self]
  simp only [ballRay,spatialFinger,torque,sub_zero,sub_eq_zero.mp hz]

theorem ballRay_opposite (c b : E) : ballRay c (c+(c-b)) = -ballRay c b := by
  rw [ballRay_center,ballRay_center,show c-(c+(c-b)) = -(c-b) by abel]
  simp

theorem IsolatedTouch.ray (hb : IsolatedTouch K c b)
    (h : ∀ x ∈ frontier K, HasLocalContactModel K A x) : ballRay c b ∈ contactRays K A :=
  ⟨b,c-b,hb.1,exists_admissible_radial_ray_of_ball_local_models K A c b (dist c b)
    hb.2.1 (dist_eq_norm _ _).symm hb.2.2.1 (h b hb.1),rfl⟩

def RayMotion (S : Set W) (x : W) : Prop :=
  ∃ (z : ℝ → W) (v : W), HasDerivAt z v 0 ∧ z 0 = x ∧
    (∀ᶠ u in 𝓝 (0 : ℝ), z u ∈ S) ∧ v ∉ ℝ ∙ x

structure MovingDiameter (K : Set E) (A : E → E → Prop) (c b : E) : Prop where
  first : IsolatedTouch K c b
  second : IsolatedTouch K c (c+(c-b))
  motion : RayMotion (contactRays K A) (ballRay c b)

theorem MovingDiameter.confined (hb : MovingDiameter K A c b)
    (h : ∀ x ∈ frontier K, HasLocalContactModel K A x)
    {T : Submodule ℝ W}
    (ht : ∀ x ≠ (0 : W), MovingOpposite (contactRays K A) x →
      contactGerm (contactRays K A) x ≤ T ∨ contactGerm (contactRays K A) (-x) ≤ T) :
    ∃ a, IsolatedTouch K c a ∧ LocallyConfined K A a c T ∧
      ℝ ∙ e (c-a) = ℝ ∙ e (c-b) := by
  have hn : ballRay c b ≠ 0 := by
    intro he
    have hh : e (c-b) = 0 := congrArg Prod.fst he
    rw [map_eq_zero_iff _ (e).injective,sub_eq_zero] at hh
    exact dist_pos.mp hb.first.2.1 hh
  have hy := hb.second.ray h
  rw [ballRay_opposite] at hy
  rcases ht _ hn ⟨hy,hb.motion⟩ with ha|ha
  · exact ⟨b,hb.first,locallyConfined_of_germ_le ha,rfl⟩
  rw [← ballRay_opposite] at ha
  refine ⟨_,hb.second,locallyConfined_of_germ_le ha,?_⟩
  rw [show c-(c+(c-b)) = -(c-b) by abel,map_neg]
  apply le_antisymm
  · exact (span_singleton_le_iff_mem _ _).mpr (neg_mem (mem_span_singleton_self _))
  · apply (span_singleton_le_iff_mem _ _).mpr
    exact neg_mem_iff.mp (mem_span_singleton_self _)

theorem seven_of_two_diameters (hc : IsClosed K)
    (h : ∀ x ∈ frontier K, HasLocalContactModel K A x)
    (hr : RegularContacts (contactRays K A))
    (hp : IsPositiveSpanning (fun x : contactRays K A => x.val))
    (hb : MovingDiameter K A c b) (hd : MovingDiameter K A c d)
    (hne : ℝ ∙ e (c-b) ≠ ℝ ∙ e (c-d)) :
    ∃ p n : Fin 7 → E, (∀ j, p j ∈ frontier K ∧ A (p j) (n j)) ∧
      IsFormClosure (fun j => spatialFinger 0 (e (p j)) (e (n j))) := by
  apply SevenAvailable.realize (S := contactRays K A) _ (Subset.refl _)
  by_contra hn
  obtain ⟨T,ht,hw⟩ := hr.spans.one_confined
    (by simp [SpatialWrench,LeanSolid.Math.Vector,finrank_prod]) hp hn
  obtain ⟨a,ha,h₁,ea⟩ := hb.confined h hw
  obtain ⟨z,hz,h₂,ez⟩ := hd.confined h hw
  apply hne
  rw [← ea,← ez]
  exact le_antisymm
    ((span_singleton_le_iff_mem _ _).mpr (confined_parallel hz ha hc h h₂ h₁ ht.le))
    ((span_singleton_le_iff_mem _ _).mpr (confined_parallel ha hz hc h h₁ h₂ ht.le))

theorem rayMotion_of_contact_curve {S : Set W} {p n : ℝ → V} {v u : V}
    (hp : HasDerivAt p v 0) (hn : HasDerivAt n u 0)
    (hv : crossProduct v (n 0) ≠ 0)
    (hm : ∀ᶠ t in 𝓝 (0 : ℝ), spatialFinger 0 (p t) (n t) ∈ S) :
    RayMotion S (spatialFinger 0 (p 0) (n 0)) := by
  have hd := (continuousCrossProduct.hasFDerivAt_of_bilinear hp.hasFDerivAt hn.hasFDerivAt).hasDerivAt
  refine ⟨fun t => (n t,crossProduct (p t) (n t)),_,hn.prodMk hd,?_,?_,?_⟩
  · simp [spatialFinger,torque]
  · simpa only [spatialFinger,torque,sub_zero] using hm
  intro hmem
  obtain ⟨r,he⟩ := mem_span_singleton.mp hmem
  have he₁ : r • n 0 = u := congrArg Prod.fst he
  have he₂ := congrArg Prod.snd he
  change r • crossProduct (p 0 - 0) (n 0) =
    crossProduct (p 0) ((ContinuousLinearMap.toSpanSingleton ℝ u) 1) +
      crossProduct ((ContinuousLinearMap.toSpanSingleton ℝ v) 1) (n 0) at he₂
  simp only [ContinuousLinearMap.toSpanSingleton_apply,one_smul,sub_zero,← he₁,map_smul] at he₂
  exact hv (add_left_cancel ((add_zero _).trans he₂)).symm

end LeanSolid.RigidBody.Grasping
