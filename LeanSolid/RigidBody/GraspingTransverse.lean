module

public import LeanSolid.RigidBody.GraspingTriangle
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! Contact velocities escape any two-space containing the load.
The moment is measured at the contact, so no curvature bound is needed. -/
@[expose] public section
noncomputable section
namespace LeanSolid.RigidBody.Grasping

open LeanSolid.Math Filter Set Module Submodule
open scoped Topology

local notation "V" => Vector 3
local notation "W" => SpatialWrench

def SmoothRay (S : Set W) (x : W) : Prop :=
  ∃ p n : V, n ≠ 0 ∧ x = (n,crossProduct p n) ∧
    ∀ v : V, n ⬝ᵥ v = 0 → ∃ (a b : ℝ → V) (u : V),
      a 0 = p ∧ b 0 = n ∧ HasDerivAt a v 0 ∧ HasDerivAt b u 0 ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), (b t,crossProduct (a t) (b t)) ∈ S

variable {S : Set W} {x : W}

theorem SmoothRay.escape (h : SmoothRay S x) (P : Submodule ℝ W)
    (hx : x ∈ P) (hr : finrank ℝ P ≤ 2) :
    ∃ (q : ℝ → W) (w : W), HasDerivAt q w 0 ∧ q 0 = x ∧
      (∀ᶠ t in 𝓝 (0 : ℝ), q t ∈ S) ∧ w ∉ P := by
  obtain ⟨p,n,hn,rfl,move⟩ := h
  by_contra! bad
  let A := (aboutPoint p).comp P.subtype
  have le : facePlane n ≤ LinearMap.range A := by
    intro m hm
    have hz : n ⬝ᵥ m = 0 := hm
    have hn' : n ⬝ᵥ n ≠ 0 := fun e => hn (dotProduct_self_eq_zero.mp e)
    let v := (n ⬝ᵥ n)⁻¹ • crossProduct n m
    have hv : n ⬝ᵥ v = 0 := by simp [v,dotProduct_smul,dot_self_cross]
    have he : crossProduct v n = m := by
      simp [v,map_smul,cross_cross_eq_smul_sub_smul,dotProduct_comm m n,hz,inv_smul_smul₀ hn']
    obtain ⟨a,b,u,ha,hb,da,db,hs⟩ := move v hv
    have hd := (continuousCrossProduct.hasFDerivAt_of_bilinear da.hasFDerivAt db.hasFDerivAt).hasDerivAt
    have hh := bad (fun t => (b t,crossProduct (a t) (b t))) _ (db.prodMk hd)
      (by rw [ha,hb]) hs
    refine ⟨⟨_,hh⟩,?_⟩
    change crossProduct (a 0) ((ContinuousLinearMap.toSpanSingleton ℝ u) 1) +
      crossProduct ((ContinuousLinearMap.toSpanSingleton ℝ v) 1) (b 0) - crossProduct p u = m
    simp [ha,hb,he]
  let z : P := ⟨(n,crossProduct p n),hx⟩
  have hne : z ≠ 0 := fun eq => hn (congrArg (fun y : P => y.val.1) eq)
  have hk : ℝ ∙ z ≤ LinearMap.ker A := (span_singleton_le_iff_mem _ _).mpr (sub_self _)
  have ha := Submodule.finrank_mono hk
  rw [finrank_span_singleton hne] at ha
  have hb := Submodule.finrank_mono le
  rw [facePlane_rank hn] at hb
  have hd := A.finrank_range_add_finrank_ker
  omega

theorem LocalSpans.smooth_triples (h : LocalSpans S (contactGerm S))
    (hc : IsPositiveSpanning (fun x : S => x.val)) (hn : ¬ SevenAvailable S) :
    ∃ T : Submodule ℝ W, finrank ℝ T = 4 ∧ (∃ u ∈ S, contactGerm S u = T) ∧
      (∀ x ∈ Escapes S T, x ≠ 0 → ChangesRay S x →
        ∃ k : W →L[ℝ] ℝ, k x < 0 ∧ ∀ y ∈ Escapes S T, k y ≤ 0) ∧
      ∀ x y z : W, x ∈ S → y ∈ S → z ∈ S → x ≠ 0 → y ≠ 0 → z ≠ 0 →
        x + y + z = 0 → SmoothRay S x → x ∈ T := by
  obtain ⟨T,ht,hu,hs,hh⟩ := h.triangle_four
    (by simp [SpatialWrench,LeanSolid.Math.Vector,finrank_prod]) hc hn
  refine ⟨T,ht,hu,hs,?_⟩
  intro x y z hx hy hz xn yn zn eq hm
  let P := (ℝ ∙ y ⊔ ℝ ∙ z : Submodule ℝ W)
  have hpy : y ∈ P := mem_sup_left (mem_span_singleton_self _)
  have hpz : z ∈ P := mem_sup_right (mem_span_singleton_self _)
  have hpx : x ∈ P := by
    rw [show x = -(y+z) from eq_neg_of_add_eq_zero_left (by rwa [← add_assoc])]
    exact neg_mem (P.add_mem hpy hpz)
  have hr : finrank ℝ P ≤ 2 := by
    have ha := Submodule.finrank_sup_add_finrank_inf_eq (ℝ ∙ y) (ℝ ∙ z)
    rw [finrank_span_singleton yn,finrank_span_singleton zn] at ha
    unfold P
    omega
  obtain ⟨p,v,hv,h0,hp,hout⟩ := hm.escape P hpx hr
  obtain ⟨f,hf,hf'⟩ := annihilator_one hout
  exact hh f.toLinearMap x y z hx hy hz xn yn zn eq (hf' y hpy) (hf' z hpz)
    p v h0 hv hp (by change f v ≠ 0; rw [hf]; exact one_ne_zero)

theorem RegularContacts.smooth_triples (h : RegularContacts S)
    (hc : IsPositiveSpanning (fun x : S => x.val)) (hn : ¬ SevenAvailable S) :
    ∃ T : Submodule ℝ W, finrank ℝ T = 4 ∧ (∃ u ∈ S, contactGerm S u = T) ∧
      (∀ x ∈ Escapes S T, x ≠ 0 → ChangesRay S x →
        ∃ k : W →L[ℝ] ℝ, k x < 0 ∧ ∀ y ∈ Escapes S T, k y ≤ 0) ∧
      ∀ x y z : W, x ∈ S → y ∈ S → z ∈ S → x ≠ 0 → y ≠ 0 → z ≠ 0 →
        x + y + z = 0 → SmoothRay S x → x ∈ T :=
  h.spans.smooth_triples hc hn

theorem SmoothRay.changes (h : SmoothRay S x) (hx : x ≠ 0) : ChangesRay S x :=
  h.escape (ℝ ∙ x) (mem_span_singleton_self _) (by rw [finrank_span_singleton hx]; decide)

end LeanSolid.RigidBody.Grasping
