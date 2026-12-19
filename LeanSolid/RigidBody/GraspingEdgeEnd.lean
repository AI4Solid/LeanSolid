module

public import LeanSolid.RigidBody.GraspingEdgeSheet

/-! Normal mixtures at a regular concave edge, including both endpoints. -/
@[expose] public section
noncomputable section
namespace LeanSolid.RigidBody.Grasping

open LeanSolid.Math Filter Set Module Submodule
open scoped Topology RealInnerProductSpace

local notation "V" => Vector 3
local notation "W" => SpatialWrench

variable {S : Set W} {p n u d : V}


local notation "U" => Vector 2


def EdgeData (S : Set W) (q f g : ℝ → V) (t : ℝ) : Prop :=
  ∃ u v w : V, HasDerivAt q u t ∧ HasDerivAt f v t ∧ HasDerivAt g w t ∧
    u ≠ 0 ∧ u ⬝ᵥ f t = 0 ∧ u ⬝ᵥ g t = 0 ∧ f t ≠ 0 ∧ g t ∉ ℝ ∙ f t ∧
    ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → 0 < a+b →
      spatialFinger 0 (q t) (a • f t + b • g t) ∈ S

def EdgeInterior (S : Set W) : Set W :=
  {x | ∃ (q f g : ℝ → V) (t a b : ℝ), (∀ᶠ s in 𝓝 t, EdgeData S q f g s) ∧
    0 < a ∧ 0 < b ∧ x = spatialFinger 0 (q t) (a • f t + b • g t)}

theorem edgeInterior_subset (S : Set W) : EdgeInterior S ⊆ S := by
  rintro _ ⟨q,f,g,t,a,b,near,ha,hb,rfl⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,legal⟩ := near.self_of_nhds
  exact legal a b ha.le hb.le (add_pos ha hb)

theorem edgeInterior_rates {R : Set W} (sub : EdgeInterior S ⊆ R)
    {x : W} (hx : x ∈ EdgeInterior S) : SymmetricRay R x := by
  obtain ⟨q,f,g,t,a,b,near,ha,hb,rfl⟩ := hx
  obtain ⟨u,v,w,dq,df,dg,nu,of',og,nf,ng,_⟩ := near.self_of_nhds
  let T := fun s : ℝ => s + t
  have dT : HasDerivAt T 1 0 := (hasDerivAt_id' (0 : ℝ)).add_const t
  have eq : T 0 = t := zero_add _
  have ct : Tendsto T (𝓝 0) (𝓝 t) := eq ▸ dT.continuousAt.tendsto
  have shift (k : ℝ → V) (r : V) (dk : HasDerivAt k r t) : HasDerivAt (k ∘ T) r 0 := by
    have h := (show HasDerivAt k r (T 0) by rwa [eq]).scomp 0 dT
    rwa [one_smul] at h
  have legal : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ l m : ℝ, 0 < l → 0 < m →
      (l • f (T s) + m • g (T s),crossProduct (q (T s)) (l • f (T s) + m • g (T s))) ∈ R := by
    filter_upwards [ct.eventually (eventually_eventually_nhds.mpr near)] with s hs
    intro l m hl hm
    exact sub ⟨q,f,g,T s,l,m,hs,hl,hm,by simp [spatialFinger,torque]⟩
  have h := concave_edge_ray (shift _ _ dq) (shift _ _ df) (shift _ _ dg) nu
    (by simpa [eq]) (by simpa [eq]) (by simpa [eq]) (by simpa [eq]) legal ha hb
  simpa [spatialFinger,torque,eq] using h

def ClosedEdgeRay (S : Set W) (x : W) : Prop :=
  ∃ (q f g : ℝ → V) (a b : ℝ), (∀ᶠ s in 𝓝 0, EdgeData S q f g s) ∧
    0 ≤ a ∧ 0 ≤ b ∧ 0 < a+b ∧ x = spatialFinger 0 (q 0) (a • f 0 + b • g 0)

theorem ClosedEdgeRay.approx {x : W} (h : ClosedEdgeRay S x) : x ∈ closure (EdgeInterior S) := by
  obtain ⟨q,f,g,a,b,near,ha,hb,_,rfl⟩ := h
  let z := fun s : ℝ => spatialFinger 0 (q 0) ((a+s) • f 0 + (b+s) • g 0)
  have ct : Continuous z := by
    change Continuous (fun s : ℝ => ((a+s) • f 0 + (b+s) • g 0,
      continuousCrossProduct (q 0 - 0) ((a+s) • f 0 + (b+s) • g 0)))
    fun_prop
  have ht : Tendsto z (𝓝[>] 0) (𝓝 (z 0)) := (ct.tendsto _).mono_left nhdsWithin_le_nhds
  have mem : z 0 ∈ closure (EdgeInterior S) := by
    apply isClosed_closure.mem_of_tendsto ht
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact subset_closure ⟨q,f,g,0,a+s,b+s,near,add_pos_of_nonneg_of_pos ha hs,
      add_pos_of_nonneg_of_pos hb hs,rfl⟩
  simpa [z] using mem

theorem ClosedEdgeRay.changes {x : W} (h : ClosedEdgeRay S x) : ChangesRay S x := by
  obtain ⟨q,f,g,a,b,near,ha,hb,hab,rfl⟩ := h
  obtain ⟨u,v,w,dq,df,dg,nu,of',og,nf,ng,_⟩ := near.self_of_nhds
  let n := fun t => a • f t + b • g t
  have dn : HasDerivAt n (a • v + b • w) 0 :=
    ((a • ContinuousLinearMap.id ℝ V).hasFDerivAt.comp_hasDerivAt 0 df).add
      ((b • ContinuousLinearMap.id ℝ V).hasFDerivAt.comp_hasDerivAt 0 dg)
  have nz : n 0 ≠ 0 := by
    intro eq
    change a • f 0 + b • g 0 = 0 at eq
    by_cases bz : b = 0
    · rw [bz,zero_smul,add_zero] at eq
      exact (smul_ne_zero (show a ≠ 0 by linarith) nf) eq
    apply ng
    apply (Submodule.smul_mem_iff _ bz).mp
    rw [eq_neg_of_add_eq_zero_right eq]
    exact neg_mem (Submodule.smul_mem _ _ (mem_span_singleton_self _))
  have cross : crossProduct u (n 0) ≠ 0 := by
    intro eq
    obtain ⟨r,hr⟩ := mem_span_singleton.mp (cross_zero_span nu eq)
    have orth : u ⬝ᵥ n 0 = 0 := by
      simp [n,dotProduct_add,dotProduct_smul,of',og]
    rw [← hr,dotProduct_smul,smul_eq_mul] at orth
    have rz := (mul_eq_zero.mp orth).resolve_right (fun e' => nu (dotProduct_self_eq_zero.mp e'))
    exact nz (by rw [← hr,rz,zero_smul])
  apply rayMotion_of_contact_curve dq dn cross
  filter_upwards [near] with t ht
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,legal⟩ := ht
  exact legal a b ha hb hab

end LeanSolid.RigidBody.Grasping
