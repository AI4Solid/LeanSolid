module

public import LeanSolid.RigidBody.GraspingDense
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! A regular family of lines of action along the interior of a concave edge. -/
@[expose] public section
noncomputable section
namespace LeanSolid.RigidBody.Grasping

open LeanSolid.Math Filter Set Module Submodule
open scoped Topology

local notation "V" => Vector 3
local notation "W" => SpatialWrench

variable {S : Set W} {p n u d : V}

/-- Slide the representative along its normal. This does not move the physical
finger or change its wrench. The new representative has two independent
position velocities, even when the original contact moves only along a curve. -/
theorem edge_sheet_ray (hn : n ≠ 0) (hu : u ≠ 0)
    (motion : ∀ (a : ℝ) (z : V), u ⬝ᵥ z = 0 → ∃ q m : ℝ → V, q 0 = p ∧ m 0 = n ∧
      HasDerivAt q (a • u) 0 ∧ HasDerivAt m (a • d + z) 0 ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), (m t,crossProduct (q t) (m t)) ∈ S) :
    SymmetricRay S (n,crossProduct p n) := by
  have nn : u ⬝ᵥ u ≠ 0 := fun h => hu (dotProduct_self_eq_zero.mp h)
  obtain ⟨r,nr,den⟩ : ∃ r : ℝ, r ≠ 0 ∧ u ⬝ᵥ u + r * (u ⬝ᵥ d) ≠ 0 := by
    by_cases e : u ⬝ᵥ u + 1 * (u ⬝ᵥ d) = 0
    · exact ⟨-1,by norm_num,fun bad => nn (by linarith)⟩
    exact ⟨1,one_ne_zero,e⟩
  let a := fun v : V => (u ⬝ᵥ v) / (u ⬝ᵥ u + r * (u ⬝ᵥ d))
  let D := fun v : V => r⁻¹ • (v - a v • u)
  refine ⟨p + r • n,n,hn,?_,D,?_,?_⟩
  · simp [map_add,map_smul,cross_self]
  · intro v w _ _
    simp only [D,a,smul_dotProduct,sub_dotProduct]
    rw [dotProduct_comm v w]
    ring
  intro v _
  let z := D v - a v • d
  have hz : u ⬝ᵥ z = 0 := by
    simp only [z,D,dotProduct_sub,dotProduct_smul,smul_eq_mul]
    have eq : a v * (u ⬝ᵥ u + r * (u ⬝ᵥ d)) = u ⬝ᵥ v := div_mul_cancel₀ _ den
    field_simp
    linarith
  obtain ⟨q,m,hq,hm,dq,dm,mem⟩ := motion (a v) z hz
  have eq : a v • d + z = D v := add_sub_cancel _ _
  rw [eq] at dm
  refine ⟨fun t => q t + r • m t,m,by simp [hq,hm],hm,?_,dm,?_⟩
  · have dh : HasDerivAt (fun t => r • m t) (r • D v) 0 :=
      (r • ContinuousLinearMap.id ℝ V).hasFDerivAt.comp_hasDerivAt 0 dm
    have dd := dq.add dh
    rw [show a v • u + r • D v = v by unfold D; rw [smul_inv_smul₀ nr,add_sub_cancel]] at dd
    exact dd
  filter_upwards [mem] with t ht
  simpa [map_add,map_smul,cross_self] using ht

/-- A two-sided edge chart with two independent incident normals. The test
family only needs strictly positive mixtures, so no endpoint regularity is used. -/
theorem concave_edge_ray {q f g : ℝ → V} {v w : V}
    (dq : HasDerivAt q u 0) (df : HasDerivAt f v 0) (dg : HasDerivAt g w 0)
    (hu : u ≠ 0) (hf : u ⬝ᵥ f 0 = 0) (hg : u ⬝ᵥ g 0 = 0)
    (nf : f 0 ≠ 0) (ng : g 0 ∉ ℝ ∙ f 0)
    (legal : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ a b : ℝ, 0 < a → 0 < b →
      (a • f t + b • g t,crossProduct (q t) (a • f t + b • g t)) ∈ S)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    SymmetricRay S (a • f 0 + b • g 0,crossProduct (q 0) (a • f 0 + b • g 0)) := by
  have hn : a • f 0 + b • g 0 ≠ 0 := by
    intro eq
    apply ng
    apply (Submodule.smul_mem_iff _ hb.ne').mp
    rw [eq_neg_of_add_eq_zero_right eq]
    exact neg_mem (Submodule.smul_mem _ _ (mem_span_singleton_self _))
  have plane : ℝ ∙ f 0 ⊔ ℝ ∙ g 0 = facePlane u := by
    apply Submodule.eq_of_le_of_finrank_le
      (sup_le ((span_singleton_le_iff_mem _ _).mpr hf) ((span_singleton_le_iff_mem _ _).mpr hg))
    have lt : ℝ ∙ f 0 < ℝ ∙ f 0 ⊔ ℝ ∙ g 0 :=
      lt_of_le_not_ge le_sup_left (fun h => ng (h (mem_sup_right (mem_span_singleton_self _))))
    have hh := Submodule.finrank_lt_finrank_of_lt lt
    rw [finrank_span_singleton nf] at hh
    rw [facePlane_rank hu]
    omega
  apply edge_sheet_ray (d:=a • v + b • w) hn hu
  intro l z hz
  have mem : z ∈ facePlane u := hz
  rw [← plane] at mem
  obtain ⟨y,hy,x,hx,rfl⟩ := Submodule.mem_sup.mp mem
  obtain ⟨c,rfl⟩ := mem_span_singleton.mp hy
  obtain ⟨d,rfl⟩ := mem_span_singleton.mp hx
  let T := fun t : ℝ => l * t
  have dt : HasDerivAt T l 0 := by simpa [T] using (hasDerivAt_id' (0 : ℝ)).const_mul l
  have reparam (k : ℝ → V) (r : V) (hk : HasDerivAt k r 0) :
      HasDerivAt (k ∘ T) (l • r) 0 :=
    (show HasDerivAt k r (T 0) by simpa [T]).scomp 0 dt
  let A := fun t : ℝ => a + c*t
  let B := fun t : ℝ => b + d*t
  have da : HasDerivAt A c 0 := by
    simpa [A] using ((hasDerivAt_id' (0 : ℝ)).const_mul c).const_add a
  have db : HasDerivAt B d 0 := by
    simpa [B] using ((hasDerivAt_id' (0 : ℝ)).const_mul d).const_add b
  refine ⟨q ∘ T,fun t => A t • f (T t) + B t • g (T t),by simp [T],
    by simp [A,B,T],reparam q _ dq,?_,?_⟩
  · have dd := (da.smul (reparam f _ df)).add (db.smul (reparam g _ dg))
    simp only [Function.comp_apply,A,B,T,mul_zero,add_zero] at dd
    convert dd using 1 <;> try rfl
    rw [smul_add,smul_comm l a,smul_comm l b]
    abel
  have near : Tendsto T (𝓝 0) (𝓝 0) := by simpa [T] using dt.continuousAt.tendsto
  filter_upwards [near.eventually legal,da.continuousAt.eventually
    (lt_mem_nhds (show 0 < A 0 by simpa [A])),db.continuousAt.eventually
    (lt_mem_nhds (show 0 < B 0 by simpa [B]))] with t ht pa pb
  exact ht _ _ pa pb

end LeanSolid.RigidBody.Grasping
