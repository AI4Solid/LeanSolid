module

public import LeanSolid.RigidBody.GraspingSevenTilt
public import LeanSolid.RigidBody.GraspingFacePencil
import Mathlib.Tactic.FinCases

/-! A uniform replacement for the tetrahedron, prism and box
perturbations. The starting contacts need not be a simplex. -/
@[expose] public section
noncomputable section
namespace LeanSolid.RigidBody.Grasping

open LeanSolid.Math Filter Set Metric Module Submodule
open scoped Topology

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "e" => EuclideanSpace.equiv (Fin 3) ℝ

theorem span_of_positive {ι : Type*} {f : ι → Vector 3} (h : IsPositiveSpanning f) :
    span ℝ (range f) = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨s,a,_,he⟩ := h x
  rw [← he]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (subset_span (mem_range_self i))

def transverse {ι : Type*} (f : ι → Vector 3) : Set SpatialWrench :=
  {w | w.1 ∈ range f ∧ w.1 ⬝ᵥ w.2 = 0}

theorem transverse_spans {ι : Type*} {f : ι → Vector 3} (h : IsPositiveSpanning f) :
    IsPositiveSpanning (fun x : transverse f => x.val) := by
  by_contra hn
  obtain ⟨g,hg,hs⟩ := (not_positiveSpanning_iff_separator _).mp hn
  have hz (x : Vector 3) : g (x,0) ≤ 0 := by
    obtain ⟨s,a,ha,he⟩ := h x
    have hh : (x,0) = ∑ i ∈ s, a i • ((f i,0) : SpatialWrench) := by
      apply Prod.ext <;> simp [Prod.fst_sum,Prod.snd_sum,he]
    rw [hh,map_sum]
    exact Finset.sum_nonpos fun i hi => by
      rw [map_smul,smul_eq_mul]
      exact mul_nonpos_of_nonneg_of_nonpos (ha i hi)
        (hs ⟨(f i,0),mem_range_self _,dotProduct_zero _⟩)
  have h0 (x : Vector 3) : g (x,0) = 0 := le_antisymm (hz x) (by
    have he := hz (-x)
    rw [show (-x,(0 : Vector 3)) = -((x,0) : SpatialWrench) by simp,map_neg] at he
    exact neg_nonpos.mp he)
  have hcross (v x : Vector 3) : g (0,crossProduct v x) = 0 := by
    have hneg (y : Vector 3) (i : ι) : g (0,crossProduct y (f i)) ≤ 0 := by
      have hh := hs ⟨(f i,crossProduct y (f i)),mem_range_self _,dot_cross_self _ _⟩
      change g (f i,crossProduct y (f i)) ≤ 0 at hh
      rw [show (f i,crossProduct y (f i)) = ((f i,0) : SpatialWrench) +
        (0,crossProduct y (f i)) by simp,map_add,h0,zero_add] at hh
      exact hh
    obtain ⟨s,a,_,he⟩ := h x
    have hh (i : ι) : g (0,crossProduct v (f i)) = 0 := by
      apply le_antisymm (hneg _ _)
      have hh' := hneg (-v) i
      rw [map_neg,LinearMap.neg_apply,show ((0,-crossProduct v (f i)) : SpatialWrench) =
        -((0,crossProduct v (f i)) : SpatialWrench) by simp,map_neg] at hh'
      exact neg_nonpos.mp hh'
    have he' : ((0,crossProduct v x) : SpatialWrench) =
        ∑ i ∈ s, a i • ((0,crossProduct v (f i)) : SpatialWrench) := by
      apply Prod.ext
      · simp [Prod.fst_sum]
      · simp [Prod.snd_sum,← he,map_sum,map_smul]
    rw [he',map_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [map_smul,hh,smul_zero]
  apply hg
  apply ContinuousLinearMap.ext
  rintro ⟨x,y⟩
  let i : Vector 3 := ![1,0,0]
  let j : Vector 3 := ![0,1,0]
  have he : (x,y) = ((x,0) : SpatialWrench) + (0,crossProduct i ![0,y 2,-y 1]) +
      (0,crossProduct j ![0,0,y 0]) := by
    apply Prod.ext
    · simp
    · funext k
      fin_cases k <;> simp [i,j,cross_apply]
  rw [he,map_add,map_add,h0,hcross,hcross]
  simp

theorem seven_transverse {ι : Type*} {f : ι → Vector 3} (h : IsPositiveSpanning f)
    (hn : ∀ i, f i ≠ 0) :
    ∃ j : Fin 7 → ι, ∃ m : Fin 7 → Vector 3, (∀ k, f (j k) ⬝ᵥ m k = 0) ∧
      IsFormClosure (fun k => (f (j k),m k)) := by
  have hp : PencilFamily (transverse f) (fun w => facePencil w.1) := by
    apply surface_pencil
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    change x ∈ range f at hx
    obtain ⟨i,rfl⟩ := hx
    refine ⟨hn i,hy,fun z hz => Eventually.of_forall fun t => ⟨mem_range_self _,?_⟩⟩
    change f i ⬝ᵥ y = 0 at hy
    change f i ⬝ᵥ z = 0 at hz
    change f i ⬝ᵥ (y + t • z) = 0
    rw [dotProduct_add,dotProduct_smul,hy,hz,smul_zero,add_zero]
  obtain ⟨w,hw,hg⟩ := seven_of_pencils (by simp [SpatialWrench,Module.finrank_prod,
    LeanSolid.Math.Vector]) hp (transverse_spans h)
  choose j hj using fun k => (hw k).1
  exact ⟨j,fun k => (w k).2,fun k => by rw [hj]; exact (hw k).2,by simpa only [hj] using hg⟩

/-- Isolated force directions may be redundant. In particular neither a
simplex assumption nor a condition on the second fundamental forms occurs. -/
theorem isolated_sphere_seven {ι : Type*} {K : Set V} {c : V}
    (D : GraspAtlas K) (hc : IsClosed K) (b : ι → V)
    (hb : ∀ i, IsolatedTouch K c (b i))
    (hs : IsPositiveSpanning (fun i => e (c - b i))) :
    ∃ p n : Fin 7 → V, (∀ j, p j ∈ frontier K ∧ atlasFinger D (p j) (n j)) ∧
      IsFormClosure (fun j => spatialFinger (e c) (e (p j)) (e (n j))) := by
  obtain ⟨j,m,hm,hg⟩ := seven_transverse hs (fun i => by
    rw [map_ne_zero_iff _ (e).injective,sub_ne_zero]
    exact dist_pos.mp (hb i).2.1)
  apply realize_tilts hc (fun x hx => (atlas_incident D x hx).piece.contact)
    (b ∘ j) (fun i => hb (j i)) m _ hg
  intro i
  rw [Function.comp_apply,← neg_sub c,map_neg,neg_dotProduct,hm,neg_zero]

end LeanSolid.RigidBody.Grasping
