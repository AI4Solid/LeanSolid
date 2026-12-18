module

public import LeanSolid.RigidBody.GraspingSpatialPieces
public import LeanSolid.RigidBody.GraspingFrictionLowerBound
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The small-friction witnesses with explicit bodies and active faces. -/
@[expose] public section
noncomputable section
namespace LeanSolid.RigidBody.Grasping

open LeanSolid.Math Filter Set Metric
open scoped RealInnerProductSpace Topology

variable {d n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "e" => EuclideanSpace.equiv (Fin d) ℝ

/-- Intersection of inward unit halfspaces tangent to the unit ball.
The input vectors are Cartesian inward normals. -/
def unitFaceBody (N : Fin n → Vector d) : Set E :=
  {x | ∀ i, -1 ≤ ⟪(e).symm (N i), x⟫}

/-- At a convex corner exactly the incident face normals are available. -/
def unitFaceFinger (N : Fin n → Vector d) (x v : E) : Prop :=
  x ∈ unitFaceBody N ∧ ∃ i, v = (e).symm (N i) ∧ ⟪v,x⟫ = -1

theorem unitFace_closed (N : Fin n → Vector d) : IsClosed (unitFaceBody N) := by
  unfold unitFaceBody
  rw [ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_le continuous_const (continuous_const.inner continuous_id)

theorem unitFace_inside (N : Fin n → Vector d) :
    (0 : E) ∈ interior (unitFaceBody N) := by
  rw [mem_interior_iff_mem_nhds]
  change ∀ᶠ x in 𝓝 (0 : E), ∀ i, -1 ≤ ⟪(e).symm (N i),x⟫
  rw [eventually_all]
  intro i
  have hc : Continuous (fun x : E => ⟪(e).symm (N i),x⟫) := continuous_const.inner continuous_id
  exact hc.continuousAt.eventually (le_mem_nhds (by simp))

theorem unitFace_pieces (N : Fin n → Vector d) (hn : ∀ i, ‖(e).symm (N i)‖ = 1)
    (p : E) (hp : p ∈ frontier (unitFaceBody N)) :
    BoundaryPiece (unitFaceBody N) (unitFaceFinger N) p := by
  classical
  let v := fun i => (e).symm (N i)
  let J := {i : Fin n // ⟪v i,p⟫ = -1}
  have hb := (unitFace_closed N).frontier_subset hp
  have hlocal : ∀ᶠ x in 𝓝 p, x ∈ unitFaceBody N ↔ ∀ i : J, ⟪v i.val,p⟫ ≤ ⟪v i.val,x⟫ := by
    have hall : ∀ᶠ x in 𝓝 p, ∀ i : Fin n, ⟪v i,p⟫ ≠ -1 → -1 ≤ ⟪v i,x⟫ := by
      rw [eventually_all]
      intro i
      by_cases hi : ⟪v i,p⟫ = -1
      · exact Eventually.of_forall fun _ h => (h hi).elim
      have hc : Continuous (fun x : E => ⟪v i,x⟫) := continuous_const.inner continuous_id
      exact (hc.continuousAt.eventually (le_mem_nhds ((hb i).lt_of_ne (Ne.symm hi)))).mono
        fun _ h _ => h
    filter_upwards [hall] with x hx
    constructor
    · intro h i; rw [i.property]; exact h _
    · intro h i
      by_cases hi : ⟪v i,p⟫ = -1
      · exact hi.ge.trans (h ⟨i,hi⟩)
      exact hx i hi
  have hj : Nonempty J := by
    by_contra h
    apply hp.2
    rw [mem_interior_iff_mem_nhds]
    exact hlocal.mono fun _ hx => hx.mpr fun i => (h ⟨i⟩).elim
  refine Or.inl ⟨J,inferInstance,hj,fun j => v j.val,fun j => innerSL ℝ (v j.val),
    fun j => ⟨hn _,(innerSL ℝ (v j.val)).hasFDerivAt,hb,j.val,rfl,j.property⟩,
    ⟨-p,fun j => ?_⟩,hlocal⟩
  rw [inner_neg_right,j.property]; norm_num

theorem unitFace_compact (N : Fin n → Vector d)
    (hs : ∀ x : E, ∑ i, (1 + ⟪(e).symm (N i),x⟫) / (n:ℝ) = 1)
    (hr : ∀ x : E, ∑ i, ((1 + ⟪(e).symm (N i),x⟫) / (n:ℝ)) •
      ((d:ℝ) • (e).symm (N i)) = x) :
    IsCompact (unitFaceBody N) := by
  let S := range fun i => (d:ℝ) • (e).symm (N i)
  refine (isCompact_convexHull_of_isCompact S (finite_range _).isCompact).of_isClosed_subset
    (unitFace_closed N) ?_
  intro x hx
  have he := (convex_convexHull ℝ S).sum_mem
    (fun i _ => div_nonneg (show 0 ≤ 1 + ⟪(e).symm (N i),x⟫ from
      neg_le_iff_add_nonneg'.mp (hx i)) (Nat.cast_nonneg n)) (hs x)
    (fun i _ => subset_convexHull ℝ S (show (d:ℝ) • (e).symm (N i) ∈ S from ⟨i,rfl⟩))
  rwa [hr x] at he

theorem triangle_compact : IsCompact (unitFaceBody equilateralInwardNormal) := by
  apply unitFace_compact
  · intro x
    simp [equilateralInwardNormal,PiLp.inner_apply,Fin.sum_univ_two,Fin.sum_univ_three]
    ring
  · intro x
    ext i
    fin_cases i <;>
      simp [equilateralInwardNormal,PiLp.inner_apply,Fin.sum_univ_two,Fin.sum_univ_three] <;>
      ring_nf
    rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]; ring

theorem tetrahedron_compact : IsCompact (unitFaceBody tetrahedralInwardNormal) := by
  apply unitFace_compact
  · intro x
    simp [tetrahedralInwardNormal,PiLp.inner_apply,Fin.sum_univ_three,Fin.sum_univ_four]
    ring
  · intro x
    ext i
    fin_cases i <;>
      simp [tetrahedralInwardNormal,PiLp.inner_apply,Fin.sum_univ_three,Fin.sum_univ_four] <;>
      ring_nf
    all_goals rw [inv_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]; ring

theorem triangle_pieces :
    ∀ p ∈ frontier (unitFaceBody equilateralInwardNormal),
      BoundaryPiece (unitFaceBody equilateralInwardNormal) (unitFaceFinger equilateralInwardNormal) p := by
  apply unitFace_pieces
  intro i
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [EuclideanSpace.real_norm_sq_eq]
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  fin_cases i <;> simp [equilateralInwardNormal,Fin.sum_univ_two] <;> nlinarith

theorem tetrahedron_pieces :
    ∀ p ∈ frontier (unitFaceBody tetrahedralInwardNormal),
      BoundaryPiece (unitFaceBody tetrahedralInwardNormal) (unitFaceFinger tetrahedralInwardNormal) p := by
  apply unitFace_pieces
  intro i
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [EuclideanSpace.real_norm_sq_eq]
  fin_cases i <;> norm_num [tetrahedralInwardNormal,Fin.sum_univ_three,inv_pow,
    Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]

theorem active_normal (N : Fin n → Vector d) (f : FingerIndex (unitFaceFinger N)) :
    ∃ i, e f.val.2 = N i := by
  obtain ⟨i,hi,_⟩ := f.property.2
  exact ⟨i,by rw [hi,ContinuousLinearEquiv.apply_symm_apply]⟩

/-- Sharp worst case at small positive friction. The theorem uses actual
incident-face contacts on the triangle, including its vertices. -/
theorem triangle_sharp {μ : ℝ} (hμ : 0 < μ) (hl : μ ≤ 1 / Real.sqrt 3) :
    let coord := EuclideanSpace.equiv (Fin 2) ℝ
    let A := unitFaceFinger equilateralInwardNormal
    ∃ (o : Vector 2) (J : Type) (_ : Fintype J) (f : J → FingerIndex A),
      Fintype.card J = 3 ∧ IsPlanarCoulombClosure o
        (fun j => coord (f j).val.1) (fun j => coord (f j).val.2) μ := by
  obtain ⟨o,J,hJ,p,v,hcard,hf,hg⟩ := planar_three_of_pieces triangle_compact
    ⟨_,unitFace_inside _⟩ triangle_pieces hμ
  let g := fun j => (⟨(p j,v j),hf j⟩ : FingerIndex (unitFaceFinger equilateralInwardNormal))
  refine ⟨_,J,hJ,g,?_,hg⟩
  choose face he using fun j => active_normal _ (g j)
  exact le_antisymm hcard (le_of_not_gt fun h =>
    not_planarCoulombClosure_of_fewer_than_three_equilateral_contacts _ _ _ face he h hl hg)

theorem tetrahedron_sharp {μ : ℝ} (hμ : 0 < μ) (hl : μ ≤ 1 / Real.sqrt 8) :
    let coord := EuclideanSpace.equiv (Fin 3) ℝ
    let A := unitFaceFinger tetrahedralInwardNormal
    ∃ (o : Vector 3) (J : Type) (_ : Fintype J) (f : J → FingerIndex A),
      Fintype.card J = 4 ∧ IsSpatialCoulombClosure o
        (fun j => coord (f j).val.1) (fun j => coord (f j).val.2) μ := by
  obtain ⟨o,J,hJ,g,hcard,hg⟩ := spatial_four_of_pieces tetrahedron_compact
    ⟨_,unitFace_inside _⟩ tetrahedron_pieces hμ
  refine ⟨o,J,hJ,g,?_,hg⟩
  choose face he using fun j => active_normal _ (g j)
  exact le_antisymm hcard (le_of_not_gt fun h =>
    not_spatialCoulombClosure_of_fewer_than_four_tetrahedral_contacts _ _ _ face he h hl hg)

/-- Any legal fingers on the triangle require three contacts in the
small-friction regime. Repeated faces are allowed. -/
theorem triangle_required {ι : Type*} [Fintype ι] (o : Vector 2)
    (f : ι → FingerIndex (unitFaceFinger equilateralInwardNormal))
    {μ : ℝ} (hl : μ ≤ 1 / Real.sqrt 3)
    (h : let coord := EuclideanSpace.equiv (Fin 2) ℝ
         IsPlanarCoulombClosure o (fun j => coord (f j).val.1) (fun j => coord (f j).val.2) μ) :
    3 ≤ Fintype.card ι := by
  choose face he using fun j => active_normal _ (f j)
  exact le_of_not_gt fun hlt =>
    not_planarCoulombClosure_of_fewer_than_three_equilateral_contacts _ _ _ face he hlt hl h

/-- Spatial counterpart for the regular tetrahedron. -/
theorem tetrahedron_required {ι : Type*} [Fintype ι] (o : Vector 3)
    (f : ι → FingerIndex (unitFaceFinger tetrahedralInwardNormal))
    {μ : ℝ} (hl : μ ≤ 1 / Real.sqrt 8)
    (h : let coord := EuclideanSpace.equiv (Fin 3) ℝ
         IsSpatialCoulombClosure o (fun j => coord (f j).val.1) (fun j => coord (f j).val.2) μ) :
    4 ≤ Fintype.card ι := by
  choose face he using fun j => active_normal _ (f j)
  exact le_of_not_gt fun hlt =>
    not_spatialCoulombClosure_of_fewer_than_four_tetrahedral_contacts _ _ _ face he hlt hl h

/-- The lower-bound witnesses have connected boundaries and are closures
of their interiors, as required by the paper's object definition. -/
theorem unitFace_geometry (N : Fin n → Vector d) (hd : 1 < d)
    (hc : IsCompact (unitFaceBody N)) :
    IsConnected (frontier (unitFaceBody N)) ∧
    closure (interior (unitFaceBody N)) = unitFaceBody N := by
  have hv : Convex ℝ (unitFaceBody N) := by
    unfold unitFaceBody
    rw [ofPred_forall]
    exact convex_iInter fun i =>
      convex_halfSpace_ge (innerSL ℝ ((e).symm (N i))).isLinear (-1)
  have hi : (interior (unitFaceBody N)).Nonempty := ⟨_,unitFace_inside N⟩
  refine ⟨?_,(hv.closure_interior_eq_closure_of_nonempty_interior hi).trans hc.isClosed.closure_eq⟩
  obtain ⟨g,_,_,hg⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall hv hi hc.isBounded
  have hr : 1 < Module.finrank ℝ E := by simpa using hd
  have hs := isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank hr) (0 : E) zero_le_one
  rw [← hg] at hs
  simpa using hs.image g.symm g.symm.continuous.continuousOn

end LeanSolid.RigidBody.Grasping
