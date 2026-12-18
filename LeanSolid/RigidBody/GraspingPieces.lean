module

public import LeanSolid.RigidBody.GraspingInvariance
public import LeanSolid.RigidBody.GraspingInscribedBall
import Mathlib.Tactic.Linarith

/-! Inward defining patches for the finger rules of Markenscoff, Ni and
Papadimitriou (1990), pp. 63 and 68. -/
@[expose] public section
noncomputable section
namespace LeanSolid.RigidBody.Grasping

open LeanSolid.Math Filter Set Metric
open scoped RealInnerProductSpace Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {B : Set E} {F : E → E → Prop} {p : E}

/-- A local boundary description using inward signed defining functions.
Coordinates are Euclidean. The gradient is normalized at the base point
only. Intersections include smooth faces (one index) and convex edges
(two incident faces), also allowing regular finite corners. Unions encode
reentrant edges. F contains the permitted fingers, including the full
segment of normals only in the reentrant case. -/
def BoundaryPiece (B : Set E) (F : E → E → Prop) (p : E) : Prop :=
  (∃ (J : Type) (_ : Fintype J) (_ : Nonempty J) (n : J → E) (f : J → E → ℝ),
    (∀ i, ‖n i‖ = 1 ∧ HasFDerivAt (f i) (innerSL ℝ (n i)) p ∧ F p (n i)) ∧
    (∃ w, ∀ i, 0 < ⟪n i,w⟫) ∧
    (∀ᶠ x in 𝓝 p, x ∈ B ↔ ∀ i, f i p ≤ f i x)) ∨
  (∃ (n m : E) (f g : E → ℝ), ‖n‖ = 1 ∧ ‖m‖ = 1 ∧ n ≠ -m ∧
    HasFDerivAt f (innerSL ℝ n) p ∧ HasFDerivAt g (innerSL ℝ m) p ∧
    (∀ᶠ x in 𝓝 p, x ∈ B ↔ f p ≤ f x ∨ g p ≤ g x) ∧
    ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 → F p (a • n + b • m))

theorem smooth_boundaryPiece {n : E} {f : E → ℝ} (hn : ‖n‖ = 1)
    (hd : HasFDerivAt f (innerSL ℝ n) p)
    (hs : ∀ᶠ x in 𝓝 p, x ∈ B ↔ f p ≤ f x) (h : F p n) : BoundaryPiece B F p := by
  refine Or.inl ⟨Unit,inferInstance,inferInstance,fun _ => n,fun _ => f,
    fun _ => ⟨hn,hd,h⟩,⟨n,fun _ => by simp [hn]⟩,?_⟩
  simpa using hs

theorem convex_boundaryPiece {n m : E} {f g : E → ℝ} (hn : ‖n‖ = 1) (hm : ‖m‖ = 1)
    (hne : n ≠ -m) (hd : HasFDerivAt f (innerSL ℝ n) p)
    (he : HasFDerivAt g (innerSL ℝ m) p)
    (hs : ∀ᶠ x in 𝓝 p, x ∈ B ↔ f p ≤ f x ∧ g p ≤ g x)
    (h : F p n) (k : F p m) : BoundaryPiece B F p := by
  obtain ⟨w,h₁,h₂⟩ := exists_common_inward_of_unit_normals n m hn hm hne
  refine Or.inl ⟨Bool,inferInstance,inferInstance,fun b => if b then m else n,
    fun b => if b then g else f,?_,⟨w,?_⟩,?_⟩
  · rintro (_|_) <;> simp [hn,hm,hd,he,h,k]
  · rintro (_|_) <;> simp [h₁,h₂]
  · simpa [Bool.forall_bool] using hs

theorem BoundaryPiece.contact (h : BoundaryPiece B F p) : HasLocalContactModel B F p := by
  rcases h with ⟨J,_,⟨i⟩,n,f,hf,_,hs⟩ | ⟨n,m,f,g,hn,hm,ho,hd,he,hs,ha⟩
  · refine Or.inl ⟨n i,f i,1,(hf i).2.2,(hf i).1,one_pos,by simpa using (hf i).2.1,?_⟩
    filter_upwards [hs.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with x hx hb
    exact (hx.mp hb) i
  · refine Or.inr ⟨n,m,f,g,1,1,hn,hm,ho,one_pos,one_pos,by simpa using hd,
      by simpa using he,?_,ha⟩
    filter_upwards [hs.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with x hx hb
    exact hx.mp hb

/-- From the object boundary to the planar frictional upper bound.
All selected points are distinct. -/
theorem planar_three_of_pieces
    {B : Set (EuclideanSpace ℝ (Fin 2))}
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → Prop}
    (hc : IsCompact B) (hi : (interior B).Nonempty)
    (h : ∀ p ∈ frontier B, BoundaryPiece B F p) {μ : ℝ} (hμ : 0 < μ) :
    let e := EuclideanSpace.equiv (Fin 2) ℝ
    ∃ (center : EuclideanSpace ℝ (Fin 2)) (J : Type) (_ : Fintype J)
        (point : J ↪ EuclideanSpace ℝ (Fin 2)) (normal : J → EuclideanSpace ℝ (Fin 2)),
      Fintype.card J ≤ 3 ∧ (∀ j, F (point j) (normal j)) ∧
      IsPlanarCoulombClosure (e center) (fun j => e (point j)) (fun j => e (normal j)) μ :=
  exists_planarCoulombClosure_card_le_three_of_local_contact_models B F hc hi
    hc.ne_univ
    (fun p hp => (h p hp).contact) hμ

/-- Physical contact with its application point and inward normal in the
original Cartesian coordinates. -/
abbrev FingerIndex (F : E → E → Prop) := {z : E × E // F z.1 z.2}

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "e₃" => EuclideanSpace.equiv (Fin 3) ℝ

variable {K : Set V} {A : V → V → Prop}

theorem inner_faces_of_pieces (h : ∀ p ∈ frontier K, BoundaryPiece K A p) :
    HasInnerContactFaces K (fun i : FingerIndex A => e₃ i.val.1)
      (fun i => e₃ i.val.2) := by
  intro p hp
  have hdot (n v : V) : innerSL ℝ n v = e₃ n ⬝ᵥ e₃ v := by
    simp [PiLp.inner_apply,dotProduct,mul_comm]
  rcases h p hp with ⟨J,hJ,_,n,f,hf,⟨w,hw⟩,hs⟩ |
    ⟨n,m,f,g,hn,_,_,hd,_,hs,ha⟩
  · exact ⟨J,hJ,f,fun j => innerSL ℝ (n j),w,fun j => (hf j).2.1,
      hs.mono fun _ hx => hx.mpr,hw,fun j =>
        ⟨⟨(p,n j),(hf j).2.2⟩,rfl,1,one_pos,fun v => by rw [one_mul]; exact hdot _ _⟩⟩
  · have hf : A p n := by simpa using ha 1 0 zero_le_one le_rfl (by simp)
    refine ⟨Unit,inferInstance,fun _ => f,fun _ => innerSL ℝ n,n,fun _ => hd,
      hs.mono fun _ hx hu => hx.mpr (.inl (hu ())),fun _ => ?_,fun _ =>
        ⟨⟨(p,n),hf⟩,rfl,1,one_pos,fun v => by rw [one_mul]; exact hdot _ _⟩⟩
    simp [hn]

/-- Theorem 2 and Corollary 1. A separating twist yields an invariant
rotation, so excluding rotation axes suffices, including at concave edges. -/
theorem spatial_twelve_of_pieces (hc : IsCompact K) (hne : K.Nonempty)
    (h : ∀ p ∈ frontier K, BoundaryPiece K A p) (origin : Vector 3)
    (hNoSym : ∀ center axis : Vector 3, axis ≠ 0 →
      ¬ ∀ x t, (e₃).symm (rotationOrbit center axis x t) ∈ K ↔ (e₃).symm x ∈ K) :
    let W := fun i : FingerIndex A => spatialFinger origin (e₃ i.val.1) (e₃ i.val.2)
    IsPositiveSpanning W ∧ ∃ s : Finset (FingerIndex A), s.card ≤ 12 ∧
      IsFormClosure (fun i : s => W i) := by
  intro W
  have hs : IsPositiveSpanning W := by
    by_contra hn
    obtain ⟨c,a,ha,hr⟩ := exists_rotation_symmetry_of_inner_faces_not_positiveSpanning
      K hc hne origin _ _ (inner_faces_of_pieces h) hn
    exact hNoSym c a ha hr
  exact ⟨hs,exists_spatial_formClosure_card_le_twelve W hs⟩

end LeanSolid.RigidBody.Grasping
