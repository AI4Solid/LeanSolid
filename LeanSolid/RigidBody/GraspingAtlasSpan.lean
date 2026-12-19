module

public import LeanSolid.RigidBody.GraspingWeak
public import LeanSolid.RigidBody.GraspingInvariance

/-! Spanning of all legal rays from absence of rotational symmetry. -/
@[expose] public section
noncomputable section
namespace LeanSolid.RigidBody.Grasping

open LeanSolid.Math Filter Set Module Submodule
open scoped Topology RealInnerProductSpace
local notation "V" => Vector 3
local notation "W" => SpatialWrench
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "e" => EuclideanSpace.equiv (Fin 3) ℝ


variable {K : Set E} {p : E}

theorem GraspPatch.inner_family (P : GraspPatch K p) :
    ∃ (J : Type) (_ : Fintype J) (f : J → GraspFace p) (v : E),
      (∀ j, P.allows (f j).unit) ∧ (∀ j, 0 < ⟪(f j).gradient,v⟫) ∧
      ∀ᶠ y in 𝓝 p, (∀ j, (f j).level p ≤ (f j).level y) → y ∈ K := by
  have pos (f : GraspFace p) (v : E) (hv : 0 < ⟪f.unit,v⟫) :
      0 < ⟪f.gradient,v⟫ := by
    rw [GraspFace.unit,real_inner_smul_left] at hv
    exact pos_of_mul_pos_right hv (inv_nonneg.mpr (norm_nonneg _))
  have self (f : GraspFace p) : 0 < ⟪f.gradient,f.gradient⟫ := by
    rw [real_inner_self_eq_norm_sq]
    exact pow_pos (norm_pos_iff.mpr f.nonzero) _
  cases P with
  | smooth f shape =>
    refine ⟨Unit,inferInstance,fun _ => f,f.gradient,fun _ => rfl,fun _ => self f,?_⟩
    exact shape.mono fun _ hy h => hy.mpr (h ())
  | convex f g angle shape =>
    obtain ⟨v,hf,hg⟩ := exists_common_inward_of_unit_normals _ _ f.length g.length angle
    refine ⟨Bool,inferInstance,fun b => if b then f else g,v,?_,?_,?_⟩
    · rintro (_|_)
      · exact Or.inr rfl
      exact Or.inl rfl
    · rintro (_|_)
      · exact pos g v hg
      exact pos f v hf
    exact shape.mono fun _ hy h => hy.mpr ⟨h true,h false⟩
  | concave f g _ shape =>
    refine ⟨Unit,inferInstance,fun _ => f,f.gradient,?_,fun _ => self f,?_⟩
    · intro _
      exact ⟨1,0,zero_le_one,le_rfl,add_zero _,by simp⟩
    exact shape.mono fun _ hy h => hy.mpr (Or.inl (h ()))
  | corner J ft _ f inside shape =>
    obtain ⟨v,hv⟩ := inside
    exact ⟨J,ft,f,v,fun i => ⟨i,rfl⟩,hv,shape.mono fun _ hy => hy.mpr⟩

theorem atlas_inner_faces (D : GraspAtlas K) :
    HasInnerContactFaces K (fun i : FingerIndex (atlasFinger D) => e i.val.1)
      (fun i => e i.val.2) := by
  intro p hp
  obtain ⟨J,ft,f,v,ok,pos,shape⟩ := (D p hp).inner_family
  refine ⟨J,ft,fun i => (f i).level,fun i => innerSL ℝ (f i).gradient,v,
    fun i => (f i).differential,shape,pos,?_⟩
  intro i
  refine ⟨⟨(p,(f i).unit),hp,ok i⟩,rfl,‖(f i).gradient‖,norm_pos_iff.mpr (f i).nonzero,?_⟩
  intro u
  have eq (n : E) : innerSL ℝ n u = e n ⬝ᵥ e u := by
    simp [PiLp.inner_apply,dotProduct,mul_comm]
  change _ = ‖(f i).gradient‖ * (e (f i).unit ⬝ᵥ e u)
  rw [← eq,GraspFace.unit,map_smul,smul_apply,smul_eq_mul,
    mul_inv_cancel_left₀ (norm_ne_zero_iff.mpr (f i).nonzero)]

theorem atlas_rays_span (D : GraspAtlas K) (hc : IsCompact K) (hne : K.Nonempty)
    (noaxis : ¬ ∃ center axis : V, axis ≠ 0 ∧
      ∀ x t, (e).symm (rotationOrbit center axis x t) ∈ K ↔ (e).symm x ∈ K) :
    IsPositiveSpanning (fun x : contactRays K (atlasFinger D) => x.val) := by
  by_contra bad
  obtain ⟨f,nz,neg⟩ := (not_positiveSpanning_iff_separator _).mp bad
  apply noaxis
  apply exists_rotation_symmetry_of_inner_faces_not_positiveSpanning K hc hne 0 _ _
    (atlas_inner_faces D)
  apply (not_positiveSpanning_iff_separator _).mpr
  refine ⟨f,nz,?_⟩
  intro i
  have h := i.property
  obtain ⟨hp,_⟩ := h
  exact neg ⟨_,i.val.1,i.val.2,hp,⟨1,one_pos,by rw [one_smul]; exact i.property⟩,rfl⟩

theorem seven_of_four_symmetric_rates (D : GraspAtlas K) (hc : IsCompact K)
    (noaxis : ¬ ∃ center axis : V, axis ≠ 0 ∧
      ∀ x t, (e).symm (rotationOrbit center axis x t) ∈ K ↔ (e).symm x ∈ K)
    (hs : ∀ x ∈ contactRays K (atlasFinger D), SymmetricRay (contactRays K (atlasFinger D)) x)
    {c : E} (b : Fin 4 → E) (inj : Function.Injective b)
    (hi : ∀ i, IsolatedTouch K c (b i)) (same : ∀ i j, dist c (b i) = dist c (b j))
    (weak : ¬ ∃ d : E, ∀ i, ⟪d,b i - c⟫ < 0) :
    ∃ q n : Fin 7 → E, (∀ j, q j ∈ frontier K ∧ atlasFinger D (q j) (n j)) ∧
      IsFormClosure (fun j => spatialFinger 0 (e (q j)) (e (n j))) := by
  have ne : K.Nonempty := ⟨b 0,hc.isClosed.frontier_subset (hi 0).1⟩
  exact seven_of_four_weak hc.isClosed (fun x hx => (atlas_incident D x hx).piece.contact)
    hs (atlas_rays_span D hc ne noaxis) b inj hi same weak


/-- Nonsmooth rays outside the four specified contacts need only be limits of
the regular family. No differentiable motion is required at those rays. -/
theorem seven_of_four_dense_rates (D : GraspAtlas K) (hc : IsCompact K)
    (noaxis : ¬ ∃ center axis : V, axis ≠ 0 ∧
      ∀ x t, (e).symm (rotationOrbit center axis x t) ∈ K ↔ (e).symm x ∈ K)
    (rates : DenseRates (contactRays K (atlasFinger D)))
    {c : E} (b : Fin 4 → E) (inj : Function.Injective b)
    (hi : ∀ i, IsolatedTouch K c (b i)) (same : ∀ i j, dist c (b i) = dist c (b j))
    (motion : ∀ i, SymmetricRay (contactRays K (atlasFinger D)) (ballRay c (b i)))
    (weak : ¬ ∃ d : E, ∀ i, ⟪d,b i - c⟫ < 0) :
    ∃ q n : Fin 7 → E, (∀ j, q j ∈ frontier K ∧ atlasFinger D (q j) (n j)) ∧
      IsFormClosure (fun j => spatialFinger 0 (e (q j)) (e (n j))) := by
  have ne : K.Nonempty := ⟨b 0,hc.isClosed.frontier_subset (hi 0).1⟩
  exact seven_of_four_dense hc.isClosed (fun x hx => (atlas_incident D x hx).piece.contact)
    rates (atlas_rays_span D hc ne noaxis) b inj hi same motion weak

end LeanSolid.RigidBody.Grasping
