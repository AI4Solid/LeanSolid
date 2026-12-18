module

public import LeanSolid.RigidBody.GraspingPieces
public import LeanSolid.RigidBody.GraspingAxisymmetric
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! Coulomb closure for piecewise regular objects, including radial
directions strictly between the normals of a reentrant dihedral edge. -/
@[expose] public section
noncomputable section
namespace LeanSolid.RigidBody.Grasping

open LeanSolid.Math Filter Set Metric
open scoped RealInnerProductSpace Topology

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "e₃" => EuclideanSpace.equiv (Fin 3) ℝ
variable {K : Set V} {A : V → V → Prop}

/-- Intermediate Cartesian normal which becomes a legal finger after
multiplication by a positive number at most one. This permits keeping
the friction coefficient fixed when replacing a unit radial direction
by a convex combination at a reentrant edge. -/
def ShortRay (A : V → V → Prop) (x n : Vector 3) : Prop :=
  ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧ A ((e₃).symm x) (a • (e₃).symm n)

theorem shortRay_actual {x n : V} (h : A x n) : ShortRay A (e₃ x) (e₃ n) :=
  ⟨1,one_pos,le_rfl,by simpa using h⟩

theorem shortRay_radial {c : V} {r : ℝ} (hr : 0 < r) (hb : closedBall c r ⊆ K)
    (h : ∀ p ∈ frontier K, BoundaryPiece K A p) (p : BallBoundaryContact K c r) :
    ShortRay A (e₃ p.val) (ballContactInward p) := by
  let F := fun x n => A x n ∧ ‖n‖ ≤ 1
  have hm : BoundaryPiece K F p.val := by
    rcases h _ p.property.1 with ⟨J,hJ,he,n,f,hf,hw,hs⟩ |
      ⟨n,m,f,g,hn,hm,ho,hd,hg,hs,ha⟩
    · exact Or.inl ⟨J,hJ,he,n,f,fun i =>
        ⟨(hf i).1,(hf i).2.1,(hf i).2.2,(hf i).1.le⟩,hw,hs⟩
    · refine Or.inr ⟨n,m,f,g,hn,hm,ho,hd,hg,hs,fun a b h₁ h₂ he =>
        ⟨ha a b h₁ h₂ he, (norm_add_le _ _).trans ?_⟩⟩
      simp [norm_smul,hn,hm,abs_of_nonneg h₁,abs_of_nonneg h₂,he]
  have hd : ‖c - p.val‖ = r := by rw [← dist_eq_norm]; exact p.property.2
  obtain ⟨s,hs,ha,hl⟩ := exists_admissible_radial_ray_of_ball_local_models K F c p.val r
    hr hd hb hm.contact
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hs,hd] at hl
  refine ⟨s*r,mul_pos hs hr,hl,?_⟩
  simpa only [ballContactInward,ContinuousLinearEquiv.symm_apply_apply,smul_smul,
    mul_assoc,mul_inv_cancel₀ hr.ne',mul_one] using ha

theorem realize_short_grasp {J : Type} [Fintype J] {μ : ℝ} (hμ : 0 < μ)
    (origin : Vector 3) (point normal : J → Vector 3)
    (hs : ∀ j, ShortRay A (point j) (normal j))
    (hg : IsSpatialCoulombClosure origin point normal μ) :
    ∃ f : J → FingerIndex A, IsSpatialCoulombClosure origin
      (fun j => e₃ (f j).val.1) (fun j => e₃ (f j).val.2) μ := by
  choose s hp hl hf using hs
  refine ⟨fun j => ⟨(_, _),hf j⟩,?_⟩
  simpa only [map_smul,ContinuousLinearEquiv.apply_symm_apply] using
    IsSpatialCoulombClosure.rescale_normals origin point normal s hp
      (fun j => mul_le_of_le_one_right hμ.le (hl j)) hg


theorem rotation_short_grasp (hc : IsCompact K) (hi : (interior K).Nonempty)
    (h : ∀ p ∈ frontier K, BoundaryPiece K A p)
    {o a : Vector 3} {r μ : ℝ} (hr : 0 < r) (ha : a ≠ 0)
    (hp : ShortRay A (o - r • a) a) (hq : ShortRay A (o + r • a) (-a))
    (hs : ∀ x t, (e₃).symm (rotationOrbit o a x t) ∈ K ↔ (e₃).symm x ∈ K)
    (hμ : 0 < μ) :
    ∃ f : Fin 3 → FingerIndex A, IsSpatialCoulombClosure o
      (fun j => e₃ (f j).val.1) (fun j => e₃ (f j).val.2) μ := by
  let e := e₃
  let B := e.symm ⁻¹' K
  have hb : (interior B).Nonempty := by
    obtain ⟨x,hx⟩ := hi
    refine ⟨e x,?_⟩
    change e x ∈ interior (e.symm.toHomeomorph ⁻¹' K)
    rw [← e.symm.toHomeomorph.preimage_interior]
    change e.symm (e x) ∈ interior K
    simpa using hx
  have hd (n : V) (v : Vector 3) : innerSL ℝ n (e.symm v) = e n ⬝ᵥ v := by
    simp [e,PiLp.inner_apply,dotProduct,mul_comm]
  have hm (f : V → ℝ) (n : V) (x : Vector 3)
      (hf : HasFDerivAt f (innerSL ℝ n) (e.symm x)) :
      HasFDerivAt (f ∘ e.symm) ((innerSL ℝ n).comp e.symm.toContinuousLinearMap) x :=
    hf.comp x e.symm.hasFDerivAt
  suffices ∃ point inward : Fin 3 → Vector 3, point 2 ∈ frontier B ∧
      (∀ i, ShortRay A (point i) (inward i)) ∧ IsSpatialCoulombClosure o point inward μ by
    obtain ⟨p,n,_,hf,hg⟩ := this
    exact realize_short_grasp hμ o p n hf hg
  refine exists_three_contact_coulombClosure_of_rotation_local_models B (ShortRay A) o a r
    (e.symm.toHomeomorph.isCompact_preimage.mpr hc) hb hr ha hp hq
    (fun x hx t => (hs x t).mpr hx) ?_ hμ
  intro x hx _
  change x ∈ frontier (e.symm.toHomeomorph ⁻¹' K) at hx
  rw [← e.symm.toHomeomorph.preimage_frontier] at hx
  have ray (n : V) (hn : A (e.symm x) n) : ShortRay A x (e n) := by
    simpa only [e,ContinuousLinearEquiv.apply_symm_apply] using shortRay_actual hn
  have ht : Tendsto e.symm (𝓝 x) (𝓝 (e.symm x)) := e.symm.continuous.tendsto x
  rcases h (e.symm x) hx with ⟨J,_,⟨i⟩,n,f,hf,_,he⟩ |
    ⟨n,m,f,g,hn,hg,ho,hf,hg',he,hcomb⟩
  · refine Or.inl ⟨e (n i),_,_,ray _ (hf i).2.2,hm _ _ _ (hf i).2.1,hd _,?_⟩
    filter_upwards [(ht.eventually he).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with y hy hyB
    exact hy.mp hyB i
  · obtain ⟨w,hw,hw'⟩ := exists_common_inward_of_unit_normals n m hn hg ho
    refine Or.inr ⟨e n,e m,_,_,_,_,?_,hm _ _ _ hf,hm _ _ _ hg',hd _,hd _,?_,e w,?_⟩
    · intro s h₁ h₂
      simpa only [map_add,map_smul] using ray _ (hcomb s (1-s) h₁ (sub_nonneg.mpr h₂)
        (by ring))
    · filter_upwards [(ht.eventually he).filter_mono nhdsWithin_le_nhds,
        self_mem_nhdsWithin] with y hy hyB
      exact hy.mp hyB
    · rw [← hd,← hd,e.symm_apply_apply]
      exact ⟨hw,hw'⟩

/-- Theorem 5. The maximum ball either gives a nonparallel balanced
grasp, or gives a diameter whose axis selects the last contacts. -/
theorem spatial_four_of_pieces (hc : IsCompact K) (hi : (interior K).Nonempty)
    (h : ∀ p ∈ frontier K, BoundaryPiece K A p) {μ : ℝ} (hμ : 0 < μ) :
    ∃ (o : Vector 3) (J : Type) (_ : Fintype J) (f : J → FingerIndex A),
      Fintype.card J ≤ 4 ∧ IsSpatialCoulombClosure o
        (fun j => e₃ (f j).val.1) (fun j => e₃ (f j).val.2) μ := by
  obtain ⟨c,hr,hb,hcases⟩ :=
    exists_maximalBall_antipodal_pair_or_spatialCoulombClosure K hc hi hc.ne_univ hμ
  let o := e₃ c
  let r := infDist c (frontier K)
  have ray := shortRay_radial hr hb h
  rcases hcases with ⟨p,q,ha,ho,hp,hq⟩ | ⟨J,hJ,u,hn,hg⟩
  · let a := ballContactInward p
    have hp' : e₃ p.val = o - r • a := by rw [sub_eq_add_neg,add_comm]; exact sub_eq_iff_eq_add.mp hp
    have hq' : e₃ q.val = o + r • a := by rw [add_comm]; exact sub_eq_iff_eq_add.mp hq
    by_cases hs : ∀ x t, (e₃).symm (rotationOrbit o a x t) ∈ K ↔ (e₃).symm x ∈ K
    · have h₁ := ray p
      have h₂ := ray q
      rw [hp'] at h₁
      rw [hq',ho] at h₂
      obtain ⟨f,hf⟩ := rotation_short_grasp hc hi h hr ha h₁ h₂ hs hμ
      exact ⟨o,Fin 3,inferInstance,f,by simp,hf⟩
    · obtain ⟨⟨i,hpos⟩,⟨j,hneg⟩⟩ :=
        exists_opposite_axial_moments_of_inner_faces_not_axisymmetric K hc.isClosed
          _ _ o a ha (inner_faces_of_pieces h) hs
      let x := ![e₃ p.val,e₃ q.val,e₃ i.val.1,e₃ j.val.1]
      let n := ![a,ballContactInward q,e₃ i.val.2,e₃ j.val.2]
      have hsv : ∀ l, ShortRay A (x l) (n l) := by
        intro l
        fin_cases l
        · exact ray p
        · exact ray q
        · exact shortRay_actual i.property
        · exact shortRay_actual j.property
      obtain ⟨f,hf⟩ := realize_short_grasp hμ o x n hsv
        (spatialCoulombClosure_of_antipodal_pair_and_opposite_axial_moments
          o x n r hr ha ho hp hq hpos hneg hμ)
      exact ⟨o,Fin 4,inferInstance,f,by simp,hf⟩
  · obtain ⟨f,hf⟩ := realize_short_grasp hμ o _ _ (fun j => ray (u j)) hg
    exact ⟨o,J,hJ,f,hn,hf⟩

end LeanSolid.RigidBody.Grasping
