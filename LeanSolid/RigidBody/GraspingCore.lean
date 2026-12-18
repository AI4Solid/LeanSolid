module

public import LeanSolid.RigidBody.GraspingAtlas
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Public results for the general four- and twelve-finger bounds and
the two sharp worst-case Coulomb bounds of Markenscoff, Ni and
Papadimitriou, The Geometry of Grasping, IJRR 9(1), 1990.
The conditional seven-finger upper bound is a separate question. -/
@[expose] public section
noncomputable section
namespace LeanSolid.RigidBody.Grasping

open LeanSolid.Math Filter Set Metric
open scoped RealInnerProductSpace Topology

local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "e₂" => EuclideanSpace.equiv (Fin 2) ℝ
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
local notation "e₃" => EuclideanSpace.equiv (Fin 3) ℝ

/-- A regular parametrization between finitely many joints. The last
inequality fixes the traversal orientation relative to each smooth
defining function. The tangent and the inward gradient form a positive
frame. Neither the contact positions nor the wrench directions are given. -/
structure PiecewiseOutline {K : Set E₂} (D : GraspAtlas K) where
  p : ℝ → E₂
  v : ℝ → E₂
  joints : Finset ℝ
  closed : p 0 = p 1
  continuous : ContinuousOn p (Icc 0 1)
  covers : p '' Icc 0 1 = frontier K
  regular : ∀ t ∈ Ioo (0:ℝ) 1, t ∉ joints →
    HasDerivAt p (v t) t ∧ ContinuousAt v t ∧ v t ≠ 0
  oriented : ∀ t ∈ Ioo (0:ℝ) 1, t ∉ joints → ∀ hp : p t ∈ frontier K,
    ∃ (f : GraspFace (p t)) (hs : ∀ᶠ x in 𝓝 (p t), x ∈ K ↔ f.level (p t) ≤ f.level x),
      D (p t) hp = GraspPatch.smooth f hs ∧
        0 < v t 0 * f.gradient 1 - v t 1 * f.gradient 0

private theorem unit_left_eq {v n : E₂} (hv : v ≠ 0) (hn : ‖n‖ = 1)
    (ho : ⟪n,v⟫ = 0) (hp : 0 < v 0 * n 1 - v 1 * n 0) :
    (e₂).symm (leftNormal (e₂ v)) = n := by
  have hsq := EuclideanSpace.real_norm_sq_eq n
  rw [hn,Fin.sum_univ_two] at hsq
  have hsum : n 0 ^ 2 + n 1 ^ 2 = 1 := by simpa using hsq.symm
  have hdot : v 0*n 0 + v 1*n 1 = 0 := by simpa [PiLp.inner_apply,Fin.sum_univ_two] using ho
  have hspeed : 0 < outlineSpeed (e₂ v) := outlineSpeed_pos
    ((map_ne_zero_iff _ (e₂).injective).mpr hv)
  have he : outlineSpeed (e₂ v) = v 0*n 1-v 1*n 0 := by
    apply (sq_eq_sq₀ hspeed.le hp.le).mp
    unfold outlineSpeed
    rw [Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]
    change v 0^2 + v 1^2 = _
    linear_combination (v 0*n 0 + v 1*n 1)*hdot - (v 0^2 + v 1^2)*hsum
  apply (e₂).injective
  rw [ContinuousLinearEquiv.apply_symm_apply]
  funext i
  fin_cases i
  · change -v 1 / outlineSpeed (e₂ v) = n 0
    rw [div_eq_iff hspeed.ne',he]
    linear_combination -(n 1)*hdot + (v 1)*hsum
  · change v 0 / outlineSpeed (e₂ v) = n 1
    rw [div_eq_iff hspeed.ne',he]
    linear_combination (n 0)*hdot - (v 0)*hsum

variable {B : Set E₂} {D : GraspAtlas B}

theorem PiecewiseOutline.legal (T : PiecewiseOutline D) (hc : IsClosed B)
    {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (hj : t ∉ T.joints) :
    atlasFinger D (T.p t) ((e₂).symm (leftNormal (e₂ (T.v t)))) := by
  have hfront (s) (hs : s ∈ Icc (0:ℝ) 1) : T.p s ∈ frontier B := by
    rw [← T.covers]; exact ⟨s,hs,rfl⟩
  have hp := hfront t (Ioo_subset_Icc_self ht)
  obtain ⟨f,hs,he,ho⟩ := T.oriented t ht hj hp
  obtain ⟨hd,_,hv⟩ := T.regular t ht hj
  have hmin : IsLocalMin (f.level ∘ T.p) t := by
    filter_upwards [Icc_mem_nhds ht.1 ht.2,hd.continuousAt.eventually hs] with s h₁ h₂
    exact h₂.mp (hc.frontier_subset (hfront s h₁))
  have hn : ⟪f.gradient,T.v t⟫ = 0 :=
    hmin.hasDerivAt_eq_zero (f.differential.comp_hasDerivAt t hd)
  refine ⟨hp,?_⟩
  rw [he]
  apply unit_left_eq hv f.length
  · simp [GraspFace.unit,real_inner_smul_left,hn]
  · have h := mul_pos (inv_pos.mpr (norm_pos_iff.mpr f.nonzero)) ho
    simp only [GraspFace.unit,PiLp.smul_apply,smul_eq_mul]
    linarith

/-- Theorem 1. The four fingers are distinct admissible contacts, derived
from the curve and incident faces. A disk is explicitly excluded. -/
theorem planar_four_fingers (T : PiecewiseOutline D) (hc : IsCompact B)
    (hi : (interior B).Nonempty) (hnd : ∀ o r, 0 < r → B ≠ closedBall o r) :
    ∃ f : Fin 4 ↪ FingerIndex (atlasFinger D), (∀ i, (f i).val.1 ∈ frontier B) ∧
      IsFormClosure (fun i => planarFinger 0 (e₂ (f i).val.1) (e₂ (f i).val.2)) := by
  let U : OrientedOutline B (atlasFinger D) :=
    { p := (e₂) ∘ T.p
      v := (e₂) ∘ T.v
      joints := T.joints
      closed := congrArg (e₂) T.closed
      continuous := (e₂).continuous.comp_continuousOn T.continuous
      covers := by rw [Set.image_comp,T.covers]
      regular := fun t ht hj => by
        obtain ⟨hd,he,hv⟩ := T.regular t ht hj
        exact ⟨(e₂).hasFDerivAt.comp_hasDerivAt t hd,(e₂).continuous.continuousAt.comp he,
          (map_ne_zero_iff _ (e₂).injective).mpr hv⟩
      finger := fun t ht hj => by
        simpa only [Function.comp_apply,ContinuousLinearEquiv.symm_apply_apply] using
          T.legal hc.isClosed ht hj }
  exact planar_four_of_outline U hc hi hnd

/-- Theorem 4. This bound includes disks. -/
theorem planar_three_friction (D : GraspAtlas B) (hc : IsCompact B)
    (hi : (interior B).Nonempty) {μ : ℝ} (hμ : 0 < μ) :
    ∃ (o : Vector 2) (J : Type) (_ : Fintype J) (f : J ↪ FingerIndex (atlasFinger D)),
      Fintype.card J ≤ 3 ∧ IsPlanarCoulombClosure o
        (fun j => e₂ (f j).val.1) (fun j => e₂ (f j).val.2) μ := by
  obtain ⟨o,J,hJ,p,v,hcard,hf,hg⟩ := planar_three_of_pieces hc hi
    (fun x hx => (atlas_incident D x hx).piece) hμ
  let g := fun j => (⟨(p j,v j),hf j⟩ : FingerIndex (atlasFinger D))
  have hin : Function.Injective g := fun i j h => p.injective
    (congrArg (fun z : FingerIndex (atlasFinger D) => z.val.1) h)
  exact ⟨e₂ o,J,hJ,⟨g,hin⟩,hcard,hg⟩

variable {K : Set E₃}

/-- Setwise invariance under the full one-parameter rotation group
about some axis. A discrete rotation alone does not qualify. -/
def HasRotationAxis (K : Set E₃) : Prop :=
  ∃ o a : Vector 3, a ≠ 0 ∧
    ∀ x t, (e₃).symm (rotationOrbit o a x t) ∈ K ↔ (e₃).symm x ∈ K

/-- Theorem 2 and Corollary 1, with the obstruction in both directions.
The origin of moment coordinates is arbitrary. -/
theorem spatial_twelve_fingers (D : GraspAtlas K) (hc : IsCompact K) (hne : K.Nonempty)
    (origin : Vector 3) :
    let W := fun i : FingerIndex (atlasFinger D) =>
      spatialFinger origin (e₃ i.val.1) (e₃ i.val.2)
    (IsPositiveSpanning W ↔ ¬ HasRotationAxis K) ∧
      ((∃ s : Finset (FingerIndex (atlasFinger D)), s.card ≤ 12 ∧
        IsFormClosure (fun i : s => W i)) ↔ ¬ HasRotationAxis K) := by
  intro W
  have he : IsPositiveSpanning W ↔ ¬ HasRotationAxis K := by
    rw [show IsPositiveSpanning W ↔ _ from spatial_pieces_iff hc hne (atlas_incident D)
      (fun _ _ h => h.choose) origin]
    simp [HasRotationAxis]
  refine ⟨he,?_,?_⟩
  · rintro ⟨s,_,h⟩
    exact he.mp (isPositiveSpanning_of_formClosure_subfamily W s h)
  · exact fun h => exists_spatial_formClosure_card_le_twelve W (he.mpr h)

/-- Theorem 5. No exclusion of axial symmetry is imposed with friction. -/
theorem spatial_four_friction (D : GraspAtlas K) (hc : IsCompact K)
    (hi : (interior K).Nonempty) {μ : ℝ} (hμ : 0 < μ) :
    ∃ (o : Vector 3) (J : Type) (_ : Fintype J) (f : J → FingerIndex (atlasFinger D)),
      Fintype.card J ≤ 4 ∧ IsSpatialCoulombClosure o
        (fun j => e₃ (f j).val.1) (fun j => e₃ (f j).val.2) μ :=
  spatial_four_of_pieces hc hi (fun x hx => (atlas_incident D x hx).piece) hμ

end LeanSolid.RigidBody.Grasping
