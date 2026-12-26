module

public import LeanSolid.Constitutive.Hyperelasticity.Ericksen.Spatial.Reconstruction.Development
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Module
import Mathlib.Tactic.Abel
import Mathlib.Analysis.Normed.Module.Connected
import LeanSolid.ContinuumMechanics.Theorems

@[expose] public section

noncomputable section
namespace LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial.Reconstruction

open LeanSolid.Math LeanSolid.ContinuumMechanics LeanSolid.RigidBody

variable {D : Set V} {c : V → Mat} {ψ φ : V → V}
variable {x : V} {A : Mat} {r : ℝ} {G : V → Mat}

open Filter
open scoped Topology Matrix ContDiff
open scoped Matrix.Norms.Operator

set_option backward.isDefEq.respectTransparency false

theorem dev_c2 (hp : IsDevelopmentOn D c ψ) (hx : x ∈ D) :
    ContDiffAt ℝ 2 (deformationGradient ψ) x :=
  matrix_smooth fun i j => partial_c2_at
    (contDiffAt_pi.mp (hp.2.1.1.contDiffAt (hp.1.mem_nhds hx)) i) j

theorem dev_metric (hp : IsDevelopmentOn D c ψ) (hx : x ∈ D) :
    c =ᶠ[𝓝 x] spatialMetric ψ := eventually_of_mem (hp.1.mem_nhds hx) fun _ hy => (hp.2.2 hy).symm

theorem dev_lower (hp : IsDevelopmentOn D c ψ) (hx : x ∈ D) (i : Fin 3) :
    (deformationGradient ψ x).transpose * matrixPartial (deformationGradient ψ) i x =
      lower c i x := by
  obtain ⟨U,hs,hxU,χ,hχ⟩ := inverse_cover hp.1 hp.2.1 x hx
  have h := (flip_chart (restrict_deformation hp.2.1 hs) hχ).2
  have hm : x ∈ χ '' (ψ '' U) := by rw [hχ.2.2.1.1.image_image]; exact hxU
  ext m j
  change _ = firstKind c x i j m
  rw [firstKind_congr (dev_metric hp hx), firstKind_pair h hm]
  rfl

theorem dev_parallel (hc : IsMetricOn D c) (hp : IsDevelopmentOn D c ψ)
    (hx : x ∈ D) (i : Fin 3) :
    matrixPartial (deformationGradient ψ) i x =
      deformationGradient ψ x * christoffel c i x := by
  let B := deformationGradient ψ x
  have ht : IsUnit B.transpose.det := by
    rw [Matrix.det_transpose]
    exact isUnit_iff_ne_zero.mpr (hp.2.1.2 x hx).ne'
  have he := dev_lower hp hx i
  rw [← lower_eq hc hx, ← hp.2.2 hx, spatialMetric, rightCauchyGreen, Matrix.mul_assoc] at he
  exact (Matrix.isUnit_iff_isUnit_det _ |>.mpr ht).mul_right_inj.mp he

theorem match_rotation {B : Mat} (ha : 0 < jacobian A) (hb : 0 < jacobian B)
    (he : rightCauchyGreen A = rightCauchyGreen B) :
    IsRotationMatrix (A * B⁻¹) := by
  have hu := isUnit_iff_ne_zero.mpr (show B.det ≠ 0 from hb.ne')
  have ht : (A * B⁻¹).transpose * (A * B⁻¹) = 1 := by
    rw [Matrix.transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc (B⁻¹).transpose]
    exact (gram_conjugation hu).mpr he.symm
  refine ⟨ht, ?_⟩
  have hd := congrArg Matrix.det ht
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at hd
  have hp : 0 < (A * B⁻¹).det := by
    rw [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
    exact mul_pos ha (inv_pos.mpr hb)
  exact (mul_self_eq_one_iff.mp hd).resolve_right (by intro heq; rw [heq] at hp; norm_num at hp)

theorem dev_match (hd : IsConnected D) (hc : IsMetricOn D c)
    (hψ : IsDevelopmentOn D c ψ) (hφ : IsDevelopmentOn D c φ) :
    ∃ Q : Mat, IsRotationMatrix Q ∧
      ∀ y ∈ D, deformationGradient φ y = Q * deformationGradient ψ y := by
  let F := deformationGradient φ
  let H := deformationGradient ψ
  let P := fun y => F y * (H y)⁻¹
  have hu (y : V) (hy : y ∈ D) : IsUnit (H y).det :=
    isUnit_iff_ne_zero.mpr (hψ.2.1.2 y hy).ne'
  have hF (y : V) (hy : y ∈ D) := (dev_c2 hφ hy).differentiableAt (by norm_num)
  have hi (y : V) (hy : y ∈ D) := (inv_smooth (dev_c2 hψ hy) (hu y hy)).differentiableAt (by norm_num)
  have hP (y : V) (hy : y ∈ D) : DifferentiableAt ℝ P y := (hF y hy).mul (hi y hy)
  have hz (y : V) (hy : y ∈ D) (i : Fin 3) : matrixPartial P i y = 0 := by
    unfold P F H
    rw [mp_mul (hF y hy) (hi y hy), mp_inverse (dev_c2 hψ hy) (hu y hy)
      (dev_parallel hc hψ hy i), dev_parallel hc hφ hy i, Matrix.mul_neg,
      Matrix.mul_assoc, neg_add_cancel]
  obtain ⟨Q,hQ⟩ := matrix_constant hc.1 hd hP hz
  obtain ⟨y,hy⟩ := hd.nonempty
  refine ⟨Q, ?_, ?_⟩
  · rw [← hQ y hy]
    exact match_rotation (hφ.2.1.2 y hy) (hψ.2.1.2 y hy)
      ((hφ.2.2 hy).trans (hψ.2.2 hy).symm)
  · intro z hz
    rw [← hQ z hz]
    exact (Matrix.nonsing_inv_mul_cancel_right (H z) (F z) (hu z hz)).symm

theorem dev_diff (hp : IsDevelopmentOn D c ψ) (hx : x ∈ D) :
    DifferentiableAt ℝ ψ x :=
  (hp.2.1.1.contDiffAt (hp.1.mem_nhds hx)).differentiableAt (by norm_num)

theorem rigid_gradient (hp : IsDevelopmentOn D c ψ) (hx : x ∈ D) (Q : Mat) (b : V) :
    deformationGradient (fun y => Q.mulVec (ψ y) + b) x = Q * deformationGradient ψ x := by
  have ht : DifferentiableAt ℝ (fun v => asLinear Q v + b) (ψ x) :=
    (asLinear Q).differentiableAt.add_const b
  change deformationGradient ((fun v => asLinear Q v + b) ∘ ψ) x = _
  rw [deformationGradient_comp (dev_diff hp hx) ht,
    gradient_linear ((asLinear Q).hasFDerivAt.add_const b)]

theorem developments_rigid (hd : IsConnected D) (hc : IsMetricOn D c)
    (hψ : IsDevelopmentOn D c ψ) (hφ : IsDevelopmentOn D c φ) :
    ∃ (Q : Mat) (b : V), IsRotationMatrix Q ∧ ∀ y ∈ D, φ y = Q.mulVec (ψ y) + b := by
  obtain ⟨Q,hQ,he⟩ := dev_match hd hc hψ hφ
  let g := fun y => Q.mulVec (ψ y) + (0 : V)
  have hf : DifferentiableOn ℝ φ D := hφ.2.1.1.differentiableOn (by norm_num)
  have hg : DifferentiableOn ℝ g D := fun y hy =>
    (((asLinear Q).differentiableAt.comp y (dev_diff hψ hy)).add_const 0).differentiableWithinAt
  have h : Set.EqOn (fderiv ℝ φ) (fderiv ℝ g) D := by
    intro y hy
    apply ContinuousLinearMap.coe_injective
    apply LinearMap.toMatrix'.injective
    rw [← deformationGradient_eq_toMatrix (dev_diff hφ hy),
      ← deformationGradient_eq_toMatrix (hg.differentiableAt (hc.1.mem_nhds hy))]
    exact (he y hy).trans (rigid_gradient hψ hy Q 0).symm
  obtain ⟨b,hb⟩ := hc.1.exists_eq_add_of_fderiv_eq hd.isPreconnected hf hg h
  exact ⟨Q,b,hQ,fun y hy => by simpa only [g, add_zero] using hb hy⟩

end LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial.Reconstruction
