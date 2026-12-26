module

public import LeanSolid.Constitutive.Hyperelasticity.Ericksen.Spatial.Reconstruction.Radial
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Module
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.UnitInterval
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Tactic.NoncommRing
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.UniformSpace.CompactConvergence
import Mathlib.Tactic.Abel
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Normed.Module.Connected

@[expose] public section

noncomputable section
namespace LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial.Reconstruction

open LeanSolid.Math LeanSolid.ContinuumMechanics LeanSolid.RigidBody

variable {D : Set V} {c : V → Mat} {ψ φ : V → V}
variable {x : V} {A : Mat} {r : ℝ} {G : V → Mat}

open Filter
open scoped Topology Matrix ContDiff
open scoped Matrix.Norms.Operator unitInterval
open Set MeasureTheory

set_option backward.isDefEq.respectTransparency false

theorem extend_gamma (hc : IsMetricOn D c) (hx : x ∈ D) :
    ∃ Γ : Fin 3 → V → Mat, (∀ i, ContDiff ℝ 1 (Γ i)) ∧
      ∀ᶠ y in 𝓝 x, y ∈ D ∧ ∀ i, Γ i y = christoffel c i y := by
  obtain ⟨s, hs, hD⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hc.1.mem_nhds hx)
  let b : ContDiffBump x := ⟨s / 2, s, half_pos hs, half_lt_self hs⟩
  refine ⟨fun i y => b y • christoffel c i y, ?_, ?_⟩
  · intro i
    apply contDiff_iff_contDiffAt.mpr
    intro y
    by_cases hy : y ∈ D
    · exact b.contDiffAt.smul (gamma_c1 hc hy i)
    · have hn : y ∉ tsupport b := by
        rw [b.tsupport_eq]
        exact fun h => hy (hD h)
      apply (contDiffAt_const (c := (0 : Mat))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hn] with z hz
      simp only [hz, Pi.zero_apply, zero_smul]
  · filter_upwards [b.eventuallyEq_one, hc.1.mem_nhds hx] with y hy h
    exact ⟨h, fun i => by simp only [hy, Pi.one_apply, one_smul]⟩

variable {Γ : Fin 3 → V → Mat}

theorem local_commute (hc : IsMetricOn D c) (hf : IsFlatOn D c)
    (he : ∀ᶠ y in 𝓝 x, y ∈ D ∧ ∀ i, Γ i y = christoffel c i y) (i j : Fin 3) :
    matrixPartial (Γ i) j x = matrixPartial (Γ j) i x +
      Γ i x * Γ j x - Γ j x * Γ i x := by
  have h (k : Fin 3) : Γ k =ᶠ[𝓝 x] christoffel c k := he.mono fun _ e => e.2 k
  have hz := (flat_iff_connection hc).mp hf x he.self_of_nhds.1 i j
  rw [mp_congr (h i), mp_congr (h j), (h i).eq_of_nhds, (h j).eq_of_nhds]
  unfold connectionCurvature at hz
  apply sub_eq_zero.mp
  rw [← neg_eq_zero, neg_sub]
  convert hz using 1
  abel

/-- Value at y of the frame obtained by parallel transport of A along the segment from x to y. -/
def radialFrame (x : V) (A : Mat) (hΓ : ∀ i, ContDiff ℝ 1 (Γ i)) (y : V) : Mat :=
  solution A (radial x hΓ (y - x)) 1

theorem radialFrame_center (x : V) (A : Mat) (hΓ : ∀ i, ContDiff ℝ 1 (Γ i)) :
    radialFrame x A hΓ x = A := by
  rw [radialFrame, sub_self, radial_zero, solution, pathOperator_zero, Ring.inverse_one]
  rfl

theorem endpoint_deriv (x : V) (A : Mat) (hΓ : ∀ i, ContDiff ℝ 1 (Γ i)) (y : V)
    (hu : IsUnit (pathOperator (radial x hΓ (y - x)))) :
    let H := fun v => solution A (radial x hΓ v)
    HasFDerivAt (radialFrame x A hΓ)
      ((ContinuousMap.evalCLM ℝ (1 : I)).comp (fderiv ℝ H (y - x))) y := by
  let H := fun v => solution A (radial x hΓ v)
  have hd : DifferentiableAt ℝ H (y - x) :=
    solution_diff A (radial_diff x hΓ _) hu
  have ht := hd.hasFDerivAt.comp y ((hasFDerivAt_id (𝕜 := ℝ) y).sub_const x)
  exact (ContinuousMap.evalCLM ℝ (1 : I)).hasFDerivAt.comp y ht

theorem radialFrame_partial (hc : IsMetricOn D c) (hf : IsFlatOn D c)
    (A : Mat) (hΓ : ∀ i, ContDiff ℝ 1 (Γ i)) {y : V}
    (hu : IsUnit (pathOperator (radial x hΓ (y - x))))
    (he : ∀ t : I, ∀ᶠ z in 𝓝 (x + (t : ℝ) • (y - x)),
      z ∈ D ∧ ∀ i, Γ i z = christoffel c i z) (j : Fin 3) :
    matrixPartial (radialFrame x A hΓ) j y =
      radialFrame x A hΓ y * christoffel c j y := by
  have hd := endpoint_deriv x A hΓ y hu
  have hv := radial_variation x hΓ A (y - x) j hu (fun t i => local_commute hc hf (he t) i j)
  have h1 := (he 1).self_of_nhds.2 j
  have hy : x + (y - x) = y := by abel
  simp only [show ((1 : I) : ℝ) = 1 from rfl, one_smul, hy] at h1
  rw [mp_eq hd.differentiableAt, hd.fderiv, ContinuousLinearMap.comp_apply, hv]
  change ((1 : I) : ℝ) • (radialFrame x A hΓ y * Γ j (x + ((1 : I) : ℝ) • (y - x))) = _
  simp only [show ((1 : I) : ℝ) = 1 from rfl, one_smul, hy, h1]

theorem frame_local_system (hc : IsMetricOn D c) (hf : IsFlatOn D c)
    (hx : x ∈ D) (hA : 0 < jacobian A) :
    ∃ (s : ℝ) (H : V → Mat), 0 < s ∧ Metric.ball x s ⊆ D ∧ H x = A ∧
      ∀ y ∈ Metric.ball x s, 0 < jacobian (H y) ∧ DifferentiableAt ℝ H y ∧
        ∀ j, matrixPartial H j y = H y * christoffel c j y := by
  obtain ⟨Γ,hΓ,he⟩ := extend_gamma hc hx
  let H := radialFrame x A hΓ
  have hi : IsUnit (pathOperator (radial x hΓ (x - x))) := by
    rw [sub_self, radial_zero, pathOperator_zero]
    exact isUnit_one
  have hu : ∀ᶠ y in 𝓝 x, IsUnit (pathOperator (radial x hΓ (y - x))) :=
    (continuousAt_id.sub continuousAt_const).eventually
      (pathOperator_near (radial_diff x hΓ (x - x)) hi)
  have ha : H x = A := radialFrame_center _ _ _
  have hdet : Continuous (fun B : Mat => jacobian B) := continuous_id.matrix_det
  have hpos : ∀ᶠ y in 𝓝 x, 0 < jacobian (H y) :=
    (hdet.continuousAt.comp (endpoint_deriv x A hΓ x hi).continuousAt).eventually
      (lt_mem_nhds (show 0 < jacobian (H x) by rwa [ha]))
  obtain ⟨s,hs,hb⟩ := Metric.mem_nhds_iff.mp (he.and (hu.and hpos))
  have hsub : Metric.ball x s ⊆ D := fun _ hy => (hb hy).1.1
  refine ⟨s,H,hs,hsub,ha,?_⟩
  intro y hy
  have hu' := (hb hy).2.1
  refine ⟨(hb hy).2.2, (endpoint_deriv x A hΓ y hu').differentiableAt,
    radialFrame_partial hc hf A hΓ hu' ?_⟩
  intro t
  have ht : x + (t : ℝ) • (y - x) ∈ Metric.ball x s := by
    convert (convex_ball x s) (Metric.mem_ball_self hs) hy
      (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel 1 (t : ℝ)) using 1
    module
  exact eventually_of_mem (Metric.isOpen_ball.mem_nhds ht) fun _ hz => (hb hz).1

theorem smooth_of_partials {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : V → E} {n : ℕ} (ho : IsOpen D) (hd : ∀ y ∈ D, DifferentiableAt ℝ f y)
    (hp : ∀ i : Fin 3, ContDiffOn ℝ n (fun y => fderiv ℝ f y (Pi.single i 1)) D) :
    ContDiffOn ℝ ((n : ℕ∞ω) + 1) f D := by
  rw [contDiffOn_succ_iff_fderiv_of_isOpen ho]
  refine ⟨fun y hy => (hd y hy).differentiableWithinAt, by simp, ?_⟩
  let p (i : Fin 3) : V →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have he (y : V) : fderiv ℝ f y =
      ∑ i : Fin 3, (p i).smulRight (fderiv ℝ f y (Pi.single i 1)) := by
    apply ContinuousLinearMap.coe_injective
    apply (Pi.basisFun ℝ (Fin 3)).ext
    intro i
    simp [Pi.basisFun_apply, p, Pi.single_apply, ite_smul]
  rw [show fderiv ℝ f = _ from funext he]
  exact ContDiffOn.sum fun i _ => contDiffOn_const.smulRight (hp i)

theorem frame_c2 (hc : IsMetricOn D c) {U : Set V} (ho : IsOpen U) (hs : U ⊆ D)
    (hd : ∀ y ∈ U, DifferentiableAt ℝ G y)
    (hp : ∀ y ∈ U, ∀ i, matrixPartial G i y = G y * christoffel c i y) :
    ContDiffOn ℝ 2 G U := by
  have hγ (i : Fin 3) : ContDiffOn ℝ 1 (christoffel c i) U :=
    fun y hy => (gamma_c1 hc (hs hy) i).contDiffWithinAt
  have hstep (n : ℕ) (hn : (n : ℕ∞ω) ≤ 1) (hg : ContDiffOn ℝ n G U) :
      ContDiffOn ℝ ((n : ℕ∞ω) + 1) G U := by
    apply smooth_of_partials ho hd
    intro i
    apply (hg.mul ((hγ i).of_le hn)).congr
    intro y hy
    rw [← mp_eq (hd y hy) i, hp y hy]
  have h0 : ContDiffOn ℝ 0 G U :=
    contDiffOn_zero.mpr fun y hy => (hd y hy).continuousAt.continuousWithinAt
  exact hstep 1 (by simp) (hstep 0 (by simp) h0)

theorem matrix_constant (ho : IsOpen D) (hd : IsConnected D)
    (hg : ∀ y ∈ D, DifferentiableAt ℝ G y)
    (hz : ∀ y ∈ D, ∀ i, matrixPartial G i y = 0) :
    ∃ A : Mat, ∀ y ∈ D, G y = A := by
  apply ho.exists_is_const_of_fderiv_eq_zero hd.isPreconnected
    (fun y hy => (hg y hy).differentiableWithinAt)
  intro y hy
  apply ContinuousLinearMap.ext
  intro v
  rw [direction_sum _ _ _ (hg y hy)]
  simp [hz y hy]

theorem mp_inverse (hg : ContDiffAt ℝ 2 G x) (hu : IsUnit (G x).det)
    {L : Mat} {i : Fin 3} (he : matrixPartial G i x = G x * L) :
    matrixPartial (fun y => (G y)⁻¹) i x = -(L * (G x)⁻¹) := by
  have hdet : Continuous (fun B : Mat => B.det) := continuous_id.matrix_det
  have h : (fun y => G y * (G y)⁻¹) =ᶠ[𝓝 x] fun _ => (1 : Mat) := by
    filter_upwards [(hdet.continuousAt.comp hg.continuousAt).eventually_ne
      (isUnit_iff_ne_zero.mp hu)] with y hy
    exact Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hy)
  have hz := mp_congr h i
  have hc : matrixPartial (fun _ => (1 : Mat)) i x = 0 := by
    ext j k
    simp [matrixPartial, partialDeriv]
  rw [mp_mul (hg.differentiableAt (by norm_num))
    ((inv_smooth hg hu).differentiableAt (by norm_num)), he, hc, Matrix.mul_assoc,
    ← Matrix.mul_add] at hz
  have hh := congrArg (fun M : Mat => (G x)⁻¹ * M) hz
  change (G x)⁻¹ * (G x * _) = (G x)⁻¹ * 0 at hh
  rw [Matrix.nonsing_inv_mul_cancel_left _ _ hu, mul_zero] at hh
  exact add_eq_zero_iff_eq_neg.mp hh

theorem transpose_diff (hg : DifferentiableAt ℝ G x) :
    DifferentiableAt ℝ (fun y => (G y).transpose) x := by
  let L : Mat →L[ℝ] Mat := (Matrix.transposeLinearEquiv (Fin 3) (Fin 3) ℝ ℝ).toLinearMap.toContinuousLinearMap
  exact L.differentiableAt.comp x hg

theorem gram_partial (hc : IsMetricOn D c) (hx : x ∈ D) (hg : ContDiffAt ℝ 2 G x)
    (hu : IsUnit (G x).det) (i : Fin 3)
    (he : matrixPartial G i x = G x * christoffel c i x) :
    matrixPartial (fun y => ((G y)⁻¹).transpose * c y * (G y)⁻¹) i x = 0 := by
  let H := fun y => (G y)⁻¹
  have hi : DifferentiableAt ℝ H x := (inv_smooth hg hu).differentiableAt (by norm_num)
  have ht := transpose_diff hi
  have hdc := (metric_c2 hc hx).differentiableAt (by norm_num)
  have hd : matrixPartial (fun y => (H y).transpose) i x =
      (matrixPartial H i x).transpose := rfl
  have hei : matrixPartial H i x = -(christoffel c i x * H x) := mp_inverse hg hu he
  change matrixPartial (fun y => (H y).transpose * c y * H y) i x = 0
  rw [mp_mul (ht.fun_mul hdc) hi, mp_mul ht hdc, hd, hei, compatibility hc hx,
    ← lower_eq hc hx, Matrix.transpose_neg, Matrix.transpose_mul, Matrix.transpose_mul,
    pos_transpose (hc.2.1 x hx)]
  noncomm_ring

theorem gram_conjugation {M B : Mat} (hu : IsUnit B.det) :
    (B⁻¹).transpose * M * B⁻¹ = 1 ↔ rightCauchyGreen B = M := by
  have ht : IsUnit B.transpose.det := by rwa [Matrix.det_transpose]
  rw [rightCauchyGreen, Matrix.transpose_nonsing_inv]
  constructor
  · intro h
    have he := congrArg (fun L : Mat => B.transpose * L * B) h
    change B.transpose * ((B.transpose)⁻¹ * M * B⁻¹) * B = B.transpose * 1 * B at he
    rw [Matrix.mul_assoc _ M, Matrix.mul_nonsing_inv_cancel_left _ _ ht,
      Matrix.nonsing_inv_mul_cancel_right _ _ hu, Matrix.mul_one] at he
    exact he.symm
  · rintro rfl
    rw [Matrix.nonsing_inv_mul_cancel_left _ _ ht, Matrix.mul_nonsing_inv _ hu]

theorem exists_local_frame (hc : IsMetricOn D c) (hf : IsFlatOn D c)
    (hx : x ∈ D) (hA : 0 < jacobian A) (hgram : rightCauchyGreen A = c x) :
    ∃ r : ℝ, 0 < r ∧ Metric.ball x r ⊆ D ∧
      ∃ G : V → Mat, G x = A ∧ IsParallelFrameOn (Metric.ball x r) c G := by
  obtain ⟨s,H,hs,hsub,hxA,h⟩ := frame_local_system hc hf hx hA
  have hd y hy := (h y hy).2.1
  have hu y hy : IsUnit (H y).det := isUnit_iff_ne_zero.mpr (h y hy).1.ne'
  have h2 := frame_c2 hc Metric.isOpen_ball hsub hd (fun y hy => (h y hy).2.2)
  have hg (y : V) (hy : y ∈ Metric.ball x s) := h2.contDiffAt (Metric.isOpen_ball.mem_nhds hy)
  let M := fun y => ((H y)⁻¹).transpose * c y * (H y)⁻¹
  have hm (y : V) (hy : y ∈ Metric.ball x s) : DifferentiableAt ℝ M y := by
    have hi := (inv_smooth (hg y hy) (hu y hy)).differentiableAt (by norm_num)
    exact ((transpose_diff hi).mul ((metric_c2 hc (hsub hy)).differentiableAt
      (by norm_num))).mul hi
  obtain ⟨C,hC⟩ := matrix_constant Metric.isOpen_ball (Metric.isConnected_ball (x := x) hs) hm
    (fun y hy i => gram_partial hc (hsub hy) (hg y hy) (hu y hy) i ((h y hy).2.2 i))
  have h0 := Metric.mem_ball_self (x := x) hs
  have hC1 : C = 1 := by
    rw [← hC x h0]
    exact (gram_conjugation (hu x h0)).mpr (by rwa [hxA])
  refine ⟨s,hs,hsub,H,hxA,?_,?_⟩
  · intro k j
    exact (entry k j).contDiff.comp_contDiffOn h2
  · intro y hy
    exact ⟨(h y hy).1, (gram_conjugation (hu y hy)).mp ((hC y hy).trans hC1),
      (h y hy).2.2⟩

end LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial.Reconstruction
