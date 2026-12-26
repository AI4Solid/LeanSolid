module

public import LeanSolid.Constitutive.Hyperelasticity.Ericksen.Spatial.Reconstruction.Frame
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
import LeanSolid.Math.Calculus.PoincareStar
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

/-- Matrices as continuous linear maps on Cartesian vectors, depending linearly on the matrix. -/
def asLinear : Mat →L[ℝ] (V →L[ℝ] V) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M : Mat => (Matrix.toLin' M).toContinuousLinearMap
      map_add' := by
        intro M N
        apply ContinuousLinearMap.ext
        intro v
        exact Matrix.add_mulVec M N v
      map_smul' := by
        intro t M
        apply ContinuousLinearMap.ext
        intro v
        exact Matrix.smul_mulVec t M v }

theorem derivative_matrix {L : V →L[ℝ] V} (h : HasFDerivAt ψ L x) (j : Fin 3) :
    L (Pi.single j 1) = fun i => deformationGradient ψ x i j := by
  funext i
  have he := (hasFDerivAt_apply (𝕜 := ℝ) i (ψ x)).comp x h
  exact congrArg (fun d : V →L[ℝ] ℝ => d (Pi.single j 1)) he.fderiv.symm

theorem gradient_linear (h : HasFDerivAt ψ (asLinear A) x) :
    deformationGradient ψ x = A := by
  ext i j
  have he := congrFun (derivative_matrix h j) i
  change (A *ᵥ Pi.single j 1) i = _ at he
  rw [Matrix.mulVec_single_one] at he
  exact he.symm

theorem frame_smooth (h : IsParallelFrameOn D c G) (ho : IsOpen D) (hx : x ∈ D) :
    ContDiffAt ℝ 2 G x :=
  matrix_smooth fun i j => (h.1 i j).contDiffAt (ho.mem_nhds hx)

theorem frame_metric (h : IsParallelFrameOn D c G) (ho : IsOpen D) : IsMetricOn D c := by
  refine ⟨ho, ?_, ?_⟩
  · intro y hy
    rw [← (h.2 y hy).2.1]
    exact rightCauchyGreen_posDef _ (h.2 y hy).1.ne'
  · intro i j
    have he : ContDiffOn ℝ 2 (fun y => ∑ k, G y k i * G y k j) D :=
      ContDiffOn.sum fun k _ => (h.1 k i).mul (h.1 k j)
    exact he.congr fun y hy => congrArg (fun M : Mat => M i j) (h.2 y hy).2.1.symm

theorem frame_closed (h : IsParallelFrameOn D c G) (ho : IsOpen D) (hx : x ∈ D)
    (i j : Fin 3) :
    fderiv ℝ (asLinear ∘ G) x (Pi.single i 1) (Pi.single j 1) =
      fderiv ℝ (asLinear ∘ G) x (Pi.single j 1) (Pi.single i 1) := by
  have hg := (frame_smooth h ho hx).differentiableAt (by norm_num)
  rw [(asLinear.hasFDerivAt.comp x hg.hasFDerivAt).fderiv]
  change (fderiv ℝ G x (Pi.single i 1)) *ᵥ Pi.single j 1 =
    (fderiv ℝ G x (Pi.single j 1)) *ᵥ Pi.single i 1
  rw [← mp_eq hg, ← mp_eq hg, (h.2 x hx).2.2, (h.2 x hx).2.2,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_single_one,
    Matrix.mulVec_single_one]
  exact congrArg (G x).mulVec (funext fun k => gamma_symm (frame_metric h ho) hx i j k)

theorem symmetric_on_basis (L : V →L[ℝ] V →L[ℝ] V)
    (h : ∀ i j : Fin 3, L (Pi.single i 1) (Pi.single j 1) = L (Pi.single j 1) (Pi.single i 1))
    (u v : V) : L u v = L v u := by
  have he : L = L.flip := by
    apply ContinuousLinearMap.coe_injective
    apply (Pi.basisFun ℝ (Fin 3)).ext
    intro i
    apply ContinuousLinearMap.coe_injective
    apply (Pi.basisFun ℝ (Fin 3)).ext
    intro j
    rw [Pi.basisFun_apply, Pi.basisFun_apply]
    exact h i j
  exact congrArg (fun M : V →L[ℝ] V →L[ℝ] V => M u v) he

theorem develop_on_ball (hr : 0 < r) (hG : IsParallelFrameOn (Metric.ball x r) c G)
    (b : V) :
    ∃ ψ : V → V, IsDevelopmentOn (Metric.ball x r) c ψ ∧ ψ x = b ∧
      Set.EqOn (deformationGradient ψ) G (Metric.ball x r) := by
  have hg (y : V) (hy : y ∈ Metric.ball x r) :=
    frame_smooth hG Metric.isOpen_ball hy
  have hd : DifferentiableOn ℝ (asLinear ∘ G) (Metric.ball x r) := fun y hy =>
    (asLinear.differentiableAt.comp y ((hg y hy).differentiableAt (by norm_num))).differentiableWithinAt
  obtain ⟨f,hf⟩ := ((convex_ball x r).starConvex (Metric.mem_ball_self hr)).exists_forall_hasFDerivAt_of_fderiv_symmetric
    Metric.isOpen_ball hd (fun _ hy => symmetric_on_basis _ (frame_closed hG Metric.isOpen_ball hy))
  let g := fun y => f y + (b - f x)
  have he (y : V) (hy : y ∈ Metric.ball x r) : HasFDerivAt g (asLinear (G y)) y :=
    (hf y hy).add_const _
  have ht : Set.EqOn (deformationGradient g) G (Metric.ball x r) :=
    fun _ hy => gradient_linear (he _ hy)
  refine ⟨g, ⟨Metric.isOpen_ball, ⟨?_, ?_⟩, ?_⟩, ?_, ht⟩
  · apply smooth_of_partials (n := 2) Metric.isOpen_ball (fun _ hy => (he _ hy).differentiableAt)
    intro i
    apply contDiffOn_pi.mpr
    intro k
    apply (hG.1 k i).congr
    intro y hy
    rw [(he y hy).fderiv]
    exact congrFun ((derivative_matrix (he y hy) i).trans
      (congrArg (fun M : Mat => fun j => M j i) (ht hy))) k
  · intro y hy
    rw [ht hy]
    exact (hG.2 y hy).1
  · intro y hy
    rw [spatialMetric, ht hy]
    exact (hG.2 y hy).2.1
  · dsimp [g]
    abel

theorem flip_chart {χ : V → V} (hd : IsDeformationOn D χ) (hi : IsInverseChart D χ ψ) :
    IsDeformationOn (χ '' D) ψ ∧ IsInverseChart (χ '' D) ψ χ := by
  refine ⟨⟨hi.2.2.2, ?_⟩, ?_⟩
  · rintro _ ⟨y,hy,rfl⟩
    rw [inverse_gradient hd hi hy, jacobian, Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
    exact inv_pos.mpr (hd.2 y hy)
  · unfold IsInverseChart
    rw [hi.2.2.1.1.image_image]
    exact ⟨hi.2.1, hi.1, hi.2.2.1.symm, hd.1⟩

theorem reconstruction_iff_injective (hd : IsConnected D) (ψ : V → V) :
    (∃ (Ω : Set V) (χ : V → V), IsReconstructionOn D c Ω χ ψ) ↔
      IsDevelopmentOn D c ψ ∧ Set.InjOn ψ D := by
  constructor
  · rintro ⟨Ω,χ,_,hχ,hi,rfl,he⟩
    exact ⟨⟨hi.2.1, (flip_chart hχ hi).1, he⟩, hi.2.2.1.symm.1.injOn⟩
  · rintro ⟨hψ,hi⟩
    have hi' := inverse_chart_of_injOn hψ.1 hψ.2.1 hi
    have hp := flip_chart hψ.2.1 hi'
    exact ⟨ψ '' D, Function.invFunOn ψ D, ⟨hi'.2.1, hd.image ψ
      hψ.2.1.1.continuousOn⟩, hp.1, hp.2, hi'.2.2.1.1.image_image, hψ.2.2⟩

theorem restrict_dev (hψ : IsDevelopmentOn D c ψ) {U : Set V}
    (ho : IsOpen U) (hs : U ⊆ D) : IsDevelopmentOn U c ψ :=
  ⟨ho, restrict_deformation hψ.2.1 hs, hψ.2.2.mono hs⟩

theorem dev_ball (hψ : IsDevelopmentOn D c ψ) (hx : x ∈ D) :
    ∃ r : ℝ, 0 < r ∧ Metric.ball x r ⊆ D ∧ Set.InjOn ψ (Metric.ball x r) := by
  obtain ⟨U,hs,hy,f,hf⟩ := inverse_cover hψ.1 hψ.2.1 x hx
  obtain ⟨s,hp,hb⟩ := Metric.mem_nhds_iff.mp (hf.1.mem_nhds hy)
  exact ⟨s,hp,hb.trans hs,hf.2.2.1.1.injOn.mono hb⟩

theorem exists_local_reconstruction (hc : IsMetricOn D c) (hf : IsFlatOn D c)
    (hx : x ∈ D) (b : V) (hA : 0 < jacobian A) (hgram : rightCauchyGreen A = c x) :
    ∃ r : ℝ, 0 < r ∧ Metric.ball x r ⊆ D ∧
      ∃ (Ω : Set V) (χ ψ : V → V), IsReconstructionOn (Metric.ball x r) c Ω χ ψ ∧
        ψ x = b ∧ deformationGradient ψ x = A := by
  obtain ⟨s,hs,hsub,H,hxA,hH⟩ := exists_local_frame hc hf hx hA hgram
  obtain ⟨g,hg,hb,he⟩ := develop_on_ball hs hH b
  have h0 := Metric.mem_ball_self (x := x) hs
  obtain ⟨t,ht,hts,hi⟩ := dev_ball hg h0
  obtain ⟨Ω,χ,hχ⟩ := (reconstruction_iff_injective (c := c) (Metric.isConnected_ball ht) g).mpr
    ⟨restrict_dev hg Metric.isOpen_ball hts, hi⟩
  exact ⟨t,ht,hts.trans hsub,Ω,χ,g,hχ,hb,(he h0).trans hxA⟩

theorem firstKind_congr {d : V → Mat} (he : c =ᶠ[𝓝 x] d) (i j k : Fin 3) :
    firstKind c x i j k = firstKind d x i j k := by
  have h (m n l : Fin 3) := congrArg (fun M : Mat => M m n) (mp_congr he l)
  simp only [matrixPartial, Matrix.of_apply] at h
  simp only [firstKind, h]

theorem curvature_congr {d : V → Mat} (he : c =ᶠ[𝓝 x] d) (i j k m : Fin 3) :
    paperCurvature c x i j k m = paperCurvature d x i j k m := by
  have h (a b l n : Fin 3) :
      partialDeriv (partialDeriv (fun y => c y a b) l) n x =
      partialDeriv (partialDeriv (fun y => d y a b) l) n x := by
    apply partial_congr_at
    filter_upwards [he.eventuallyEq_nhds] with y hy
    exact congrArg (fun M : Mat => M a b) (mp_congr hy l)
  simp only [paperCurvature, h, he.eq_of_nhds, firstKind_congr he]

theorem flat_iff_locally_realizable (hc : IsMetricOn D c) :
    IsFlatOn D c ↔ IsLocallyRealizable D c := by
  constructor
  · intro hf y hy
    obtain ⟨A,ha,hg⟩ := gram_of_posDef (hc.2.1 y hy)
    obtain ⟨s,hs,hsub,Ω,χ,g,h,_,_⟩ := exists_local_reconstruction hc hf hy 0 ha hg
    exact ⟨s,hs,hsub,Ω,χ,g,h⟩
  · intro hl y hy i j k m
    obtain ⟨s,hs,_,Ω,χ,g,_,hd,hi,him,he⟩ := hl y hy
    have hn := Metric.ball_mem_nhds y hs
    have he' : c =ᶠ[𝓝 y] spatialMetric g := eventually_of_mem hn fun z hz => (he hz).symm
    rw [curvature_congr he']
    exact (metric_regular_flat hd hi).2 y (by rw [him]; exact Metric.mem_ball_self hs) i j k m

end LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial.Reconstruction
