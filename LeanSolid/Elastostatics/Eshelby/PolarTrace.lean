module

public import LeanSolid.Elastostatics.Eshelby.ExteriorGradient
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # One-sided Fréchet derivative in exterior polar coordinates -/

@[expose] public section
namespace LeanSolid.Elastostatics.Eshelby
open LeanSolid.Math Filter Metric
open scoped Topology
local notation "E" => EuclideanSpace ℝ (Fin 3)

variable (e : Ellipsoid) (lam mu : ℝ) (τ : Tensor 3) (j : Fin 3)
  (hm : mu ≠ 0) (hl : lam + 2 * mu ≠ 0) (T : E ≃ₗᵢ[ℝ] E) (u : E)

include hm hl in
private theorem polar_cont (p : ℝ × E) (hr : 1 ≤ p.1) (hv : u + p.2 ≠ 0) :
    ContinuousAt (Function.uncurry (transportedPolarDisplacement e lam mu τ j T u)) p := by
  let P (q : ℝ × E) := (q.2, (Real.arccos q.1⁻¹, Real.arccos (-q.1⁻¹)))
  have hi : ContinuousAt (fun q : ℝ × E => q.1⁻¹) p :=
    continuousAt_fst.inv₀ (zero_lt_one.trans_le hr).ne'
  have hp : ContinuousAt P p := continuousAt_snd.prodMk
    ((Real.continuous_arccos.continuousAt.comp hi).prodMk
      (Real.continuous_arccos.continuousAt.comp hi.neg))
  have hopen : IsOpen ({v : E | u + v ≠ 0} ×ˢ (Set.univ : Set (ℝ × ℝ))) :=
    (isClosed_eq (continuous_const.add continuous_id) continuous_const).isOpen_compl.prod isOpen_univ
  have hb := (contDiffOn_transportedPolarBelt e lam mu τ j hm hl T u).continuousOn.continuousAt
    (hopen.mem_nhds (show P p ∈ _ from ⟨hv, Set.mem_univ _⟩))
  exact (continuousAt_fst.mul (hb.comp hp)).div_const _

noncomputable def polarTraceMap (p : ℝ × E) : ℝ × E →L[ℝ] ℝ :=
  polarBeltRadialDerivative (transportedDirectionResponse e lam mu τ j T u p.2) p.1 •
    ContinuousLinearMap.fst ℝ ℝ E +
  (fderiv ℝ (transportedPolarDisplacement e lam mu τ j T u p.1) p.2).comp
    (ContinuousLinearMap.snd ℝ ℝ E)

include hm hl in
theorem hasFDerivWithinAt_polarTrace (hu : ‖u‖ = 1) :
    HasFDerivWithinAt (Function.uncurry (transportedPolarDisplacement e lam mu τ j T u))
      (polarTraceMap e lam mu τ j T u (1,u)) (Set.Ici (1 : ℝ) ×ˢ Set.univ) (1,u) := by
  let S := Set.Ioi (1 : ℝ) ×ˢ ball u 1
  have hn (v : E) (hv : v ∈ closedBall u 1) : u + v ≠ 0 := by
    intro h
    have he : v = -u := eq_neg_of_add_eq_zero_left ((add_comm v u).trans h)
    rw [he, mem_closedBall, dist_eq_norm, sub_eq_add_neg, ← neg_add, norm_neg] at hv
    have hh : ‖u + u‖ = 2 := by rw [← two_smul ℝ u, norm_smul, hu]; norm_num
    rw [hh] at hv
    norm_num at hv
  have hcl : closure S = Set.Ici (1 : ℝ) ×ˢ closedBall u 1 := by
    unfold S
    rw [closure_prod_eq, closure_Ioi, closure_ball u one_ne_zero]
  have hne := hn u (mem_closedBall_self zero_le_one)
  have hc : ContinuousAt (polarTraceMap e lam mu τ j T u) (1,u) :=
    ((continuousAt_radialDerivative_transportedPolarDisplacement e lam mu τ j hm hl T u hne).smul
      continuousAt_const).add
      ((continuousAt_axisDerivative_transportedPolarDisplacement e lam mu τ j hm hl T u hne).clm_comp
        continuousAt_const)
  have hmem : closure S ∈ 𝓝[Set.Ici (1 : ℝ) ×ˢ (Set.univ : Set E)] (1,u) := by
    rw [hcl]
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (continuous_snd.continuousAt.preimage_mem_nhds (closedBall_mem_nhds u zero_lt_one))]
      with p hp hp'
    exact ⟨hp.1, hp'⟩
  refine HasFDerivWithinAt.mono_of_mem_nhdsWithin ?_ hmem
  refine hasFDerivWithinAt_closure_of_tendsto_fderiv ?_
    ((convex_Ioi _).prod (convex_ball u 1)) (isOpen_Ioi.prod isOpen_ball) ?_ ?_
  · intro p hp
    exact ((contDiffAt_transportedPolarDisplacement e lam mu τ j hm hl T u p.2
      (hn _ (ball_subset_closedBall hp.2)) p.1 hp.1).differentiableAt
        (by simp)).differentiableWithinAt
  · intro p hp
    rw [hcl] at hp
    exact (polar_cont e lam mu τ j hm hl T u p hp.1 (hn _ hp.2)).continuousWithinAt
  · apply (hc.tendsto.mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [self_mem_nhdsWithin] with p hp
    apply ContinuousLinearMap.ext
    intro w
    exact (fderiv_transportedPolarDisplacement_apply e lam mu τ j hm hl T u p.2
      (hn _ (ball_subset_closedBall hp.2)) p.1 hp.1 w.1 w.2).symm

include hm hl in
private theorem polarTraceMap_apply_boundary (x w : Vector 3)
    (hx : ∑ i, (e.normalized x i) ^ 2 = 1)
    (hT : T (WithLp.toLp 2 (sphereDirection 0 0)) = normalizedEuclidean e x) :
    let v := normalizedEuclidean e x
    polarTraceMap e lam mu τ j T v (1,v) (fderiv ℝ (cartesianPolarCoordinates e) x w) =
      (exteriorBoundaryGradient e lam mu τ v).mulVec w j := by
  intro v
  let dp := fderiv ℝ (cartesianPolarCoordinates e) x w
  have hv : ‖v‖ = 1 := congrArg Prod.fst (cartesianPolarCoordinates_at_boundary e x hx)
  let R := T.trans (directionFrameTransport v v)
  have hR : R (WithLp.toLp 2 (sphereDirection 0 0)) = v := by
    change directionFrameTransport v v (T (WithLp.toLp 2 (sphereDirection 0 0))) = v
    rw [hT, directionFrameTransport_eq v v rfl]
  have hrad := polarBeltRadialDerivative_eq_boundary e lam mu τ j hm hl v hv R hR
  change polarBeltRadialDerivative (transportedDirectionResponse e lam mu τ j T v v) 1 = _ at hrad
  have haxis := fderiv_axis_transportedPolarDisplacement_boundary_apply e lam mu τ j hm hl x w hx T hT
  change fderiv ℝ (transportedPolarDisplacement e lam mu τ j T v 1) v dp.2 = _ at haxis
  have hd : dp.1 = reciprocalDirection e v ⬝ᵥ w :=
    fderiv_cartesianPolarCoordinates_fst_at_boundary e x w hx
  change polarBeltRadialDerivative (transportedDirectionResponse e lam mu τ j T v v) 1 * dp.1 +
    fderiv ℝ (transportedPolarDisplacement e lam mu τ j T v 1) v dp.2 = _
  rw [hrad, haxis, show e.denormalized v.ofLp = x from e.denormalized_normalized x,
    exteriorBoundaryGradient, Matrix.add_mulVec, Matrix.vecMulVec_mulVec, ← hd]
  simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, op_smul_eq_mul, dp, v]
  ring

include hm hl in
/-- Full exterior one-sided derivative, including tangential approaches. -/
theorem hasFDerivWithinAt_angular_exterior (x : Vector 3)
    (hx : ∑ i, (e.normalized x i) ^ 2 = 1) :
    HasFDerivWithinAt (fun y => angularDisplacement e lam mu τ y j)
      ((ContinuousLinearMap.proj j).comp
        (exteriorBoundaryGradient e lam mu τ (normalizedEuclidean e x)).toLin'.toContinuousLinearMap)
      {y | 1 ≤ (cartesianPolarCoordinates e y).1} x := by
  let v := normalizedEuclidean e x
  have he := cartesianPolarCoordinates_at_boundary e x hx
  have hv : ‖v‖ = 1 := congrArg Prod.fst he
  obtain ⟨R, hR⟩ := exists_polarFrame v hv
  have hp := hasFDerivWithinAt_polarTrace e lam mu τ j hm hl R v hv
  have hne : normalizedEuclidean e x ≠ 0 := norm_ne_zero_iff.mp (hv.trans_ne one_ne_zero)
  have hd := ((contDiffOn_cartesianPolarCoordinates e).contDiffAt
    ((isOpen_normalizedEuclidean_ne_zero e).mem_nhds hne)).differentiableAt (by simp)
  let S := {y | 1 ≤ (cartesianPolarCoordinates e y).1}
  have hmap : Set.MapsTo (cartesianPolarCoordinates e) S
      (Set.Ici (1 : ℝ) ×ˢ (Set.univ : Set E)) := fun _ hy => ⟨hy, Set.mem_univ _⟩
  have hxS : x ∈ S := by simp [S, he]
  have hp' : HasFDerivWithinAt (Function.uncurry (transportedPolarDisplacement e lam mu τ j R v))
      (polarTraceMap e lam mu τ j R v (1,v)) (Set.Ici (1 : ℝ) ×ˢ Set.univ)
      (cartesianPolarCoordinates e x) := by rw [he]; exact hp
  have hcomp := hp'.comp x hd.hasFDerivAt.hasFDerivWithinAt hmap
  have hder : (polarTraceMap e lam mu τ j R v (1,v)).comp
      (fderiv ℝ (cartesianPolarCoordinates e) x) = (ContinuousLinearMap.proj j).comp
        (exteriorBoundaryGradient e lam mu τ v).toLin'.toContinuousLinearMap :=
    by
      apply ContinuousLinearMap.ext
      intro w
      exact polarTraceMap_apply_boundary e lam mu τ j hm hl R x w hx hR
  rw [hder] at hcomp
  exact hcomp.congr' (fun y hy => angularDisplacement_eq_transportedPolarCoordinates
    e lam mu τ j hm hl R v hv hR y hy) hxS

end LeanSolid.Elastostatics.Eshelby
