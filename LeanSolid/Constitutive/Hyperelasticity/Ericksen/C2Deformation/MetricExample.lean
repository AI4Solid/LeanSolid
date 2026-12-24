module

public import LeanSolid.Constitutive.Hyperelasticity.Ericksen.C2Deformation.Inverse
import LeanSolid.Constitutive.Hyperelasticity.Ericksen.Spatial.Representation.Finite.Homogeneous
import LeanSolid.Math.Calculus.Theorems
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A C2 inverse chart whose metric lacks a second derivative -/

@[expose] public section

noncomputable section
namespace LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial

open LeanSolid.Math LeanSolid.ContinuumMechanics
open LeanSolid.ContinuumMechanics.Hyperelasticity
open Spatial.Representation.Finite
open scoped ContDiff Matrix.Norms.Operator Topology Matrix
open Filter

private theorem positive_cube_c2 : ContDiff ℝ 2 (fun t : ℝ => (max t 0)^3) := by
  have hs : Scales (3 : ℝ) (fun t : ℝ => (max t 0)^3) := by
    intro a ha t
    have h : max (a*t) 0 = a * max t 0 := by
      by_cases ht : t ≤ 0
      · rw [max_eq_right ht, mul_zero, max_eq_right (mul_nonpos_of_nonneg_of_nonpos ha.le ht)]
      · rw [max_eq_left (le_of_not_ge ht), max_eq_left (mul_nonneg ha.le (le_of_not_ge ht))]
    change (max (a*t) 0)^3 = a ^ (3 : ℝ) * (max t 0)^3
    rw [h, mul_pow, show (3:ℝ) = (3:ℕ) by norm_num, Real.rpow_natCast]
  exact hs.regular (by norm_num) (fun t ht => by
    rcases lt_or_gt_of_ne ht with ht | ht
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [gt_mem_nhds ht] with y hy
      simp [max_eq_right hy.le]
    · refine (show ContDiffAt ℝ ∞ (fun t : ℝ => t ^ 3) t by fun_prop).congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds ht] with y hy
      simp [max_eq_left hy.le]) 2 (by norm_num)

private def bendScalar (t : ℝ) : ℝ := t + (max t 0)^3

private theorem bendScalar_c2 : ContDiff ℝ 2 bendScalar :=
  contDiff_id.add positive_cube_c2

private theorem bendScalar_deriv :
    deriv bendScalar = fun t => 1 + 3*(max t 0)^2 := by
  apply Continuous.ext_on (dense_compl_singleton (0 : ℝ))
    (bendScalar_c2.continuous_deriv (by norm_num)) (by fun_prop)
  intro t ht
  have hne : t ≠ 0 := ht
  rcases lt_or_gt_of_ne hne with hn | hp
  · have he : bendScalar =ᶠ[𝓝 t] id := by
      filter_upwards [gt_mem_nhds hn] with y hy
      simp [bendScalar, max_eq_right hy.le]
    rw [he.deriv_eq]
    simp [max_eq_right hn.le]
  · have he : bendScalar =ᶠ[𝓝 t] fun y => y + y^3 := by
      filter_upwards [lt_mem_nhds hp] with y hy
      simp [bendScalar, max_eq_left hy.le]
    rw [he.deriv_eq]
    simp [max_eq_left hp.le]

private theorem bendScalar_deriv_deriv :
    deriv (deriv bendScalar) = fun t => 6*max t 0 := by
  have h : ContDiff ℝ 1 (deriv bendScalar) := bendScalar_c2.deriv'
  apply Continuous.ext_on (dense_compl_singleton (0 : ℝ)) h.continuous_deriv_one (by fun_prop)
  intro t ht
  have hne : t ≠ 0 := ht
  rcases lt_or_gt_of_ne hne with hn | hp
  · have he : deriv bendScalar =ᶠ[𝓝 t] fun _ => 1 := by
      filter_upwards [gt_mem_nhds hn] with y hy
      simp [bendScalar_deriv, max_eq_right hy.le]
    rw [he.deriv_eq]
    simp [max_eq_right hn.le]
  · have he : deriv bendScalar =ᶠ[𝓝 t] fun y => 1 + 3*y^2 := by
      filter_upwards [lt_mem_nhds hp] with y hy
      simp [bendScalar_deriv, max_eq_left hy.le]
    rw [he.deriv_eq]
    simp [max_eq_left hp.le, show (6:ℝ)*t = 3*(2*t) by ring]

private theorem bendScalar_deriv_not_c2 : ¬ ContDiffAt ℝ 2 (deriv bendScalar) 0 := by
  intro h
  have hd : DifferentiableAt ℝ (fun t : ℝ => 6 * max t 0) 0 := by
    rw [← bendScalar_deriv_deriv]
    exact ((h.fderiv_right (m := 1) (by norm_num)).clm_apply
      (contDiffAt_const (c := (1 : ℝ)))).differentiableAt one_ne_zero
  have he : (fun t : ℝ => (1/3 : ℝ) * (6 * max t 0) - t) = abs := by
    funext t
    rcases le_total t 0 with ht | ht
    · rw [max_eq_right ht, abs_of_nonpos ht]; ring
    · rw [max_eq_left ht, abs_of_nonneg ht]; ring
  apply not_differentiableAt_abs_zero
  rw [← he]
  exact (hd.const_mul _).sub differentiableAt_fun_id

private def bend (Y : V) : V := ![bendScalar (Y 0), Y 1, Y 2]

private theorem bend_gradient (Y : V) :
    deformationGradient bend Y = Matrix.diagonal ![deriv bendScalar (Y 0), 1, 1] := by
  have hd := (bendScalar_c2.differentiable (by norm_num) (Y 0)).hasDerivAt
  have h := (HasDerivAt.comp_hasFDerivAt (𝕜 := ℝ) (f := fun u : V => u 0) Y hd (hasFDerivAt_apply 0 Y)).fderiv
  have hpart (j : Fin 3) : partialDeriv (fun X : V => bendScalar (X 0)) j Y =
      deriv bendScalar (Y 0) * (Pi.single j (1 : ℝ) : V) 0 := by
    change fderiv ℝ (bendScalar ∘ fun X : V => X 0) Y (Pi.single j 1) = _
    rw [h]
    rfl
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [deformationGradient, bend, hpart, partial_coord]

private theorem bend_deformation : IsDeformationC2On Set.univ bend := by
  constructor
  · apply ContDiff.contDiffOn
    apply contDiff_pi.mpr
    intro j
    have h := bendScalar_c2.comp (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 0)
    fin_cases j <;> simp [bend] <;> first | exact h | fun_prop
  · intro Y _
    rw [jacobian, bend_gradient, Matrix.det_diagonal, Fin.prod_univ_three, bendScalar_deriv]
    simp
    positivity

private theorem bend_injective : Function.Injective bend := by
  have hmono : StrictMono bendScalar := strictMono_of_deriv_pos fun t => by
    rw [bendScalar_deriv]
    positivity
  intro Y Z h
  have he (i : Fin 3) := congrFun h i
  funext i
  fin_cases i
  · exact hmono.injective (he 0)
  · exact he 1
  · exact he 2

private theorem bend_metric_not_c2 :
    ¬ ContDiffAt ℝ 2 (fun x => spatialMetric bend x 0 0) 0 := by
  intro h
  let L : ℝ →L[ℝ] V := (ContinuousLinearMap.id ℝ ℝ).smulRight (Pi.single 0 (1 : ℝ) : V)
  have hn : L 0 = 0 := map_zero _
  have he : (fun t => spatialMetric bend (L t) 0 0) = fun t => (deriv bendScalar t)^2 := by
    funext t
    have ht : L t 0 = t := by simp [L]
    simp [spatialMetric, rightCauchyGreen, bend_gradient,
      ht, pow_two]
  have hc : ContDiffAt ℝ 2 (fun t => spatialMetric bend (L t) 0 0) 0 := by
    have h' : ContDiffAt ℝ 2 (fun x => spatialMetric bend x 0 0) (L 0) := hn.symm ▸ h
    exact h'.comp 0 L.contDiff.contDiffAt
  rw [he] at hc
  have hp (t : ℝ) : 0 < deriv bendScalar t := by rw [bendScalar_deriv]; positivity
  apply bendScalar_deriv_not_c2
  exact ((hc.sqrt (pow_ne_zero _ (hp 0).ne')).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t => (Real.sqrt_sq (hp t).le).symm))

theorem exists_inverse_chart_c2_metric_not_c2 :
    ∃ (U : Set V) (χ ψ : V → V), IsDeformationC2On U χ ∧ IsInverseChartC2 U χ ψ ∧
      (0 : V) ∈ χ '' U ∧
      ¬ ContDiffAt ℝ 2 (fun x => spatialMetric ψ x 0 0) 0 := by
  let U := bend '' Set.univ
  let χ := Function.invFunOn bend Set.univ
  have hp : IsInverseChartC2 Set.univ bend χ :=
    inverse_chart_c2_of_injOn isOpen_univ bend_deformation bend_injective.injOn
  have he : χ '' U = Set.univ := by
    ext Y
    constructor
    · exact fun _ => Set.mem_univ _
    · intro hY
      exact ⟨bend Y, Set.mem_image_of_mem bend hY, hp.2.2.1.1 hY⟩
  have hd : IsDeformationC2On U χ := by
    refine ⟨hp.2.2.2, ?_⟩
    rintro _ ⟨Y, hy, rfl⟩
    rw [jacobian, inverse_gradient_c2 bend_deformation hp hy, Matrix.det_nonsing_inv,
      Ring.inverse_eq_inv]
    exact inv_pos.mpr (bend_deformation.2 Y hy)
  have hq : IsInverseChartC2 U χ bend := by
    refine ⟨hp.2.1, ?_, ?_, ?_⟩ <;> rw [he]
    · exact isOpen_univ
    · exact hp.2.2.1.symm
    · exact bend_deformation.1
  refine ⟨U, χ, bend, hd, hq, ?_, bend_metric_not_c2⟩
  rw [he]
  trivial

end LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial
