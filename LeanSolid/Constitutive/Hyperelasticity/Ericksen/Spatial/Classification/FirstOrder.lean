module

public import LeanSolid.Constitutive.Hyperelasticity.Ericksen.Spatial.Classification.Coefficients
import LeanSolid.Math.Calculus.Theorems
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section
namespace LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial.Classification

open LeanSolid.Math LeanSolid.ContinuumMechanics
open LeanSolid.ContinuumMechanics.Hyperelasticity
open scoped Matrix

variable {D : Set V} {c : V → Mat} {x : V} {a : Mat}

open Filter
open scoped Topology ContDiff

theorem invariant_gradients (ha : a.PosDef) :
    invariantGradient a (Pi.single 0 1) = 1 ∧
    invariantGradient a (Pi.single 1 1) = a.trace • (1 : Mat) - a ∧
    invariantGradient a (Pi.single 2 1) = a.det • a⁻¹ := by
  have hadj : a.adjugate = a.det • a⁻¹ := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv, smul_smul, mul_inv_cancel₀ ha.det_pos.ne',
      one_smul]
  simp [invariantGradient, pos_transpose ha, hadj, pos_transpose ha.inv]

theorem det_multiplier (ha : a.PosDef) :
    invariantGradient a (Pi.single 2 1) * a = a.det • (1 : Mat) := by
  rw [(invariant_gradients ha).2.2, Matrix.smul_mul,
    Matrix.nonsing_inv_mul a (isUnit_iff_ne_zero.mpr ha.det_pos.ne')]

theorem flux_det (ha : a.PosDef) :
    fluxCoeff a 2 = (densityRatio a * a.det) • (1 : Mat) := by
  rw [fluxCoeff, det_multiplier ha, smul_smul]

theorem flux_trace (ha : a.PosDef) : fluxCoeff a 0 = densityRatio a • a := by
  rw [fluxCoeff, (invariant_gradients ha).1, Matrix.one_mul]

theorem divergence_congr {f g : V → Mat} (h : f =ᶠ[𝓝 x] g) :
    tensorDivergence f x = tensorDivergence g x := by
  funext i
  apply Finset.sum_congr rfl
  intro j _
  exact partial_congr_at (f := fun y => f y i j) (g := fun y => g y i j)
    (h.mono fun _ e => congrArg (fun M : Mat => M i j) e) j

theorem divergence_diagonal (f : V → ℝ) (x : V) :
    tensorDivergence (fun y => f y • (1 : Mat)) x = coordinateGradient f x := by
  funext i
  unfold tensorDivergence
  rw [Finset.sum_eq_single i]
  · simp [Matrix.smul_apply]
  · intro j _ hji
    simp [Matrix.smul_apply, Matrix.one_apply_ne hji.symm, partial_const]
  · simp

theorem flux_div_zero (h : IsAdmissibleOn D c) (hx : x ∈ D) (n : Fin 3) :
    tensorDivergence (fun y => fluxCoeff (c y) n) x = 0 :=
  ((paper_coefficients_iff h.1 hx).mp (fun W hw => h.2.2 W hw x hx)).1 n

theorem density_det_gradient (h : IsAdmissibleOn D c) (hx : x ∈ D) :
    coordinateGradient (fun y => densityRatio (c y) * (c y).det) x = 0 := by
  have he : (fun y => fluxCoeff (c y) 2) =ᶠ[𝓝 x]
      (fun y => (densityRatio (c y) * (c y).det) • (1 : Mat)) :=
    eventually_of_mem (h.1.1.mem_nhds hx) fun y hy => flux_det (h.1.2.1 y hy)
  rw [← divergence_diagonal, ← divergence_congr he]
  exact flux_div_zero h hx 2

theorem density_diff (hc : IsMetricOn D c) (hx : x ∈ D) :
    DifferentiableAt ℝ (fun y => densityRatio (c y)) x :=
  (det_diff hc hx).sqrt (hc.2.1 x hx).det_pos.ne'

theorem density_square (ha : a.PosDef) : densityRatio a * densityRatio a = a.det :=
  Real.mul_self_sqrt ha.det_pos.le

theorem partial_cube {f : V → ℝ} (hf : DifferentiableAt ℝ f x) (i : Fin 3) :
    partialDeriv (fun y => f y * f y * f y) i x = 3 * f x ^ 2 * partialDeriv f i x := by
  have hsq : DifferentiableAt ℝ (fun y => f y * f y) x := hf.mul hf
  rw [partial_mul_at hsq hf, partial_mul_at hf hf]
  ring

theorem det_gradient_zero (h : IsAdmissibleOn D c) (hx : x ∈ D) :
    coordinateGradient (fun y => (c y).det) x = 0 := by
  let d := fun y => (c y).det
  let t := fun y => densityRatio (c y) * d y
  have hd : DifferentiableAt ℝ d x := det_diff h.1 hx
  have ht : DifferentiableAt ℝ t x := (density_diff h.1 hx).mul hd
  have he : (fun y => d y * d y * d y) =ᶠ[𝓝 x] (fun y => t y * t y) := by
    filter_upwards [h.1.1.mem_nhds hx] with y hy
    have hρ : densityRatio (c y) * densityRatio (c y) = d y :=
      density_square (h.1.2.1 y hy)
    unfold t
    rw [mul_mul_mul_comm, hρ, mul_assoc]
  funext i
  have hz : partialDeriv t i x = 0 := congrFun (density_det_gradient h hx) i
  have hp : 0 < 3 * d x ^ 2 :=
    mul_pos (by norm_num) (pow_pos (h.1.2.1 x hx).det_pos _)
  have hr := partial_congr_at he i
  rw [partial_cube hd, partial_mul_at ht ht, hz, mul_zero, add_zero] at hr
  exact (mul_eq_zero.mp hr).resolve_left hp.ne'

theorem density_gradient_zero (h : IsAdmissibleOn D c) (hx : x ∈ D) :
    coordinateGradient (fun y => densityRatio (c y)) x = 0 := by
  let ρ := fun y => densityRatio (c y)
  have hd : DifferentiableAt ℝ ρ x := density_diff h.1 hx
  have he : (fun y => ρ y * ρ y) =ᶠ[𝓝 x] (fun y => (c y).det) :=
    eventually_of_mem (h.1.1.mem_nhds hx) fun y hy => density_square (h.1.2.1 y hy)
  funext i
  have hz : partialDeriv (fun y => (c y).det) i x = 0 := congrFun (det_gradient_zero h hx) i
  have e := (partial_congr_at he i).trans hz
  rw [partial_mul_at hd hd, ← two_mul, ← mul_assoc] at e
  have hp : 0 < 2 * ρ x := mul_pos (by norm_num) (density_pos (h.1.2.1 x hx))
  exact (mul_eq_zero.mp e).resolve_left hp.ne'

theorem divergence_density (h : IsAdmissibleOn D c) (hx : x ∈ D) :
    tensorDivergence (fun y => densityRatio (c y) • c y) x =
      densityRatio (c x) • tensorDivergence c x := by
  funext i
  simp only [tensorDivergence, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hz : partialDeriv (fun y => densityRatio (c y)) j x = 0 :=
    congrFun (density_gradient_zero h hx) j
  rw [partial_mul_at (density_diff h.1 hx) (metric_diff h.1 hx i j), hz, mul_zero, add_zero]

theorem metric_div_zero (h : IsAdmissibleOn D c) (hx : x ∈ D) :
    tensorDivergence c x = 0 := by
  have he : (fun y => fluxCoeff (c y) 0) =ᶠ[𝓝 x] (fun y => densityRatio (c y) • c y) :=
    eventually_of_mem (h.1.1.mem_nhds hx) fun y hy => flux_trace (h.1.2.1 y hy)
  have hz := flux_div_zero h hx 0
  rw [divergence_congr he, divergence_density h hx] at hz
  exact (smul_eq_zero.mp hz).resolve_left (density_pos (h.1.2.1 x hx)).ne'

theorem mixed_det_trace (hc : IsMetricOn D c) (hx : x ∈ D) :
    mixedTerm c x 2 0 + mixedTerm c x 0 2 =
      (c x).det • coordinateGradient (fun y => (c y).trace) x +
      (c x).mulVec (coordinateGradient (fun y => (c y).det) x) := by
  unfold mixedTerm
  rw [det_multiplier (hc.2.1 x hx), Matrix.smul_mulVec, Matrix.one_mulVec,
    (invariant_gradients (hc.2.1 x hx)).1, Matrix.one_mul]
  rfl

theorem div_trace_zero (h : IsAdmissibleOn D c) (hx : x ∈ D) :
    tensorDivergence c x = 0 ∧ coordinateGradient (fun y => (c y).trace) x = 0 := by
  refine ⟨metric_div_zero h hx, ?_⟩
  have hz := ((paper_coefficients_iff h.1 hx).mp (fun W hw => h.2.2 W hw x hx)).2 2 0
  rw [mixed_det_trace h.1 hx, det_gradient_zero h hx, Matrix.mulVec_zero, add_zero] at hz
  exact (smul_eq_zero.mp hz).resolve_left (h.1.2.1 x hx).det_pos.ne'

end LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial.Classification
