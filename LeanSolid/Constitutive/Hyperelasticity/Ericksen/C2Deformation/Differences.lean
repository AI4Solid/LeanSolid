module

public import LeanSolid.Constitutive.Hyperelasticity.Ericksen.C2Deformation.Extrema
import LeanSolid.Math.Calculus.Theorems
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Finite differences of twice differentiable harmonic maps -/

@[expose] public section

noncomputable section
namespace LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen

open LeanSolid.Math LeanSolid.ContinuumMechanics
open LeanSolid.ContinuumMechanics.Hyperelasticity
open Spatial.Representation.Finite
open scoped ContDiff Matrix.Norms.Operator Topology Matrix
open Filter

theorem partial_translate {f : V → ℝ} {X d : V}
    (hf : DifferentiableAt ℝ f (X+d)) (k : Fin 3) :
    partialDeriv (fun Y => f (Y+d)) k X = partialDeriv f k (X+d) := by
  have h := hf.hasFDerivAt.comp X ((hasFDerivAt_id X).add_const d)
  unfold partialDeriv
  rw [show (fun Y => f (Y+d)) = f ∘ (fun Y => id Y+d) from rfl, h.fderiv]
  rfl

theorem laplacian_translate {f : V → ℝ} {X d : V}
    (hf : ContDiffAt ℝ 2 f (X+d)) :
    laplacian (fun Y => f (Y+d)) X = laplacian f (X+d) := by
  apply Finset.sum_congr rfl
  intro k _
  have ht : ContinuousAt (fun Y : V => Y+d) X := by fun_prop
  have he : partialDeriv (fun Y => f (Y+d)) k =ᶠ[𝓝 X]
      fun Y => partialDeriv f k (Y+d) := by
    filter_upwards [ht.eventually (hf.eventually (by norm_num))] with Y hY
    exact partial_translate (hY.differentiableAt (by norm_num)) k
  rw [partial_congr_at he k, partial_translate (partial_diff_at hf k) k]

/-- Forward difference quotient of f at X with step h along Cartesian axis j. -/
def cartesianDifference (f : V → ℝ) (j : Fin 3) (h : ℝ) (X : V) :=
  (f (cartesianLine X j h) - f X) / h

theorem cartesianDifference_eq (f : V → ℝ) (j : Fin 3) (h : ℝ) :
    cartesianDifference f j h =
      fun X => h⁻¹ * f (X + h • (Pi.single j 1 : V)) - h⁻¹ * f X := by
  funext X
  simp only [cartesianDifference, cartesianLine, div_eq_mul_inv]
  ring

theorem partial_cartesianDifference {f : V → ℝ} {X : V} {j : Fin 3} {h : ℝ}
    (h₀ : DifferentiableAt ℝ f X) (h₁ : DifferentiableAt ℝ f (cartesianLine X j h))
    (k : Fin 3) :
    partialDeriv (cartesianDifference f j h) k X = cartesianDifference (partialDeriv f k) j h X := by
  have ht : DifferentiableAt ℝ (fun Y => f (Y + h • (Pi.single j 1 : V))) X :=
    h₁.comp X ((hasFDerivAt_id X).add_const _).differentiableAt
  rw [cartesianDifference_eq, partial_linear_sub_at _ _ ht h₀, partial_translate h₁,
    cartesianDifference_eq]

theorem harmonic_cartesianDifference {f : V → ℝ} {X : V} {j : Fin 3} {h : ℝ}
    (h₀ : ContDiffAt ℝ 2 f X) (h₁ : ContDiffAt ℝ 2 f (cartesianLine X j h))
    (hz : laplacian f X = 0) (hz' : laplacian f (cartesianLine X j h) = 0) :
    ContDiffAt ℝ 2 (cartesianDifference f j h) X ∧ laplacian (cartesianDifference f j h) X = 0 := by
  let d : V := h • (Pi.single j 1 : V)
  have ht : ContDiffAt ℝ 2 (fun Y => f (Y+d)) X :=
    h₁.comp X (contDiffAt_id.add contDiffAt_const)
  rw [cartesianDifference_eq]
  refine ⟨(contDiffAt_const.mul ht).sub (contDiffAt_const.mul h₀), ?_⟩
  rw [laplacian_linear_sub_at _ _ ht h₀, laplacian_translate h₁, hz]
  change h⁻¹ * laplacian f (cartesianLine X j h) - h⁻¹ * 0 = 0
  rw [hz', mul_zero, sub_self]

theorem dist_cartesianLine (X : V) (j : Fin 3) (t : ℝ) :
    dist (cartesianLine X j t) X = |t| := by
  rw [dist_eq_norm]
  simp [cartesianLine, norm_smul, Pi.norm_single, Real.norm_eq_abs]

theorem cartesianDifference_eq_partial {f : V → ℝ} {U : Set V} {X : V}
    {j : Fin 3} {h : ℝ} (hh : 0 < h) (ho : IsOpen U)
    (hf : DifferentiableOn ℝ f U)
    (hline : ∀ t ∈ Set.Icc 0 h, cartesianLine X j t ∈ U) :
    ∃ t ∈ Set.Ioo 0 h,
      cartesianDifference f j h X = partialDeriv f j (cartesianLine X j t) := by
  have hD (t : ℝ) (ht : t ∈ Set.Icc 0 h) : DifferentiableAt ℝ f (cartesianLine X j t) :=
    hf.differentiableAt (ho.mem_nhds (hline t ht))
  have hd (t : ℝ) (ht : t ∈ Set.Icc 0 h) :
      DifferentiableAt ℝ (f ∘ cartesianLine X j) t :=
    ((hD t ht).hasFDerivAt.comp_hasDerivAt t (cartesianLine_hasDeriv X j t)).differentiableAt
  obtain ⟨t, ht, he⟩ := exists_deriv_eq_slope _ hh
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (Set.Ioo_subset_Icc_self ht)).differentiableWithinAt)
  refine ⟨t, ht, ?_⟩
  rw [deriv_cartesianLine (hD t (Set.Ioo_subset_Icc_self ht))] at he
  simpa [cartesianDifference, Function.comp_apply, cartesianLine] using he.symm

theorem cartesianDifference_uniform {U : Set V} {f : V → ℝ} {X : V} {r : ℝ}
    (hr : 0 < r) (ho : IsOpen U) (he : Metric.closedBall X (r+r) ⊆ U)
    (hf : DifferentiableOn ℝ f U) (j : Fin 3) (hd : ContinuousOn (partialDeriv f j) U)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ Y ∈ Metric.closedBall X r,
      |cartesianDifference f j h Y - partialDeriv f j Y| < ε := by
  have hu := (isCompact_closedBall X (r+r)).uniformContinuousOn_of_continuous (hd.mono he)
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.mp hu ε hε
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (lt_min hr hδ))] with h hh hsmall Y hy
  have hline (t : ℝ) (ht : t ∈ Set.Icc 0 h) : cartesianLine Y j t ∈ Metric.closedBall X (r+r) := by
    apply Metric.mem_closedBall.mpr
    calc
      dist (cartesianLine Y j t) X ≤ dist (cartesianLine Y j t) Y + dist Y X := dist_triangle _ _ _
      _ ≤ r+r := by
        rw [dist_cartesianLine, abs_of_nonneg ht.1]
        exact add_le_add (ht.2.trans (lt_min_iff.mp hsmall).1.le) hy
  obtain ⟨t, ht, hval⟩ := cartesianDifference_eq_partial hh ho hf
    (fun t ht => he (hline t ht))
  rw [hval, ← Real.dist_eq]
  apply hu _ (hline t (Set.Ioo_subset_Icc_self ht)) _ (Metric.closedBall_subset_closedBall (by linarith) hy)
  rw [dist_cartesianLine, abs_of_pos ht.1]
  exact ht.2.trans (lt_min_iff.mp hsmall).2

end LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen
