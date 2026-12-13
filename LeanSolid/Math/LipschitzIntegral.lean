module

public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! Tangential integration on flat sections, without C¹ regularity of the graph shear. -/
public section
open MeasureTheory Set
open scoped NNReal
namespace LeanSolid.Math

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {μ : Measure E} [Measure.IsAddHaarMeasure μ] {K : ℝ≥0}

theorem integral_lipschitz_partial_zero {f : E → ℝ} (hf : LipschitzWith K f)
    (hc : HasCompactSupport f) (v : E) :
    (∫ x, fderiv ℝ f x v ∂μ) = 0 := by
  have h := LipschitzWith.integral_lineDeriv_mul_eq (μ := μ)
    (LipschitzWith.const (1 : ℝ)) hf hc (-v)
  have hz (x : E) : lineDeriv ℝ (fun _ : E => (1 : ℝ)) x (-v) = 0 := by
    rw [(differentiableAt_const _).lineDeriv_eq_fderiv]
    simp
  simp only [hz, zero_mul, integral_zero, neg_neg, mul_one] at h
  refine Eq.trans (integral_congr_ae ?_) h.symm
  filter_upwards [hf.ae_differentiableAt_of_real (μ := μ)] with x hx
  exact hx.lineDeriv_eq_fderiv.symm

/-- Fubini on horizontal slices. The derivative of the height is used only
almost everywhere, so corners of the epigraph are allowed. -/
theorem integral_lipschitz_shear_tangent {g : E → ℝ} (hg : LipschitzWith K g)
    {f : E × ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (v : E) (ν : Measure ℝ) [SigmaFinite ν]
    (hi : Integrable (fun z : E × ℝ =>
      fderiv ℝ f (z.1, z.2 + g z.1) (v, fderiv ℝ g z.1 v)) (μ.prod ν)) :
    (∫ z : E × ℝ, fderiv ℝ f (z.1, z.2 + g z.1) (v, fderiv ℝ g z.1 v) ∂μ.prod ν) = 0 := by
  obtain ⟨C, hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hf one_ne_zero
  rw [integral_prod_symm _ hi]
  suffices he : ∀ t : ℝ,
      (∫ y, fderiv ℝ f (y, t + g y) (v, fderiv ℝ g y v) ∂μ) = 0 by
    simp only [he, integral_zero]
  intro t
  let F : E → ℝ := fun y => f (y, t + g y)
  have hF : HasCompactSupport F := by
    apply HasCompactSupport.intro (hc.image continuous_fst)
    intro y hy
    by_contra hne
    exact hy ⟨(y, t + g y), subset_tsupport f hne, rfl⟩
  have hl : LipschitzWith (C * max 1 (0 + K)) F :=
    hC.comp (LipschitzWith.id.prodMk ((LipschitzWith.const t).add hg))
  refine Eq.trans (integral_congr_ae ?_) (integral_lipschitz_partial_zero hl hF v)
  filter_upwards [hg.ae_differentiableAt_of_real (μ := μ)] with y hy
  have d := ((hf.differentiable one_ne_zero (y, t + g y)).hasFDerivAt.comp y
    ((hasFDerivAt_id (𝕜 := ℝ) y).prodMk (hy.hasFDerivAt.const_add t))).fderiv
  exact (congrArg (fun A : E →L[ℝ] ℝ => A v) d).symm

end LeanSolid.Math
