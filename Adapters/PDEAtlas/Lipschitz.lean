/-
Copyright (c) 2026 PDEAtlas Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PDEAtlas Team

Adapted for LeanSolid from PDEAtlas IntegrationByParts/Epigraph and HalfSpace.
The height is Lipschitz. Use Rademacher on slices and a bounded measurable weight.
-/
import LeanSolid.Math.LipschitzIntegral
import PDE.Analysis.Calculus.IntegrationByParts.Epigraph
import Mathlib.Analysis.Calculus.FDeriv.Measurable

open MeasureTheory Measure Set
open scoped NNReal
namespace LeanSolid.PDEAtlas

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [IsAddHaarMeasure μ] {K : ℝ≥0}

theorem integral_epigraph_lipschitz {g : E → ℝ} (hg : LipschitzWith K g)
    {f : E × ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (v : E) (r : ℝ) :
    ∫ z in {z | g z.1 < z.2}, fderiv ℝ f z (v, r) ∂μ.prod volume =
      ∫ y, (fderiv ℝ g y v - r) * f (y, g y) ∂μ := by
  let S := Homeomorph.graphShear g hg.continuous
  let ν : Measure ℝ := volume.restrict (Ioi 0)
  let D := fun (w : E × ℝ) (z : E × ℝ) => fderiv ℝ f (S z) w
  let a := fun y => fderiv ℝ g y v - r
  have hi (w : E × ℝ) : Integrable (D w) (μ.prod ν) :=
    (((hf.continuous_fderiv one_ne_zero).clm_apply
      (continuous_const (y := w))).comp S.continuous).integrable_of_hasCompactSupport
        ((hc.fderiv_apply ℝ w).comp_isClosedEmbedding S.isClosedEmbedding)
  have hn : Integrable (fun z => a z.1 * D (0, 1) z) (μ.prod ν) := by
    apply (hi (0, 1)).bdd_mul (c := (K : ℝ) * ‖v‖ + ‖r‖)
    · exact (((measurable_fderiv_apply_const ℝ g v).sub measurable_const).comp
        measurable_fst).aestronglyMeasurable
    · filter_upwards with z
      exact (norm_sub_le _ _).trans (add_le_add_left
        (((fderiv ℝ g z.1).le_opNorm v).trans
          (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hg) (norm_nonneg v))) _)
  have he (z : E × ℝ) :
      D (v, r) z + a z.1 * D (0, 1) z = D (v, fderiv ℝ g z.1 v) z := by
    have hv : (v, r) + a z.1 • ((0, 1) : E × ℝ) = (v, fderiv ℝ g z.1 v) := by
      ext <;> simp [a]
    unfold D
    rw [← smul_eq_mul, ← map_smul, ← map_add, hv]
  have ht : (∫ z, D (v, r) z + a z.1 * D (0, 1) z ∂μ.prod ν) = 0 := by
    simp_rw [he]
    apply LeanSolid.Math.integral_lipschitz_shear_tangent hg hf hc
    have h := (hi (v, r)).add hn
    simp only [Pi.add_def, he] at h
    exact h
  have hs (y : E) : ∫ t in Ioi 0, D (0, 1) (y, t) = -f (y, g y) := by
    let F : ℝ → ℝ := fun t => f (y, t + g y)
    have hF : ContDiff ℝ 1 F :=
      hf.comp (contDiff_const.prodMk (contDiff_id.add contDiff_const))
    have hsc : HasCompactSupport F := by
      apply HasCompactSupport.intro ((hc.comp_isClosedEmbedding S.isClosedEmbedding).image continuous_snd)
      intro t ht'
      by_contra hne
      exact ht' ⟨(y, t), subset_tsupport (f ∘ S) hne, rfl⟩
    have hd (t : ℝ) : deriv F t = D (0, 1) (y, t) :=
      ((hf.differentiable one_ne_zero (y, t + g y)).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_const t y).prodMk ((hasDerivAt_id t).add_const (g y)))).deriv
    simpa only [hd, show F 0 = f (y, g y) by simp [F]] using
      HasCompactSupport.integral_Ioi_deriv_eq hF hsc 0
  rw [integral_add (hi (v, r)) hn, integral_prod _ hn] at ht
  simp only [ν, integral_const_mul, hs, mul_neg, integral_neg] at ht
  rw [Homeomorph.integral_epigraph_eq_integral_graphShear g hg.continuous,
    ← Measure.prod_restrict, Measure.restrict_univ]
  exact sub_eq_zero.mp ht

/-- Trace estimate with respect to base measure in a Lipschitz chart. -/
theorem integral_graph_sq_le {g : E → ℝ} (hg : LipschitzWith K g)
    {f : E × ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) :
    (∫ y, f (y, g y) ^ 2 ∂μ) ≤
      ∫ z in {z | g z.1 < z.2}, f z ^ 2 + (fderiv ℝ f z (0, 1)) ^ 2 ∂μ.prod volume := by
  have h := integral_epigraph_lipschitz (μ := μ) hg (hf.mul hf) hc.mul_left 0 (-1)
  simp only [map_zero, zero_sub, neg_neg, one_mul] at h
  simp only [sq] at ⊢
  rw [← h]
  have hd := (hf.continuous_fderiv one_ne_zero).clm_apply
    (continuous_const (y := ((0, 1) : E × ℝ)))
  have hdc := hc.fderiv_apply ℝ ((0, 1) : E × ℝ)
  apply integral_mono
  · exact (((hf.mul hf).continuous_fderiv one_ne_zero).clm_apply
      continuous_const).integrable_of_hasCompactSupport
        ((show HasCompactSupport (fun x => f x * f x) from hc.mul_left).fderiv_apply ℝ _)
  · exact ((hf.continuous.mul hf.continuous).add (hd.mul hd)).integrable_of_hasCompactSupport
      (hc.mul_left.add hdc.mul_left)
  intro z
  have d := (hf.differentiable one_ne_zero z).hasFDerivAt
  have he : ((0, -1) : E × ℝ) = -((0, 1) : E × ℝ) := by simp
  change fderiv ℝ (f * f) z (0, -1) ≤ _
  rw [(d.mul d).fderiv, he, map_neg]
  simp [smul_eq_mul]
  nlinarith [sq_nonneg (f z + fderiv ℝ f z (0, 1))]

end LeanSolid.PDEAtlas
