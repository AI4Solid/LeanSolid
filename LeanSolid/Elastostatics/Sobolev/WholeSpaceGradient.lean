module

public import LeanSolid.Elastostatics.Sobolev.SchwartzGraph
public import LeanSolid.Elastostatics.Sobolev.EuclideanCoordinates
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! # Uniqueness from the whole-space weak gradient -/

@[expose] public section

namespace LeanSolid.Elastostatics.Sobolev

open MeasureTheory Filter
open scoped Topology SchwartzMap LineDeriv FourierTransform

/-- Pointwise multiplication is closed under simultaneous square-integrable
convergence, including when the multiplier is unbounded. -/
private theorem ae_mul_of_tendsto_L2 {X : Type*} [MeasurableSpace X]
    {ν : Measure X} {a b : ℕ → Lp ℂ 2 ν} {u v : Lp ℂ 2 ν} (m : X → ℂ)
    (ha : Tendsto a atTop (𝓝 u)) (hb : Tendsto b atTop (𝓝 v))
    (hm : ∀ n, ∀ᵐ x ∂ν, b n x = m x * a n x) :
    ∀ᵐ x ∂ν, v x = m x * u x := by
  obtain ⟨p, hp, hpa⟩ := (tendstoInMeasure_of_tendsto_Lp ha).exists_seq_tendsto_ae
  obtain ⟨q, hq, hqb⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (hb.comp hp.tendsto_atTop)).exists_seq_tendsto_ae
  filter_upwards [hpa, hqb, ae_all_iff.mpr hm] with x hx hy he
  have hz := tendsto_const_nhds.mul (hx.comp hq.tendsto_atTop) (a := m x)
  exact tendsto_nhds_unique hy (hz.congr fun n => (he (p (q n))).symm)

private theorem schwartz_fourier_derivative_ae {n : ℕ}
    (w : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (k : Fin n) :
    ∀ᵐ x : EuclideanSpace ℝ (Fin n) ∂volume,
      (𝓕 ((∂_{EuclideanSpace.single k (1 : ℝ)} w).toLp 2 volume)) x =
        (2 * Real.pi * Complex.I * (x k : ℂ)) * (𝓕 (w.toLp 2 volume)) x := by
  rw [SchwartzMap.toLp_fourier_eq, SchwartzMap.toLp_fourier_eq]
  filter_upwards [(𝓕 (∂_{EuclideanSpace.single k (1 : ℝ)} w)).coeFn_toLp 2 volume,
    (𝓕 w).coeFn_toLp 2 volume] with x hx hy
  have hg : (fun y : EuclideanSpace ℝ (Fin n) =>
      inner ℝ y (EuclideanSpace.single k (1 : ℝ))).HasTemperateGrowth := by fun_prop
  rw [hx, hy, SchwartzMap.fourier_lineDerivOp_eq]
  rw [smul_apply, SchwartzMap.smulLeftCLM_apply hg]
  simp [EuclideanSpace.inner_single_right, Complex.real_smul, mul_assoc]

private noncomputable def euclideanComplexL2 (n : ℕ) :
    L2 n →L[ℝ] Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  (Complex.ofRealCLM.compLpL 2 volume).comp
    (Lp.compMeasurePreservingₗᵢ ℝ (Domain.coordinates (n := n))
      Domain.coordinates_measurePreserving).toContinuousLinearMap

private noncomputable def euclideanComplexSchwartz {n : ℕ}
    (w : 𝓢(LeanSolid.Math.Vector n, ℝ)) : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℝ Domain.coordinates
    (w.postcompCLM Complex.ofRealCLM)

private theorem euclideanComplexL2_schwartz {n : ℕ} (w : 𝓢(LeanSolid.Math.Vector n, ℝ)) :
    euclideanComplexL2 n (w.toLp 2 volume) = (euclideanComplexSchwartz w).toLp 2 volume := by
  let u := Lp.compMeasurePreserving Domain.coordinates Domain.coordinates_measurePreserving
    (w.toLp 2 volume)
  apply Lp.ext
  filter_upwards [ContinuousLinearMap.coeFn_compLpL Complex.ofRealCLM u,
    Lp.coeFn_compMeasurePreserving (w.toLp 2 volume) Domain.coordinates_measurePreserving,
    Domain.coordinates_measurePreserving.quasiMeasurePreserving.ae (w.coeFn_toLp 2 volume),
    (euclideanComplexSchwartz w).coeFn_toLp 2 volume] with x h₁ h₂ h₃ h₄
  change (Complex.ofRealCLM.compLpL 2 volume u) x = _
  rw [h₁, h₂, Function.comp_apply, h₃, h₄]
  simp [euclideanComplexSchwartz, SchwartzMap.postcompCLM_apply]

private theorem euclideanComplexL2_injective (n : ℕ) : Function.Injective (euclideanComplexL2 n) := by
  have h : Function.Injective (Complex.ofRealCLM.compLpL 2
      (volume : Measure (EuclideanSpace ℝ (Fin n)))) := by
    intro u v huv
    apply Lp.ext
    filter_upwards [ContinuousLinearMap.coeFn_compLpL Complex.ofRealCLM u,
      ContinuousLinearMap.coeFn_compLpL Complex.ofRealCLM v] with x hu hv
    apply Complex.ofReal_injective
    exact hu.symm.trans ((congrArg (fun z : Lp ℂ 2 volume => z x) huv).trans hv)
  let T : L2 n →ₗᵢ[ℝ] Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
    Lp.compMeasurePreservingₗᵢ ℝ Domain.coordinates Domain.coordinates_measurePreserving
  intro u v huv
  exact T.injective (h huv)

private theorem lineDeriv_euclideanComplexSchwartz {n : ℕ}
    (w : 𝓢(LeanSolid.Math.Vector n, ℝ)) (k : Fin n) :
    ∂_{EuclideanSpace.single k (1 : ℝ)} (euclideanComplexSchwartz w) =
      euclideanComplexSchwartz (∂_{(Pi.single k (1 : ℝ) : LeanSolid.Math.Vector n)} w) := by
  unfold euclideanComplexSchwartz
  rw [SchwartzMap.lineDerivOp_compCLMOfContinuousLinearEquiv]
  have hk : Domain.coordinates (EuclideanSpace.single k (1 : ℝ)) = Pi.single k 1 := by
    simp [Domain.coordinates_apply, EuclideanSpace.single]
  rw [hk]
  congr 1
  ext x
  simp only [SchwartzMap.lineDerivOp_apply_eq_fderiv, SchwartzMap.postcompCLM_apply]
  have hw := ((w.smooth 1).differentiable one_ne_zero x).hasFDerivAt
  exact congrArg (fun D => D (Pi.single k 1))
    ((Complex.ofRealCLM.hasFDerivAt.comp x hw).fderiv)

/-- A whole-space square-integrable displacement with zero weak gradient
vanishes. In Fourier space every coordinate multiplier annihilates the
displacement, and the common zero of the multipliers has measure zero. -/
theorem eq_zero_of_grad_eq_zero_wholeSpace {U : G 3}
    (hU : U ∈ H10 (Set.univ : Set (LeanSolid.Math.Vector 3))) (hg : grad U = 0) : U = 0 := by
  have hcl : U ∈ closure (Set.range (schwartzGraph (n := 3))) := by
    rwa [closure_range_schwartzGraph]
  obtain ⟨a, ha, hlim⟩ := mem_closure_iff_seq_limit.mp hcl
  choose w hw using ha
  have hl : Tendsto (fun t => schwartzGraph (w t)) atTop (𝓝 U) := by
    simpa only [hw] using hlim
  let T := euclideanComplexL2 3
  let E := EuclideanSpace ℝ (Fin 3)
  let F := (Lp.fourierTransformₗᵢ E ℂ)
  have hd (i : Fin 3) : T (disp U i) = 0 := by
    let A (t : ℕ) := 𝓕 ((euclideanComplexSchwartz (w t i)).toLp 2 volume)
    have hA : Tendsto A atTop (𝓝 (𝓕 (T (disp U i)))) := by
      have h := F.continuous.continuousAt.tendsto.comp
        (T.continuous.continuousAt.tendsto.comp
          (((PiLp.continuous_apply 2 _ i).comp disp.continuous).continuousAt.tendsto.comp hl))
      change Tendsto (fun t => 𝓕 (T ((w t i).toLp 2 volume))) atTop
        (𝓝 (𝓕 (T (disp U i)))) at h
      simpa only [A, T, euclideanComplexL2_schwartz] using h
    have hmul (k : Fin 3) : ∀ᵐ x : E ∂volume,
        (0 : ℂ) = (2 * Real.pi * Complex.I * (x k : ℂ)) * (𝓕 (T (disp U i))) x := by
      let B (t : ℕ) := 𝓕 ((∂_{EuclideanSpace.single k (1 : ℝ)}
        (euclideanComplexSchwartz (w t i))).toLp 2 volume)
      have hB : Tendsto B atTop (𝓝 (0 : Lp ℂ 2 (volume : Measure E))) := by
        have h := F.continuous.continuousAt.tendsto.comp
          (T.continuous.continuousAt.tendsto.comp
            (((PiLp.continuous_apply 2 _ k).comp
              ((PiLp.continuous_apply 2 _ i).comp grad.continuous)).continuousAt.tendsto.comp hl))
        change Tendsto (fun t => 𝓕 (T ((∂_{(Pi.single k (1 : ℝ) : LeanSolid.Math.Vector 3)}
          (w t i)).toLp 2 volume))) atTop (𝓝 (𝓕 (T (grad U i k)))) at h
        simpa [B, hg, T, euclideanComplexL2_schwartz, lineDeriv_euclideanComplexSchwartz] using h
      filter_upwards [ae_mul_of_tendsto_L2 (fun x : E => 2 * Real.pi * Complex.I * (x k : ℂ))
        hA hB (fun t => schwartz_fourier_derivative_ae (euclideanComplexSchwartz (w t i)) k),
        Lp.coeFn_zero ℂ 2 (volume : Measure E)] with x hx hzero
      exact hzero.symm.trans hx
    have hnonzero : ∀ᵐ x : E ∂volume, x ≠ 0 := by
      exact ae_iff.mpr (by simp)
    have hF : (𝓕 (T (disp U i)) : Lp ℂ 2 (volume : Measure E)) = 0 := by
      apply Lp.ext
      filter_upwards [ae_all_iff.mpr hmul, hnonzero, Lp.coeFn_zero ℂ 2 (volume : Measure E)]
        with x hx hn hzero
      have hk : ∃ k : Fin 3, x k ≠ 0 := by
        by_contra! hc
        apply hn
        ext k
        exact hc k
      obtain ⟨k, hk⟩ := hk
      rw [hzero]
      exact (mul_eq_zero.mp (hx k).symm).resolve_left
        (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
          (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
          (Complex.ofReal_ne_zero.mpr hk))
    exact F.injective (hF.trans F.map_zero.symm)
  have hu : disp U = 0 := by
    apply WithLp.ofLp_injective
    funext i
    exact (euclideanComplexL2_injective 3) ((hd i).trans (map_zero T).symm)
  apply WithLp.ofLp_injective
  exact Prod.ext hu hg

end LeanSolid.Elastostatics.Sobolev
