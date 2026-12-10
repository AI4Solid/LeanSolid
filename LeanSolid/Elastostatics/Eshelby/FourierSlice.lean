module

public import LeanSolid.Elastostatics.Eshelby.AffineVolume
public import LeanSolid.Elastostatics.Eshelby.BallSection
public import LeanSolid.Elastostatics.Eshelby.FourierEquilibrium
public import LeanSolid.Elastostatics.Eshelby.SectionFourier
public import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Tactic.Ring

/-! # Directional integrals on the physical ellipsoid -/

@[expose] public section

namespace LeanSolid.Elastostatics.Eshelby

open LeanSolid.Math MeasureTheory Set
open scoped FourierTransform

/-- The direction in the unit-ball coordinates corresponding to a physical
Cartesian covector `ξ`. Its Euclidean norm fixes the projection length. -/
noncomputable def Ellipsoid.ballCovector (e : Ellipsoid) (ξ : Vector 3) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (fun i => e.semiaxis i * ξ i)

/-- A function of a physical projection integrates over the ellipsoid as a
one-dimensional profile against the normalized ball-section density. Applied
to a plane wave this gives the Fourier transform of the ellipsoid indicator. -/
theorem Ellipsoid.integral_projection {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (e : Ellipsoid) (ξ : Vector 3) (hξ : ξ ≠ 0)
    (f : ℝ → F) (hf : Continuous f) :
    (∫ x in e.interior, f (ξ ⬝ᵥ x)) = (∏ i, e.semiaxis i) •
      ∫ s : ℝ, (ENNReal.ofReal ((1 - s ^ 2) * Real.pi)).toReal •
        f (ξ ⬝ᵥ e.center + ‖e.ballCovector ξ‖ * s) := by
  let a := ∏ i, e.semiaxis i
  let v := e.ballCovector ξ
  let r := ‖v‖
  have hv : v ≠ 0 := by
    intro h
    apply hξ
    funext i
    have hi : e.semiaxis i * ξ i = 0 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w i) h
    exact (mul_eq_zero.mp hi).resolve_left (e.semiaxis_pos i).ne'
  have hr : 0 < r := norm_pos_iff.mpr hv
  let n : EuclideanSpace ℝ (Fin 3) := r⁻¹ • v
  have hn : ‖n‖ = 1 := by
    change ‖r⁻¹ • v‖ = 1
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_cancel₀ hr.ne']
  let g (s : ℝ) := f (ξ ⬝ᵥ e.center + r * s)
  have hg : Continuous g := hf.comp (continuous_const.add (continuous_const.mul continuous_id))
  have hinner (y : Vector 3) : ξ ⬝ᵥ e.denormalized y =
      ξ ⬝ᵥ e.center + r * inner ℝ n (WithLp.toLp 2 y) := by
    have hrv : r • n = v := by
      change r • (r⁻¹ • v) = v
      rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
    rw [← real_inner_smul_left, hrv]
    simp only [dotProduct, Ellipsoid.denormalized, v, Ellipsoid.ballCovector, PiLp.inner_apply,
      Real.inner_apply, mul_add, Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hball : (WithLp.toLp 2) ⁻¹' Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1 =
      {y : Vector 3 | ∑ i, (y i) ^ 2 < 1} := by
    ext y
    rw [mem_preimage, Metric.mem_ball, dist_zero_right,
      ← sq_lt_sq₀ (norm_nonneg _) (by norm_num), EuclideanSpace.real_norm_sq_eq]
    norm_num
  have hp := (PiLp.volume_preserving_toLp (Fin 3)).restrict_preimage
    (s := Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) Metric.isOpen_ball.measurableSet
  rw [hball] at hp
  have hg' : Continuous (fun x : EuclideanSpace ℝ (Fin 3) => g (inner ℝ n x)) := by fun_prop
  have hfront : Continuous (fun x : Vector 3 => f (ξ ⬝ᵥ x)) :=
    hf.comp (continuous_finsetSum _ fun i _ =>
      continuous_const.mul (continuous_apply i))
  rw [e.integral_denormalized (fun x => f (ξ ⬝ᵥ x)) hfront]
  simp_rw [hinner]
  change a • (∫ y in {y : Vector 3 | ∑ i, (y i) ^ 2 < 1}, g (inner ℝ n (WithLp.toLp 2 y))) =
    a • ∫ s : ℝ, (ENNReal.ofReal ((1 - s ^ 2) * Real.pi)).toReal • g s
  rw [← integral_map hp.measurable.aemeasurable hg'.aestronglyMeasurable,
    hp.map_eq, integral_unitProjection_ball n hn g hg]

/-- The Fourier transform of the unit-ball indicator is computed from its
one-dimensional section density in the frequency direction. -/
theorem fourier_unitBall_indicator (w : EuclideanSpace ℝ (Fin 3)) (hw : w ≠ 0) :
    𝓕 ((Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1).indicator (fun _ => (1 : ℂ))) w =
      ∫ s : ℝ, (ENNReal.ofReal ((1 - s ^ 2) * Real.pi)).toReal •
        Complex.exp ((↑(-2 * Real.pi * (‖w‖ * s)) : ℂ) * Complex.I) := by
  let r := ‖w‖
  have hr : 0 < r := norm_pos_iff.mpr hw
  let n : EuclideanSpace ℝ (Fin 3) := r⁻¹ • w
  have hn : ‖n‖ = 1 := by
    change ‖r⁻¹ • w‖ = 1
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_cancel₀ hr.ne']
  have hnw : r • n = w := by
    change r • (r⁻¹ • w) = w
    rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  let B := Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1
  let f (s : ℝ) := Complex.exp ((↑(-2 * Real.pi * (r * s)) : ℂ) * Complex.I)
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hf' (x : EuclideanSpace ℝ (Fin 3)) :
      f (inner ℝ n x) = Complex.exp ((↑(-2 * Real.pi * inner ℝ x w) : ℂ) * Complex.I) := by
    have hx : inner ℝ x w = r * inner ℝ n x := by
      calc
        _ = inner ℝ w x := real_inner_comm w x
        _ = inner ℝ (r • n) x := congrArg (fun z => inner ℝ z x) hnw.symm
        _ = _ := real_inner_smul_left _ _ _
    simp only [f, hx]
  rw [Real.fourier_eq']
  have he : (fun x : EuclideanSpace ℝ (Fin 3) =>
      Complex.exp ((↑(-2 * Real.pi * inner ℝ x w) : ℂ) * Complex.I) •
        (B.indicator (fun _ => (1 : ℂ)) x)) = B.indicator (fun x => f (inner ℝ n x)) := by
    funext x
    by_cases hx : x ∈ B <;> simp [hf', hx, smul_eq_mul]
  change (∫ x, Complex.exp ((↑(-2 * Real.pi * inner ℝ x w) : ℂ) * Complex.I) •
    (B.indicator (fun _ => (1 : ℂ)) x)) = _
  rw [he, integral_indicator Metric.isOpen_ball.measurableSet,
    integral_unitProjection_ball n hn f hf]

/-- At every nonzero frequency, the ellipsoid characteristic function has
the Fourier transform of its translated and scaled parabolic section density. -/
theorem Ellipsoid.fourier_indicator_eq_projection (e : Ellipsoid)
    (w : EuclideanSpace ℝ (Fin 3)) (hw : w ≠ 0) :
    𝓕 e.fourierIndicator w = (∏ i, e.semiaxis i) •
      ∫ s : ℝ, (ENNReal.ofReal ((1 - s ^ 2) * Real.pi)).toReal •
        Complex.exp ((↑(-2 * Real.pi *
          (w.ofLp ⬝ᵥ e.center + ‖e.ballCovector w.ofLp‖ * s)) : ℂ) * Complex.I) := by
  let c := Sobolev.Domain.coordinates (n := 3)
  let B := c ⁻¹' e.interior
  let f (s : ℝ) := Complex.exp ((↑(-2 * Real.pi * s) : ℂ) * Complex.I)
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hw' : w.ofLp ≠ 0 := by
    intro h
    apply hw
    simpa only [WithLp.toLp_ofLp, WithLp.toLp_zero] using congrArg (WithLp.toLp 2) h
  have hinner (x : EuclideanSpace ℝ (Fin 3)) : inner ℝ x w = w.ofLp ⬝ᵥ c x := by
    rw [real_inner_comm w x]
    simp only [PiLp.inner_apply, Real.inner_apply, dotProduct, c, Sobolev.Domain.coordinates_apply]
  rw [Real.fourier_eq']
  have hfun : (fun x : EuclideanSpace ℝ (Fin 3) =>
      Complex.exp ((↑(-2 * Real.pi * inner ℝ x w) : ℂ) * Complex.I) •
        e.fourierIndicator x) = B.indicator (fun x => f (w.ofLp ⬝ᵥ c x)) := by
    funext x
    change _ • B.indicator (fun _ => (1 : ℂ)) x = _
    by_cases hx : x ∈ B <;> simp [hx, f, hinner, smul_eq_mul]
  rw [hfun, integral_indicator e.measurableSet_fourierSupport]
  have hp := Sobolev.Domain.coordinates_measurePreserving.restrict_preimage
    e.isOpen_interior.measurableSet
  have hm : AEStronglyMeasurable (fun x : Vector 3 => f (w.ofLp ⬝ᵥ x))
      (volume.restrict e.interior) :=
    (hf.comp (continuous_finsetSum _ fun i _ =>
      continuous_const.mul (continuous_apply i))).aestronglyMeasurable
  change (∫ x in B, f (w.ofLp ⬝ᵥ c x)) = _
  calc
    _ = ∫ x in e.interior, f (w.ofLp ⬝ᵥ x) := by
      have hm' : AEStronglyMeasurable (fun x : Vector 3 => f (w.ofLp ⬝ᵥ x))
          (Measure.map Sobolev.Domain.coordinates
            (volume.restrict (Sobolev.Domain.coordinates ⁻¹' e.interior))) := by
        rwa [hp.map_eq]
      have hmap := integral_map hp.measurable.aemeasurable hm'
      rw [hp.map_eq] at hmap
      exact hmap.symm
    _ = _ := e.integral_projection w.ofLp hw' f hf

/-- The ellipsoid indicator transform factors into the volume scaling,
the center phase, and the one-dimensional section transform. -/
theorem Ellipsoid.fourier_indicator_eq_sectionArea (e : Ellipsoid)
    (w : EuclideanSpace ℝ (Fin 3)) (hw : w ≠ 0) :
    𝓕 e.fourierIndicator w =
      ((∏ i, e.semiaxis i : ℝ) : ℂ) *
        Complex.exp ((↑(-2 * Real.pi * (w.ofLp ⬝ᵥ e.center)) : ℂ) * Complex.I) *
        𝓕 (fun s : ℝ => (sectionArea s : ℂ)) ‖e.ballCovector w.ofLp‖ := by
  rw [e.fourier_indicator_eq_projection w hw, Real.fourier_eq']
  let r := ‖e.ballCovector w.ofLp‖
  let c := Complex.exp ((↑(-2 * Real.pi * (w.ofLp ⬝ᵥ e.center)) : ℂ) * Complex.I)
  have he (s : ℝ) :
      Complex.exp ((↑(-2 * Real.pi * (w.ofLp ⬝ᵥ e.center + r * s)) : ℂ) * Complex.I) =
      c * Complex.exp ((↑(-2 * Real.pi * inner ℝ s r) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    rw [Real.inner_apply]
    push_cast
    ring
  change (∏ i, e.semiaxis i) • (∫ s : ℝ, sectionArea s •
    Complex.exp ((↑(-2 * Real.pi * (w.ofLp ⬝ᵥ e.center + r * s)) : ℂ) * Complex.I)) =
      _ * c * (∫ s : ℝ, Complex.exp ((↑(-2 * Real.pi * inner ℝ s r) : ℂ) * Complex.I) •
        (sectionArea s : ℂ))
  simp_rw [he, Complex.real_smul, smul_eq_mul]
  have hmul (s : ℝ) :
      (sectionArea s : ℂ) *
          (c * Complex.exp ((↑(-2 * Real.pi * inner ℝ s r) : ℂ) * Complex.I)) =
        c * (Complex.exp ((↑(-2 * Real.pi * inner ℝ s r) : ℂ) * Complex.I) *
          (sectionArea s : ℂ)) := by ring
  simp_rw [hmul, integral_const_mul]
  ring

theorem Ellipsoid.ballCovector_smul (e : Ellipsoid) (t : ℝ) (ξ : Vector 3) :
    e.ballCovector (t • ξ) = t • e.ballCovector ξ := by
  ext i
  change e.semiaxis i * (t * ξ i) = t * (e.semiaxis i * ξ i)
  ring

/-- The positive radial Jacobian times the displacement spectrum is the
one-dimensional transform of the truncated linear profile. -/
theorem displacementSpectrum_radial (e : Ellipsoid) (lam mu : ℝ) (τ : Tensor 3)
    (hμ : mu ≠ 0) (hLong : lam + 2 * mu ≠ 0) (j : Fin 3)
    (ξ : EuclideanSpace ℝ (Fin 3)) (hξ : ξ ≠ 0) (t : ℝ) (ht : 0 < t) :
    ((t ^ 2 : ℝ) : ℂ) * displacementSpectrum lam mu τ e.fourierIndicator j (t • ξ) =
      (((∏ i, e.semiaxis i) * displacementPolarization lam mu τ ξ.ofLp j /
        (2 * Real.pi * ‖e.ballCovector ξ.ofLp‖) : ℝ) : ℂ) *
        Complex.exp ((↑(-2 * Real.pi * (t * (ξ.ofLp ⬝ᵥ e.center))) : ℂ) * Complex.I) *
        𝓕 (fun s : ℝ => (sectionProfile s : ℂ)) (t * ‖e.ballCovector ξ.ofLp‖) := by
  have hw : t • ξ ≠ 0 := smul_ne_zero ht.ne' hξ
  have hξ' : ξ.ofLp ≠ 0 := by
    intro h
    apply hξ
    simpa only [WithLp.toLp_ofLp, WithLp.toLp_zero] using congrArg (WithLp.toLp 2) h
  have hdot : ξ.ofLp ⬝ᵥ ξ.ofLp ≠ 0 := fun h => hξ' (dotProduct_self_eq_zero.mp h)
  have ha : e.ballCovector ξ.ofLp ≠ 0 := by
    intro h
    apply hξ'
    funext i
    have hi : e.semiaxis i * ξ i = 0 :=
      congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w i) h
    exact (mul_eq_zero.mp hi).resolve_left (e.semiaxis_pos i).ne'
  have hn : ‖e.ballCovector ξ.ofLp‖ ≠ 0 := norm_ne_zero_iff.mpr ha
  unfold displacementSpectrum
  rw [e.fourier_indicator_eq_sectionArea (t • ξ) hw]
  change _ * ((-Complex.I / (2 * Real.pi)) *
    ((displacementPolarization lam mu τ (t • ξ.ofLp) j : ℂ) *
      (_ * Complex.exp ((↑(-2 * Real.pi * ((t • ξ.ofLp) ⬝ᵥ e.center)) : ℂ) * Complex.I) *
        𝓕 (fun s : ℝ => (sectionArea s : ℂ)) ‖e.ballCovector (t • ξ.ofLp)‖))) = _
  rw [displacementPolarization_smul lam mu τ t ξ.ofLp ht.ne' hμ hLong hdot,
    e.ballCovector_smul, norm_smul, Real.norm_of_nonneg ht.le, smul_dotProduct,
    fourier_sectionProfile]
  simp only [Pi.smul_apply, smul_eq_mul]
  push_cast
  field_simp [ht.ne', hn, Real.pi_ne_zero, Complex.ofReal_ne_zero]

end LeanSolid.Elastostatics.Eshelby
