module

public import LeanSolid.Elastostatics.Eshelby.FourierSlice
public import LeanSolid.Elastostatics.Eshelby.GaussianRegularization
public import LeanSolid.Elastostatics.Eshelby.SphericalVolume
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! # Radial inversion of the ellipsoid displacement spectrum -/

@[expose] public section

namespace LeanSolid.Elastostatics.Eshelby

open LeanSolid.Math MeasureTheory Filter
open scoped FourierTransform Topology

local notation "E" => EuclideanSpace ℝ (Fin 3)

/-- On a frequency ray the real inverse integral is the Gaussian-windowed
section profile, multiplied by the inverse acoustic response and the
ellipsoid's volume scaling. -/
theorem re_radialDisplacement_eq_section (e : Ellipsoid) (lam mu : ℝ) (τ : Tensor 3)
    (hμ : mu ≠ 0) (hLong : lam + 2 * mu ≠ 0) (j : Fin 3)
    (ξ : E) (hξ : ξ ≠ 0) (x : E) (t : ℝ) (ht : 0 < t) :
    let a := ‖e.ballCovector ξ.ofLp‖
    let b := ξ.ofLp ⬝ᵥ (x.ofLp - e.center)
    (∫ r in Set.Ioi (0 : ℝ), Complex.exp ((↑(2 * Real.pi * inner ℝ (r • ξ) x) : ℂ) *
      Complex.I) * (gaussianCutoff t (r • ξ) *
        (((r ^ 2 : ℝ) : ℂ) * displacementSpectrum lam mu τ e.fourierIndicator j (r • ξ)))).re =
      ((∏ i, e.semiaxis i) * displacementPolarization lam mu τ ξ.ofLp j /
        (4 * Real.pi * a ^ 2)) *
        (𝓕⁻ (fun r : ℝ => gaussianCutoff (t * ‖ξ‖ ^ 2 / a ^ 2) r *
          𝓕 (fun s : ℝ => (sectionProfile s : ℂ)) r) (b / a)).re := by
  intro a b
  have ha : 0 < a := by
    apply norm_pos_iff.mpr
    intro h
    apply hξ
    ext i
    have hi : e.semiaxis i * ξ i = 0 := congrArg (fun v : E => v i) h
    exact (mul_eq_zero.mp hi).resolve_left (e.semiaxis_pos i).ne'
  let C := (∏ i, e.semiaxis i) * displacementPolarization lam mu τ ξ.ofLp j /
    (2 * Real.pi * a)
  let t' := t * ‖ξ‖ ^ 2
  let g (r : ℝ) := Complex.exp ((↑(2 * Real.pi * (r * b)) : ℂ) * Complex.I) *
    (gaussianCutoff t' r * 𝓕 (fun s : ℝ => (sectionProfile s : ℂ)) (a * r))
  have he (r : ℝ) (hr : r ∈ Set.Ioi (0 : ℝ)) :
      Complex.exp ((↑(2 * Real.pi * inner ℝ (r • ξ) x) : ℂ) * Complex.I) *
        (gaussianCutoff t (r • ξ) *
          (((r ^ 2 : ℝ) : ℂ) * displacementSpectrum lam mu τ e.fourierIndicator j (r • ξ))) =
      (C : ℂ) * g r := by
    have hr' : 0 < r := hr
    have hcut : gaussianCutoff t (r • ξ) = gaussianCutoff t' r := by
      simp only [gaussianCutoff, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, t']
      congr 2
      ring
    rw [hcut, displacementSpectrum_radial e lam mu τ hμ hLong j ξ hξ r hr']
    have hphase :
        Complex.exp ((↑(2 * Real.pi * inner ℝ (r • ξ) x) : ℂ) * Complex.I) *
          Complex.exp ((↑(-2 * Real.pi * (r * (ξ.ofLp ⬝ᵥ e.center))) : ℂ) * Complex.I) =
          Complex.exp ((↑(2 * Real.pi * (r * b)) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add, real_inner_smul_left]
      have hin : inner ℝ ξ x = ξ.ofLp ⬝ᵥ x.ofLp := by
        simp only [PiLp.inner_apply, Real.inner_apply, dotProduct]
      rw [hin]
      dsimp only [b]
      rw [dotProduct_sub]
      push_cast
      congr 1
      ring
    change _ = (C : ℂ) * g r
    unfold g
    rw [← hphase, mul_comm a r]
    dsimp only [C, a]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi he, integral_const_mul, Complex.re_ofReal_mul]
  have ht' : 0 < t' := mul_pos ht (sq_pos_of_pos (norm_pos_iff.mpr hξ))
  have h := re_integral_Ioi_gaussianCutoff_fourier_rescale sectionProfile
    integrable_sectionProfile a b t' ha ht'
  change (∫ r in Set.Ioi (0 : ℝ), g r).re = _ at h
  rw [h]
  dsimp only [C]
  field_simp [ha.ne', Real.pi_ne_zero]
  ring

private noncomputable def normalizedFrequencyMap (e : Ellipsoid) : Ellipsoid where
  center := 0
  semiaxis i := (e.semiaxis i)⁻¹
  semiaxis_pos i := inv_pos.mpr (e.semiaxis_pos i)

private theorem normalizedFrequencyMap_position (e : Ellipsoid) (r θ φ : ℝ) :
    (normalizedFrequencyMap e).denormalized
      (ContinuumMechanics.Spherical.position r θ φ) = r • e.scaledDirection θ φ := by
  funext i
  simp only [normalizedFrequencyMap, Ellipsoid.denormalized, Pi.zero_apply, zero_add,
    ContinuumMechanics.Spherical.position, Ellipsoid.scaledDirection, sphereDirection,
    Pi.smul_apply, smul_eq_mul]
  rw [div_eq_mul_inv]
  ring

private theorem scaledDirection_ballCovector_norm (e : Ellipsoid) (θ φ : ℝ) :
    ‖e.ballCovector (e.scaledDirection θ φ)‖ = 1 := by
  have h : e.ballCovector (e.scaledDirection θ φ) = WithLp.toLp 2 (sphereDirection θ φ) := by
    ext i
    change e.semiaxis i * (sphereDirection θ φ i / e.semiaxis i) = sphereDirection θ φ i
    field_simp [(e.semiaxis_pos i).ne']
  rw [h]
  have hs := EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 (sphereDirection θ φ))
  change ‖WithLp.toLp 2 (sphereDirection θ φ)‖ ^ 2 = ∑ i, (sphereDirection θ φ i) ^ 2 at hs
  rw [sphereDirection_sq_sum] at hs
  nlinarith [norm_nonneg (WithLp.toLp 2 (sphereDirection θ φ) : E)]

private theorem scaledDirection_dot_sub_center (e : Ellipsoid) (x : Vector 3) (θ φ : ℝ) :
    e.scaledDirection θ φ ⬝ᵥ (x - e.center) = e.projection x (sphereDirection θ φ) := by
  unfold dotProduct Ellipsoid.projection
  apply Finset.sum_congr rfl
  intro i _
  change (sphereDirection θ φ i / e.semiaxis i) * (x i - e.center i) =
    sphereDirection θ φ i * ((x i - e.center i) / e.semiaxis i)
  ring

private theorem angularResponse_eq_displacementPolarization (e : Ellipsoid)
    (lam mu : ℝ) (τ : Tensor 3) (θ φ : ℝ) (j : Fin 3) :
    displacementPolarization lam mu τ (e.scaledDirection θ φ) j =
      angularResponse e lam mu τ θ φ j := by
  let ξ := e.scaledDirection θ φ
  let N := inverseAcoustic lam mu ξ
  change (∑ k, N j k * ∑ l, τ k l * ξ l) = ∑ k, ∑ l, N j k * τ k l * ξ l
  simp_rw [Finset.mul_sum, mul_assoc]

/-- The Gaussian-regularized section profile in the reciprocal-dilated
direction used by the angular Eshelby integral. -/
noncomputable def regularizedSection (e : Ellipsoid) (t : ℝ) (x : Vector 3) (θ φ : ℝ) : ℝ :=
  (𝓕⁻ (fun r : ℝ => gaussianCutoff (t * ‖(WithLp.toLp 2 (e.scaledDirection θ φ) : E)‖ ^ 2) r *
    𝓕 (fun s : ℝ => (sectionProfile s : ℂ)) r)
    (e.projection x (sphereDirection θ φ))).re

private theorem scaledDirection_toLp_ne_zero (e : Ellipsoid) (θ φ : ℝ) :
    (WithLp.toLp 2 (e.scaledDirection θ φ) : E) ≠ 0 := by
  intro h
  have h' : e.scaledDirection θ φ = 0 := congrArg WithLp.ofLp h
  exact scaledDirection_dot_self_ne_zero e θ φ (by simp [h'])

theorem stronglyMeasurable_regularizedSection (e : Ellipsoid) (t : ℝ) (x : Vector 3) :
    StronglyMeasurable (fun p : ℝ × ℝ => regularizedSection e t x p.1 p.2) := by
  let a (p : ℝ × ℝ) := t * ‖(WithLp.toLp 2 (e.scaledDirection p.1 p.2) : E)‖ ^ 2
  let b (p : ℝ × ℝ) := e.projection x (sphereDirection p.1 p.2)
  have hξ : Continuous (fun p : ℝ × ℝ =>
      (WithLp.toLp 2 (e.scaledDirection p.1 p.2) : E)) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => continuous_scaledDirection e i)
  have ha : Continuous a := continuous_const.mul (hξ.norm.pow 2)
  have hb : Continuous b := by
    unfold b Ellipsoid.projection
    apply continuous_finsetSum
    intro i _
    have hi := continuous_scaledDirection e i
    have he (p : ℝ × ℝ) : sphereDirection p.1 p.2 i =
        e.scaledDirection p.1 p.2 i * e.semiaxis i := by
      rw [Ellipsoid.scaledDirection, div_mul_cancel₀ _ (e.semiaxis_pos i).ne']
    simp_rw [he]
    exact (hi.mul continuous_const).mul continuous_const
  have hF : Continuous (𝓕 (fun s : ℝ => (sectionProfile s : ℂ))) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ («E» := ℝ)).continuous₂ integrable_sectionProfile
  have hI : Continuous (fun p : (ℝ × ℝ) × ℝ =>
      Complex.exp ((↑(2 * Real.pi * inner ℝ p.2 (b p.1)) : ℂ) * Complex.I) *
        (gaussianCutoff (a p.1) p.2 * 𝓕 (fun s : ℝ => (sectionProfile s : ℂ)) p.2)) := by
    unfold gaussianCutoff
    fun_prop
  have h := hI.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure ℝ))
  unfold regularizedSection
  simp_rw [Real.fourierInv_eq', smul_eq_mul]
  exact Complex.continuous_re.comp_stronglyMeasurable h

theorem norm_regularizedSection_le_one (e : Ellipsoid) {t : ℝ} (ht : 0 < t)
    (x : Vector 3) (θ φ : ℝ) : ‖regularizedSection e t x θ φ‖ ≤ 1 := by
  let a := t * ‖(WithLp.toLp 2 (e.scaledDirection θ φ) : E)‖ ^ 2
  have ha : 0 < a := mul_pos ht (sq_pos_of_pos (norm_pos_iff.mpr
    (scaledDirection_toLp_ne_zero e θ φ)))
  unfold regularizedSection
  rw [Real.norm_eq_abs]
  apply (Complex.abs_re_le_norm _).trans
  have h := norm_fourierInv_gaussianCutoff_mul_fourier_real_le (inv_pos.mpr ha)
    integrable_sectionProfile norm_sectionProfile_le_one (e.projection x (sphereDirection θ φ))
  simpa only [inv_inv, a] using h

theorem tendsto_regularizedSection_of_abs_ne_one (e : Ellipsoid) (x : Vector 3)
    (θ φ : ℝ) (hx : |e.projection x (sphereDirection θ φ)| ≠ 1) :
    Tendsto (fun c : ℝ => regularizedSection e c⁻¹ x θ φ) atTop
      (𝓝 (sectionProfile (e.projection x (sphereDirection θ φ)))) := by
  let a := ‖(WithLp.toLp 2 (e.scaledDirection θ φ) : E)‖ ^ 2
  let b := e.projection x (sphereDirection θ φ)
  have ha : 0 < a := sq_pos_of_pos (norm_pos_iff.mpr (scaledDirection_toLp_ne_zero e θ φ))
  have hc : Tendsto (fun c : ℝ => c / a) atTop atTop := by
    simpa only [div_eq_mul_inv, id_eq] using
      (tendsto_const_mul_atTop_of_pos (inv_pos.mpr ha)).mpr
        (tendsto_id (x := (atTop : Filter ℝ))) |>.congr (fun c => mul_comm _ _)
  have h := (tendsto_fourierInv_gaussianCutoff_mul_fourier_real
    integrable_sectionProfile (continuousAt_sectionProfile_of_abs_ne_one hx)).comp hc
  have h' := Complex.continuous_re.continuousAt.tendsto.comp h
  simpa only [Function.comp_def, regularizedSection, b, a, Complex.ofReal_re,
    div_eq_mul_inv, mul_inv_rev, inv_inv, mul_comm] using h'

theorem tendsto_regularizedSection (e : Ellipsoid) {x : Vector 3}
    (hx : x ∈ e.interior) (θ φ : ℝ) :
    Tendsto (fun c : ℝ => regularizedSection e c⁻¹ x θ φ) atTop
      (𝓝 (sectionProfile (e.projection x (sphereDirection θ φ)))) :=
  tendsto_regularizedSection_of_abs_ne_one e x θ φ
    (e.abs_projection_lt_one hx (sphereDirection_sq_sum θ φ)).ne

/-- The regularized inverse displacement equals the angular displacement
integral with the section profile smoothed in each projection direction. -/
theorem re_fourierInv_gaussianDisplacement_eq_angular
    (e : Ellipsoid) (lam mu : ℝ) (τ : Tensor 3)
    (hμ : mu ≠ 0) (hLong : lam + 2 * mu ≠ 0) (j : Fin 3)
    (x : E) (t : ℝ) (ht : 0 < t) :
    (𝓕⁻ (fun y : E => gaussianCutoff t y *
      displacementSpectrum lam mu τ e.fourierIndicator j y) x).re =
      angularAverage (fun θ φ =>
        angularResponse e lam mu τ θ φ j * regularizedSection e t x.ofLp θ φ) := by
  let F (y : E) := Complex.exp ((↑(2 * Real.pi * inner ℝ y x) : ℂ) * Complex.I) *
    (gaussianCutoff t y * displacementSpectrum lam mu τ e.fourierIndicator j y)
  have hg := integrable_gaussianCutoff_mul ht
    (memLp_displacementSpectrum lam mu τ hμ hLong j
      e.integrable_fourierIndicator e.memLp_fourierIndicator)
  have hp : Continuous (fun y : E =>
      Complex.exp ((↑(2 * Real.pi * inner ℝ y x) : ℂ) * Complex.I)) := by fun_prop
  have hF : Integrable F := hg.mono
    (hp.aestronglyMeasurable.mul hg.aestronglyMeasurable) (ae_of_all _ fun y => by
      simp [F, Complex.norm_exp, Complex.mul_re])
  let c : Vector 3 ≃L[ℝ] E := (Sobolev.Domain.coordinates (n := 3)).symm
  let f (y : Vector 3) := (F (c y)).re
  have hc : MeasurePreserving (⇑c) :=
    MeasurePreserving.symm Sobolev.Domain.coordinates.toHomeomorph.toMeasurableEquiv
      Sobolev.Domain.coordinates_measurePreserving
  have hf : Integrable f := hc.integrable_comp_of_integrable (Complex.reCLM.integrable_comp hF)
  rw [Real.fourierInv_eq']
  change Complex.reCLM (∫ y, F y) = _
  rw [← Complex.reCLM.integral_comp_comm hF, ← hc.integral_comp c.toHomeomorph.measurableEmbedding]
  change (∫ y, f y) = _
  obtain ⟨hd, he⟩ := (normalizedFrequencyMap e).integrable_integral_denormalized hf
  rw [he, ContinuumMechanics.Spherical.integral_spherical_interval_angular_first hd]
  have hdet : (∏ i, (normalizedFrequencyMap e).semiaxis i) = (∏ i, e.semiaxis i)⁻¹ := by
    simp [normalizedFrequencyMap, Finset.prod_inv_distrib]
  rw [hdet]
  have hprod : (∏ i, e.semiaxis i) ≠ 0 := (Finset.prod_pos fun i _ => e.semiaxis_pos i).ne'
  unfold angularAverage
  simp only [div_eq_inv_mul, smul_eq_mul, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro θ _
  apply intervalIntegral.integral_congr
  intro φ _
  let ξ : E := WithLp.toLp 2 (e.scaledDirection θ φ)
  have hξ : ξ ≠ 0 := by
    intro hz
    have hh := scaledDirection_ballCovector_norm e θ φ
    change ‖e.ballCovector ξ.ofLp‖ = 1 at hh
    have hz' : e.ballCovector (0 : Vector 3) = 0 := by ext i; simp [Ellipsoid.ballCovector]
    simp only [hz, WithLp.ofLp_zero, hz', norm_zero] at hh
    norm_num at hh
  let P (r : ℝ) := Complex.exp ((↑(2 * Real.pi * inner ℝ (r • ξ) x) : ℂ) * Complex.I) *
    (gaussianCutoff t (r • ξ) *
      (((r ^ 2 : ℝ) : ℂ) * displacementSpectrum lam mu τ e.fourierIndicator j (r • ξ)))
  have hpoint (r : ℝ) :
      (r ^ 2 * Real.sin θ) * f ((normalizedFrequencyMap e).denormalized
        (ContinuumMechanics.Spherical.position r θ φ)) = Real.sin θ * (P r).re := by
    rw [normalizedFrequencyMap_position]
    have hpull : c (r • e.scaledDirection θ φ) = r • ξ := by
      rw [map_smul]
      rw [show c (e.scaledDirection θ φ) = ξ from Sobolev.Domain.coordinates_symm_apply _]
    rw [show f (r • e.scaledDirection θ φ) = (F (r • ξ)).re by dsimp [f]; rw [hpull]]
    have heq : P r = (↑(r ^ 2 : ℝ) : ℂ) * F (r • ξ) := by dsimp [P, F]; ring
    rw [heq, Complex.re_ofReal_mul]
    ring
  simp_rw [hpoint, integral_const_mul]
  have hrad := re_radialDisplacement_eq_section e lam mu τ hμ hLong j ξ hξ x t ht
  change (∫ r in Set.Ioi (0 : ℝ), P r).re = _ at hrad
  have hnorm : ‖e.ballCovector ξ.ofLp‖ = 1 := scaledDirection_ballCovector_norm e θ φ
  have hproj := scaledDirection_dot_sub_center e x.ofLp θ φ
  change ξ.ofLp ⬝ᵥ (x.ofLp - e.center) = _ at hproj
  have hresponse : displacementPolarization lam mu τ ξ.ofLp j =
      angularResponse e lam mu τ θ φ j :=
    angularResponse_eq_displacementPolarization e lam mu τ θ φ j
  simp only [hnorm, one_pow, div_one, mul_one, hproj, hresponse] at hrad
  have hi : IntegrableOn P (Set.Ioi (0 : ℝ)) := by
    let b := e.projection x.ofLp (sphereDirection θ φ)
    let a := t * ‖ξ‖ ^ 2
    let C := (∏ i, e.semiaxis i) * angularResponse e lam mu τ θ φ j / (2 * Real.pi)
    have h := (integrable_gaussianCutoff_fourier_rescale integrable_sectionProfile
      1 b a (mul_pos ht (sq_pos_of_pos (norm_pos_iff.mpr hξ)))).const_mul (C : ℂ)
    apply h.integrableOn.congr_fun _ measurableSet_Ioi
    intro r hr
    have hcut : gaussianCutoff t (r • ξ) = gaussianCutoff a r := by
      simp only [gaussianCutoff, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, a]
      congr 2
      ring
    have hphase :
        Complex.exp ((↑(2 * Real.pi * inner ℝ (r • ξ) x) : ℂ) * Complex.I) *
          Complex.exp ((↑(-2 * Real.pi * (r * (ξ.ofLp ⬝ᵥ e.center))) : ℂ) * Complex.I) =
          Complex.exp ((↑(2 * Real.pi * (r * b)) : ℂ) * Complex.I) := by
      dsimp only [b]
      rw [← Complex.exp_add, real_inner_smul_left, ← hproj]
      have hin : inner ℝ ξ x = ξ.ofLp ⬝ᵥ x.ofLp := by
        simp only [PiLp.inner_apply, Real.inner_apply, dotProduct]
      rw [hin, dotProduct_sub]
      push_cast
      congr 1
      ring
    dsimp only [P]
    rw [hcut, displacementSpectrum_radial e lam mu τ hμ hLong j ξ hξ r hr,
      hnorm, hresponse]
    simp only [one_mul, mul_one]
    rw [← hphase]
    dsimp only [C]
    ring
  have hre : (∫ r in Set.Ioi (0 : ℝ), (P r).re) = (∫ r in Set.Ioi (0 : ℝ), P r).re :=
    Complex.reCLM.integral_comp_comm hi
  rw [hre, hrad]
  change _ = _
  unfold regularizedSection
  field_simp [hprod, Real.pi_ne_zero]
  ring

/-- The angular integral converges when the two section endpoints occur only
in a null set of projection directions. -/
theorem tendsto_angularAverage_regularizedSection_of_ae (e : Ellipsoid) (lam mu : ℝ) (τ : Tensor 3)
    (hμ : mu ≠ 0) (hLong : lam + 2 * mu ≠ 0) (j : Fin 3) {x : Vector 3}
    (hx : ∀ᵐ p : ℝ × ℝ ∂volume.restrict (Set.Ioc (0 : ℝ) Real.pi ×ˢ Set.Ioc 0 (2 * Real.pi)),
      |e.projection x (sphereDirection p.1 p.2)| ≠ 1) :
    Tendsto (fun c : ℝ => angularAverage (fun θ φ =>
      angularResponse e lam mu τ θ φ j * regularizedSection e c⁻¹ x θ φ)) atTop
      (𝓝 (angularDisplacement e lam mu τ x j)) := by
  let A := Set.Ioc (0 : ℝ) Real.pi
  let B := Set.Ioc (0 : ℝ) (2 * Real.pi)
  let D := A ×ˢ B
  let m := (volume : Measure (ℝ × ℝ)).restrict D
  let w (p : ℝ × ℝ) := angularResponse e lam mu τ p.1 p.2 j * Real.sin p.1
  let G (c : ℝ) (p : ℝ × ℝ) := w p * regularizedSection e c⁻¹ x p.1 p.2
  let g (p : ℝ × ℝ) := w p * sectionProfile (e.projection x (sphereDirection p.1 p.2))
  have hw : Continuous w := (continuous_angularResponse e lam mu τ hμ hLong j).mul
    (Real.continuous_sin.comp continuous_fst)
  have hb : Integrable (fun p => ‖w p‖) m := hw.norm.continuousOn.integrableOn_compact
    (isCompact_Icc.prod isCompact_Icc) |>.mono_set (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  have hGm (c : ℝ) : AEStronglyMeasurable (G c) m :=
    (hw.stronglyMeasurable.mul (stronglyMeasurable_regularizedSection e c⁻¹ x)).aestronglyMeasurable
  have hGb {c : ℝ} (hc : 0 < c) (p : ℝ × ℝ) : ‖G c p‖ ≤ ‖w p‖ := by
    dsimp only [G]
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (norm_regularizedSection_le_one e (inv_pos.mpr hc) x p.1 p.2)
  have hG (c : ℝ) (hc : 0 < c) : Integrable (G c) m :=
    hb.mono' (hGm c) (ae_of_all _ (hGb hc))
  have hg : Integrable g m := by
    have hcont : Continuous (fun p : ℝ × ℝ => e.projection x (sphereDirection p.1 p.2)) := by
      unfold Ellipsoid.projection
      apply continuous_finsetSum
      intro i _
      have heq (p : ℝ × ℝ) : sphereDirection p.1 p.2 i =
          e.scaledDirection p.1 p.2 i * e.semiaxis i := by
        rw [Ellipsoid.scaledDirection, div_mul_cancel₀ _ (e.semiaxis_pos i).ne']
      simp_rw [heq]
      exact ((continuous_scaledDirection e i).mul continuous_const).mul continuous_const
    have hmeas : Measurable sectionProfile :=
      measurable_id.ite (isOpen_lt continuous_abs continuous_const).measurableSet measurable_const
    refine hb.mono' (hw.measurable.mul (hmeas.comp hcont.measurable)).aestronglyMeasurable
      (ae_of_all _ fun p => ?_)
    dsimp only [g]
    rw [norm_mul]
    have hp := norm_sectionProfile_le_one (e.projection x (sphereDirection p.1 p.2))
    rw [Complex.norm_real] at hp
    exact mul_le_of_le_one_right (norm_nonneg _) hp
  have hlim : Tendsto (fun c : ℝ => ∫ p, G c p ∂m) atTop (𝓝 (∫ p, g p ∂m)) :=
    tendsto_integral_filter_of_dominated_convergence (fun p => ‖w p‖)
      (Eventually.of_forall hGm)
      (Filter.Eventually.mono (Ioi_mem_atTop (0 : ℝ)) fun _ hc => ae_of_all _ (hGb hc)) hb
      (hx.mono fun p hp =>
        (tendsto_regularizedSection_of_abs_ne_one e x p.1 p.2 hp).const_mul (w p))
  have hconvert (v : ℝ × ℝ → ℝ) (hv : Integrable v m) :
      (∫ p, v p ∂m) = ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi), v (θ, φ) := by
    rw [intervalIntegral.integral_of_le Real.pi_pos.le]
    simp_rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    apply setIntegral_prod
    change IntegrableOn v D volume at hv
    rwa [Measure.volume_eq_prod] at hv
  have hlim' := hlim.div_const (4 * Real.pi)
  rw [hconvert g hg] at hlim'
  have htarget : (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi), g (θ, φ)) /
      (4 * Real.pi) = angularDisplacement e lam mu τ x j := by
    simp only [angularDisplacement, angularAverage, g, w, mul_right_comm]
  rw [htarget] at hlim'
  apply hlim'.congr'
  filter_upwards [Ioi_mem_atTop (0 : ℝ)] with c hc
  rw [hconvert (G c) (hG c hc)]
  unfold angularAverage
  simp only [G, w, mul_right_comm]

/-- Removing the Gaussian cutoff inside the ellipsoid recovers the
unregularized angular integral. -/
theorem tendsto_angularAverage_regularizedSection (e : Ellipsoid) (lam mu : ℝ) (τ : Tensor 3)
    (hμ : mu ≠ 0) (hLong : lam + 2 * mu ≠ 0) (j : Fin 3) {x : Vector 3}
    (hx : x ∈ e.interior) :
    Tendsto (fun c : ℝ => angularAverage (fun θ φ =>
      angularResponse e lam mu τ θ φ j * regularizedSection e c⁻¹ x θ φ)) atTop
      (𝓝 (angularDisplacement e lam mu τ x j)) :=
  tendsto_angularAverage_regularizedSection_of_ae e lam mu τ hμ hLong j
    (ae_of_all _ fun p => (e.abs_projection_lt_one hx (sphereDirection_sq_sum p.1 p.2)).ne)

private theorem measure_projection_level_eq_zero (e : Ellipsoid) (n : Vector 3)
    (hn : ∑ i, (n i) ^ 2 = 1) (a : ℝ) :
    volume {x | e.projection x n = a} = 0 := by
  let level : AffineSubspace ℝ (Vector 3) := {
    carrier := {x | e.projection x n = a}
    smul_vsub_vadd_mem' := by
      intro c x y z hx hy hz
      change e.projection x n = a at hx
      change e.projection y n = a at hy
      change e.projection z n = a at hz
      change e.projection (c • (x - y) + z) n = a
      have he : e.projection (c • (x - y) + z) n =
          c * (e.projection x n - e.projection y n) + e.projection z n := by
        unfold Ellipsoid.projection Ellipsoid.normalized
        rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        ring
      rw [he, hx, hy, hz, sub_self, mul_zero, zero_add] }
  have hproper : level ≠ ⊤ := by
    intro h
    have hx : e.denormalized ((a + 1) • n) ∈ level := by rw [h]; simp
    change e.projection (e.denormalized ((a + 1) • n)) n = a at hx
    have he : e.projection (e.denormalized ((a + 1) • n)) n = a + 1 := by
      unfold Ellipsoid.projection
      rw [e.normalized_denormalized]
      calc
        _ = (a + 1) * ∑ i, (n i) ^ 2 := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          simp only [Pi.smul_apply, smul_eq_mul]
          ring
        _ = _ := by rw [hn, mul_one]
    linarith
  exact Measure.addHaar_affineSubspace volume level hproper

/-- For every boundary point, only a null set of angular directions can
reach an endpoint of the section profile. -/
theorem ae_projection_abs_ne_one_of_boundary (e : Ellipsoid) (x : Vector 3)
    (hx : ∑ i, (e.normalized x i) ^ 2 = 1) :
    ∀ᵐ p : ℝ × ℝ ∂volume.restrict (Set.Ioc (0 : ℝ) Real.pi ×ˢ Set.Ioc 0 (2 * Real.pi)),
      |e.projection x (sphereDirection p.1 p.2)| ≠ 1 := by
  have hcos (a : ℝ) : ∀ᵐ θ ∂(volume : Measure ℝ).restrict (Set.Ioc 0 Real.pi), Real.cos θ ≠ a := by
    rw [ae_restrict_iff' measurableSet_Ioc, ae_iff]
    apply Set.Subsingleton.measure_zero
    intro θ hθ φ hφ
    have hθ' : θ ∈ Set.Ioc 0 Real.pi ∧ Real.cos θ = a := by simpa [and_assoc] using hθ
    have hφ' : φ ∈ Set.Ioc 0 Real.pi ∧ Real.cos φ = a := by simpa [and_assoc] using hφ
    exact Real.injOn_cos (Set.Ioc_subset_Icc_self hθ'.1) (Set.Ioc_subset_Icc_self hφ'.1)
      (hθ'.2.trans hφ'.2.symm)
  let a := e.normalized x 2
  have hmeas : MeasurableSet {p : ℝ × ℝ | Real.cos p.1 ≠ a ∧ Real.cos p.1 ≠ -a} :=
    ((isClosed_eq (Real.continuous_cos.comp continuous_fst) continuous_const).isOpen_compl.measurableSet).inter
      ((isClosed_eq (Real.continuous_cos.comp continuous_fst) continuous_const).isOpen_compl.measurableSet)
  have hpair : ∀ᵐ p : ℝ × ℝ ∂volume.restrict (Set.Ioc (0 : ℝ) Real.pi ×ˢ Set.Ioc 0 (2 * Real.pi)),
      Real.cos p.1 ≠ a ∧ Real.cos p.1 ≠ -a := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.ae_prod_iff_ae_ae hmeas]
    filter_upwards [hcos a, hcos (-a)] with θ hp hn
    exact ae_of_all _ fun _ => ⟨hp, hn⟩
  filter_upwards [hpair] with p hp h
  have hdir := eq_or_eq_neg_of_abs_unit_dot (sphereDirection_sq_sum p.1 p.2) hx h
  rcases hdir with he | he
  · exact hp.1 (congrFun he 2)
  · exact hp.2 (congrFun he 2)

/-- For almost every observation point, projection onto almost every angular
direction avoids the two endpoints of the ball section profile. -/
theorem ae_ae_projection_abs_ne_one (e : Ellipsoid) :
    ∀ᵐ x : Vector 3 ∂volume,
      ∀ᵐ p : ℝ × ℝ ∂volume.restrict (Set.Ioc (0 : ℝ) Real.pi ×ˢ Set.Ioc 0 (2 * Real.pi)),
        |e.projection x (sphereDirection p.1 p.2)| ≠ 1 := by
  have hc : Continuous (fun z : Vector 3 × (ℝ × ℝ) =>
      e.projection z.1 (sphereDirection z.2.1 z.2.2)) := by
    unfold Ellipsoid.projection Ellipsoid.normalized
    apply continuous_finsetSum
    intro i _
    have he (p : ℝ × ℝ) : sphereDirection p.1 p.2 i =
        e.scaledDirection p.1 p.2 i * e.semiaxis i := by
      rw [Ellipsoid.scaledDirection, div_mul_cancel₀ _ (e.semiaxis_pos i).ne']
    simp_rw [he]
    exact (((continuous_scaledDirection e i).comp continuous_snd).mul continuous_const).mul
      ((((continuous_apply i).comp continuous_fst).sub continuous_const).div_const _)
  rw [Measure.ae_ae_comm (isClosed_eq hc.abs continuous_const).isOpen_compl.measurableSet]
  refine ae_of_all _ fun p => ?_
  have hlevel (a : ℝ) : ∀ᵐ x : Vector 3 ∂volume, e.projection x (sphereDirection p.1 p.2) ≠ a := by
    rw [ae_iff]
    simpa only [not_ne_iff] using measure_projection_level_eq_zero e
      (sphereDirection p.1 p.2) (sphereDirection_sq_sum p.1 p.2) a
  filter_upwards [hlevel 1, hlevel (-1)] with x hp hn
  exact fun h => (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp h |>.elim hp hn

/-- The angular displacement represents the Fourier weak solution almost everywhere
on the whole space, including the surrounding matrix. -/
theorem angularDisplacement_ae_eq_fourierEigenstrainDisplacement_wholeSpace (e : Ellipsoid)
    (lam mu : ℝ) (εstar : Tensor 3) (hμ : mu ≠ 0) (hLong : lam + 2 * mu ≠ 0)
    (j : Fin 3) :
    (fun x => angularDisplacement e lam mu (LinearElasticity.stress lam mu εstar) x j) =ᵐ[volume]
      (((fourierEigenstrainDisplacement e lam mu εstar hμ hLong : Sobolev.G 3).ofLp.1 j) :
        Vector 3 → ℝ) := by
  let τ := LinearElasticity.stress lam mu εstar
  let u := displacementSpectrum lam mu τ e.fourierIndicator j
  let hu := memLp_displacementSpectrum lam mu τ hμ hLong j
    e.integrable_fourierIndicator e.memLp_fourierIndicator
  let U := (𝓕⁻ (hu.toLp u) : Lp ℂ 2 (volume : Measure E))
  let T (n : ℕ) := ((n : ℝ) + 1)⁻¹
  have hpos (n : ℕ) : 0 < T n := by unfold T; positivity
  have ht : Tendsto T atTop (𝓝 0) := by
    simpa only [T, one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hproj := (PiLp.volume_preserving_ofLp (Fin 3)).quasiMeasurePreserving.ae
    (ae_ae_projection_abs_ne_one e)
  have hlim : ∀ᵐ x : E ∂volume,
      Tendsto (fun n => (𝓕⁻ (fun y => gaussianCutoff (T n) y * u y) x).re)
        atTop (𝓝 (angularDisplacement e lam mu τ x.ofLp j)) := by
    filter_upwards [hproj] with x hx
    have h := tendsto_angularAverage_regularizedSection_of_ae e lam mu τ hμ hLong j hx
    have hseq : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    apply (h.comp hseq).congr
    intro n
    exact (re_fourierInv_gaussianDisplacement_eq_angular e lam mu τ hμ hLong j x (T n) (hpos n)).symm
  have h := re_fourierInv_eqOn_ae_of_gaussianCutoff_ae_limit (s := Set.univ) hu hpos ht
    (by simpa only [Measure.restrict_univ] using hlim)
  rw [Measure.restrict_univ] at h
  filter_upwards [(PiLp.volume_preserving_toLp (Fin 3)).quasiMeasurePreserving.ae h,
    realCartesianL2_ae U] with x hx hy
  change angularDisplacement e lam mu τ x j = realCartesianL2 U x
  rw [hy]
  exact hx

/-- The restriction of the whole-space angular representation to the ellipsoid. -/
theorem angularDisplacement_ae_eq_fourierEigenstrainDisplacement (e : Ellipsoid)
    (lam mu : ℝ) (εstar : Tensor 3) (hμ : mu ≠ 0) (hLong : lam + 2 * mu ≠ 0)
    (j : Fin 3) :
    (fun x => angularDisplacement e lam mu (LinearElasticity.stress lam mu εstar) x j) =ᵐ[
      volume.restrict e.interior]
      (((fourierEigenstrainDisplacement e lam mu εstar hμ hLong : Sobolev.G 3).ofLp.1 j) :
        Vector 3 → ℝ) :=
  ae_restrict_of_ae (angularDisplacement_ae_eq_fourierEigenstrainDisplacement_wholeSpace
    e lam mu εstar hμ hLong j)

/-- Eshelby's interior theorem for a three-dimensional ellipsoid and an
arbitrary uniform symmetric eigenstrain in an isotropic elastic solid. -/
theorem uniformInterior : UniformInteriorTheorem := by
  intro e lam mu hμ hbulk εstar hε
  have hLong : lam + 2 * mu ≠ 0 := by linarith
  let U := fourierEigenstrainDisplacement e lam mu εstar hμ.ne' hLong
  have hU := fourierEigenstrainDisplacement_equilibrium e lam mu εstar hε hμ.ne' hLong
  refine ⟨U, hU, fun V hV => eq_of_eigenstrainEquilibrium hμ hbulk hV hU, ?_⟩
  refine ⟨angularDisplacement e lam mu (LinearElasticity.stress lam mu εstar), ?_, ?_, ?_⟩
  · exact (contDiffOn_angularDisplacement e lam mu _ hμ.ne' hLong).of_le (by simp)
  · exact angularDisplacement_ae_eq_fourierEigenstrainDisplacement e lam mu εstar hμ.ne' hLong
  · exact fun _ hx => strainField_angularEigenstrain e lam mu εstar hμ hbulk hx

end LeanSolid.Elastostatics.Eshelby
