module

public import LeanSolid.Elastostatics.Eshelby.ExteriorGradient
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Tactic.Ring

/-! # Far field of the angular displacement -/

@[expose] public section

namespace LeanSolid.Elastostatics.Eshelby

open LeanSolid.Math MeasureTheory Filter
open scoped Topology

/-- The projected polar belt is rescaled to the fixed interval `[-1,1]`.
The azimuth integral is evaluated at the polar cosine `s / r`. -/
theorem angularAverage_sectionProfile_eq_fixedInterval (g : ℝ → ℝ → ℝ)
    (hg : Continuous (Function.uncurry g)) (r : ℝ) (hr : 1 ≤ r) :
    angularAverage (fun θ φ => g θ φ * sectionProfile (r * Real.cos θ)) =
      (∫ s in (-1 : ℝ)..1, s * azimuthIntegral g (Real.arccos (s / r))) / (4 * Real.pi * r) := by
  let a := Real.arccos r⁻¹
  let b := Real.arccos (-r⁻¹)
  let H (t : ℝ) := azimuthIntegral g (Real.arccos t)
  let f (t : ℝ) := (r * t) * H t
  have hpos : 0 < r := zero_lt_one.trans_le hr
  have hInv : r⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hr
  have hInv₀ : 0 ≤ r⁻¹ := inv_nonneg.mpr hpos.le
  have ha : Real.cos a = r⁻¹ := Real.cos_arccos (by linarith) hInv
  have hb : Real.cos b = -r⁻¹ := Real.cos_arccos (by linarith) (by linarith)
  have hab : a ≤ b := (Real.strictAntiOn_cos.le_iff_ge
    ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩ ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩).mp
    (by rw [hb, ha]; linarith)
  have hf : Continuous f := (continuous_const.mul continuous_id).mul
    ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hg _ _).comp
      Real.continuous_arccos)
  have hsub := intervalIntegral.integral_comp_mul_deriv (f := Real.cos) (f' := fun x => -Real.sin x)
    (a := a) (b := b) (fun x _ => Real.hasDerivAt_cos x) Real.continuous_sin.neg.continuousOn hf
  rw [ha, hb, intervalIntegral.integral_symm (-r⁻¹) r⁻¹] at hsub
  have hpolar : (∫ θ in a..b, (∫ φ in (0 : ℝ)..(2 * Real.pi),
      g θ φ * (r * Real.cos θ) * Real.sin θ)) = ∫ t in (-r⁻¹)..r⁻¹, f t := by
    apply neg_injective
    rw [← hsub, ← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro θ hθ
    rw [Set.uIcc_of_le hab] at hθ
    have hθ₀ : 0 ≤ θ := (Real.arccos_nonneg _).trans hθ.1
    have hθπ : θ ≤ Real.pi := hθ.2.trans (Real.arccos_le_pi _)
    simp only [Function.comp_apply, f, H, Real.arccos_cos hθ₀ hθπ, azimuthIntegral]
    simp_rw [mul_assoc, intervalIntegral.integral_mul_const]
    ring
  rw [angularAverage_sectionProfile_eq_polarBelt g r hr, hpolar]
  have hscale := intervalIntegral.integral_comp_mul_left (a := (-1 : ℝ)) (b := 1) f
    (inv_ne_zero hpos.ne')
  have hs : (∫ t in (-r⁻¹)..r⁻¹, f t) = r⁻¹ * ∫ s in (-1 : ℝ)..1, s * H (s / r) := by
    have h := congrArg (fun z : ℝ => r⁻¹ * z) hscale
    simp only [inv_inv, smul_eq_mul, mul_neg, mul_one, inv_mul_cancel_left₀ hpos.ne'] at h
    rw [← h]
    congr 1
    apply intervalIntegral.integral_congr
    intro s _
    dsimp only [f]
    rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul, div_eq_mul_inv, mul_comm s r⁻¹]
  rw [hs]
  ring

/-- The weighted integral cancels its constant term and retains the moment
of degree two in its derivative at the origin. -/
theorem hasDerivAt_weighted_sectionIntegral (H : ℝ → ℝ)
    (hH : ContDiffOn ℝ 1 H (Set.Ioo (-1 : ℝ) 1)) :
    HasDerivAt (fun a => ∫ s in (-1 : ℝ)..1, s * H (a * s))
      ((2 / 3 : ℝ) * deriv H 0) 0 := by
  let U := Set.Ioo (-1 : ℝ) 1
  let K := Set.Icc (-1 : ℝ) 1
  let F (a s : ℝ) := s * H (a * s)
  have hU : IsOpen U := isOpen_Ioo
  have h0 : (0 : ℝ) ∈ U := by norm_num [U]
  have hb (z : ℝ × ℝ) (hz : z ∈ U ×ˢ K) : z.1 * z.2 ∈ U := by
    have h₁ : |z.1| < 1 := abs_lt.mpr hz.1
    have h₂ : |z.2| ≤ 1 := abs_le.mpr hz.2
    apply abs_lt.mp
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) h₂).trans_lt h₁
  have hmul : ContDiff ℝ 1 (fun z : ℝ × ℝ => z.1 * z.2) := contDiff_fst.mul contDiff_snd
  have hF₁ : ContinuousOn (Function.uncurry F) (U ×ˢ K) := by
    have h := hH.comp hmul.contDiffOn hb
    exact (contDiffOn_snd.mul h).continuousOn
  have hDiff (a s : ℝ) (ha : a ∈ U) (hs : s ∈ K) :
      HasDerivAt (fun x => F x s) (s ^ 2 * deriv H (a * s)) a := by
    have hh := (hH.contDiffAt (hU.mem_nhds (hb (a, s) ⟨ha, hs⟩))).differentiableAt (by simp)
    have hd := hh.hasDerivAt.comp a ((hasDerivAt_id a).mul_const s)
    have he := hd.const_mul s
    have heq : s * (deriv H (a * s) * (1 * s)) = s ^ 2 * deriv H (a * s) := by ring
    simpa only [F, Function.comp_apply, id_eq, heq] using he
  have hF₃ : ContinuousOn (fun z : ℝ × ℝ => fderiv ℝ (fun a => F a z.2) z.1) (U ×ˢ K) := by
    have hd : ContinuousOn (deriv H) U := hH.continuousOn_deriv_of_isOpen hU le_rfl
    have hc : ContinuousOn (fun z : ℝ × ℝ => z.2 ^ 2 * deriv H (z.1 * z.2)) (U ×ˢ K) :=
      (continuousOn_snd.pow 2).mul (hd.comp hmul.continuous.continuousOn hb)
    have hc' : ContinuousOn (fun z : ℝ × ℝ =>
        (z.2 ^ 2 * deriv H (z.1 * z.2)) • ContinuousLinearMap.id ℝ ℝ) (U ×ˢ K) :=
      hc.smul continuousOn_const
    apply hc'.congr
    intro z hz
    dsimp only
    rw [(hDiff z.1 z.2 hz.1 hz.2).hasFDerivAt.fderiv]
    ext
    simp [mul_comm]
  have h := hasFDerivAt_integral_of_continuousOn_fderiv (μ := volume)
    (hU.mem_nhds h0) (k := K) isCompact_Icc (s := Set.Ioc (-1 : ℝ) 1)
    measurableSet_Ioc measure_Ioc_lt_top.ne Set.Ioc_subset_Icc_self hF₁
    (fun s hs a ha => (hDiff a s ha hs).differentiableAt.differentiableWithinAt) hF₃
  have hd := h.hasDerivAt
  have he : (∫ s in Set.Ioc (-1 : ℝ) 1, fderiv ℝ (fun a => F a s) 0) 1 =
      (2 / 3 : ℝ) * deriv H 0 := by
    have hint : IntegrableOn (fun s => fderiv ℝ (fun a => F a s) 0) (Set.Ioc (-1 : ℝ) 1) := by
      have hc : ContinuousOn (fun s : ℝ => (s ^ 2 * deriv H 0) • ContinuousLinearMap.id ℝ ℝ) K := by
        exact ((continuous_id.pow 2).mul continuous_const).continuousOn.smul continuousOn_const
      apply (hc.integrableOn_compact isCompact_Icc |>.mono_set Set.Ioc_subset_Icc_self).congr_fun
        _ measurableSet_Ioc
      intro s hs
      dsimp only
      rw [(hDiff 0 s h0 (Set.Ioc_subset_Icc_self hs)).hasFDerivAt.fderiv, zero_mul]
      ext
      simp [mul_comm]
    change (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ))
      (∫ s in Set.Ioc (-1 : ℝ) 1, fderiv ℝ (fun a => F a s) 0) = _
    rw [← (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).integral_comp_comm hint]
    change (∫ s in Set.Ioc (-1 : ℝ) 1, (fderiv ℝ (fun a => F a s) 0) 1) = _
    rw [← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    have hcalc : (∫ s in (-1 : ℝ)..1, s ^ 2 * deriv H 0) = (2 / 3 : ℝ) * deriv H 0 := by
      rw [intervalIntegral.integral_mul_const, integral_pow]
      norm_num
    rw [← hcalc]
    apply intervalIntegral.integral_congr
    intro s hs
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hs
    dsimp only
    rw [fderiv_apply_one_eq_deriv, (hDiff 0 s h0 hs).deriv, zero_mul]
  rw [he] at hd
  simpa only [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)] using hd

/-- Far along a ray the angular displacement has a leading inverse-square
term given by the derivative of the azimuth integral at the equator. -/
theorem tendsto_sq_mul_angularAverage_sectionProfile (g : ℝ → ℝ → ℝ)
    (hg : Continuous (Function.uncurry g))
    (h : ContDiffOn ℝ 1 (fun s => azimuthIntegral g (Real.arccos s)) (Set.Ioo (-1 : ℝ) 1)) :
    Tendsto (fun r : ℝ => r ^ 2 * angularAverage (fun θ φ => g θ φ * sectionProfile (r * Real.cos θ)))
      atTop (𝓝 (deriv (fun s => azimuthIntegral g (Real.arccos s)) 0 / (6 * Real.pi))) := by
  let H (s : ℝ) := azimuthIntegral g (Real.arccos s)
  let J (a : ℝ) := ∫ s in (-1 : ℝ)..1, s * H (a * s)
  have hJ₀ : J 0 = 0 := by
    unfold J
    simp only [zero_mul, intervalIntegral.integral_mul_const]
    have hzero : (∫ s in (-1 : ℝ)..1, s) = 0 := by
      simpa only [pow_one] using (show (∫ s in (-1 : ℝ)..1, s ^ (1 : ℕ)) = 0 by
        rw [integral_pow]; norm_num)
    rw [hzero, zero_mul]
  have hJ : HasDerivAt J ((2 / 3 : ℝ) * deriv H 0) 0 := hasDerivAt_weighted_sectionIntegral H h
  have hlim := (hJ.tendsto_slope_zero_right.comp
    (tendsto_inv_atTop_nhdsGT_zero (𝕜 := ℝ))).div_const (4 * Real.pi)
  simp only [Function.comp_def, inv_inv, zero_add, hJ₀, sub_zero, smul_eq_mul] at hlim
  have hconst : ((2 / 3 : ℝ) * deriv H 0) / (4 * Real.pi) = deriv H 0 / (6 * Real.pi) := by ring
  rw [hconst] at hlim
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
  rw [angularAverage_sectionProfile_eq_fixedInterval g hg r hr]
  change r * J r⁻¹ / (4 * Real.pi) = r ^ 2 *
    ((∫ s in (-1 : ℝ)..1, s * H (s / r)) / (4 * Real.pi * r))
  have he : J r⁻¹ = ∫ s in (-1 : ℝ)..1, s * H (s / r) := by
    unfold J
    simp only [div_eq_mul_inv, mul_comm r⁻¹]
  rw [he]
  field_simp [Real.pi_ne_zero, (zero_lt_one.trans_le hr).ne']

local notation "E" => EuclideanSpace ℝ (Fin 3)

/-- The leading far-field coefficient along a normalized ray is the
equatorial derivative of the acoustic response in an adapted frame. -/
theorem tendsto_sq_mul_angularDisplacement_ray (e : Ellipsoid) (lam mu : ℝ)
    (τ : Tensor 3) (j : Fin 3) (hμ : mu ≠ 0) (hLong : lam + 2 * mu ≠ 0)
    (T : E ≃ₗᵢ[ℝ] E) (u : E) (hT : T (WithLp.toLp 2 (sphereDirection 0 0)) = u) :
    let g := fun θ φ => directionResponse e lam mu τ (T (WithLp.toLp 2 (sphereDirection θ φ))) j
    Tendsto (fun r : ℝ => r ^ 2 * angularDisplacement e lam mu τ (e.denormalized (r • u.ofLp)) j)
      atTop (𝓝 (deriv (fun s => azimuthIntegral g (Real.arccos s)) 0 / (6 * Real.pi))) := by
  intro g
  have hg : ContDiff ℝ ⊤ (Function.uncurry g) :=
    contDiff_polarFrame_directionResponse e lam mu τ j hμ hLong T
  let G (p : (ℝ × ℝ) × ℝ) := g p.1.2 p.2
  have hG : ContDiffOn ℝ 1 G (((Set.univ : Set ℝ) ×ˢ (Set.univ : Set ℝ)) ×ˢ (Set.univ : Set ℝ)) := by
    let Q (p : (ℝ × ℝ) × ℝ) := (p.1.2, p.2)
    have hQ : ContDiff ℝ 1 Q := contDiff_fst.snd.prodMk contDiff_snd
    change ContDiffOn ℝ 1 (Function.uncurry g ∘ Q) _
    exact ((hg.of_le (by simp)).comp hQ).contDiffOn
  have hAzOn := contDiffOn_parametric_azimuthIntegral (s := (Set.univ : Set ℝ)) isOpen_univ
    (fun _ => g) hG
  have hAz : ContDiff ℝ 1 (azimuthIntegral g) := by
    rw [← contDiffOn_univ]
    let Q (θ : ℝ) := ((0 : ℝ), θ)
    have hQ : ContDiff ℝ 1 Q := contDiff_const.prodMk contDiff_id
    change ContDiffOn ℝ 1 ((fun p : ℝ × ℝ => azimuthIntegral g p.2) ∘ Q) Set.univ
    exact hAzOn.comp hQ.contDiffOn (fun _ _ => ⟨Set.mem_univ _, Set.mem_univ _⟩)
  have hcos : ContDiffOn ℝ 1 Real.arccos (Set.Ioo (-1 : ℝ) 1) := fun s hs =>
    (Real.contDiffAt_arccos hs.1.ne' hs.2.ne).contDiffWithinAt
  have hH : ContDiffOn ℝ 1 (fun s => azimuthIntegral g (Real.arccos s)) (Set.Ioo (-1 : ℝ) 1) :=
    hAz.comp_contDiffOn hcos
  apply (tendsto_sq_mul_angularAverage_sectionProfile g hg.continuous hH).congr
  intro r
  rw [angularDisplacement_eq_polarFrame e lam mu τ j hμ hLong T u r hT]

/-- In the polar-cosine chart, the derivative at the equator is the north
pole direction, independent of the azimuth. -/
theorem hasDerivAt_sphereDirection_arccos_zero (φ : ℝ) :
    HasDerivAt (fun s => sphereDirection (Real.arccos s) φ) (sphereDirection 0 0) 0 := by
  have ha : HasDerivAt Real.arccos (-1) 0 := by
    simpa using Real.hasDerivAt_arccos (x := 0) (by norm_num) (by norm_num)
  have hs : HasDerivAt (fun s => Real.sin (Real.arccos s)) 0 0 := by
    simpa only [Function.comp_def, Real.arccos_zero, Real.cos_pi_div_two, zero_mul] using
      (Real.hasDerivAt_sin (Real.arccos 0)).comp 0 ha
  have hc : HasDerivAt (fun s => Real.cos (Real.arccos s)) 1 0 := by
    simpa only [Function.comp_def, Real.arccos_zero, Real.sin_pi_div_two, neg_mul_neg, one_mul] using
      (Real.hasDerivAt_cos (Real.arccos 0)).comp 0 ha
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · change HasDerivAt (fun s => Real.sin (Real.arccos s) * Real.cos φ) (Real.sin 0 * Real.cos 0) 0
    simpa only [Real.sin_zero, zero_mul] using hs.mul_const (Real.cos φ)
  · change HasDerivAt (fun s => Real.sin (Real.arccos s) * Real.sin φ) (Real.sin 0 * Real.sin 0) 0
    simpa only [Real.sin_zero, zero_mul] using hs.mul_const (Real.sin φ)
  · change HasDerivAt (fun s => Real.cos (Real.arccos s)) (Real.cos 0) 0
    rwa [Real.cos_zero]

/-- The equatorial derivative of the rotated response is the response's
Cartesian differential applied to the observation axis. -/
theorem hasDerivAt_equatorial_directionResponse (e : Ellipsoid) (lam mu : ℝ)
    (τ : Tensor 3) (j : Fin 3) (hμ : mu ≠ 0) (hLong : lam + 2 * mu ≠ 0)
    (T : E ≃ₗᵢ[ℝ] E) (u : E) (hT : T (WithLp.toLp 2 (sphereDirection 0 0)) = u) (φ : ℝ) :
    HasDerivAt (fun s => directionResponse e lam mu τ
      (T (WithLp.toLp 2 (sphereDirection (Real.arccos s) φ))) j)
      (fderiv ℝ (fun z => directionResponse e lam mu τ z j)
        (T (WithLp.toLp 2 (sphereDirection (Real.pi / 2) φ))) u) 0 := by
  let L : Vector 3 →L[ℝ] E := T.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap
  let S (s : ℝ) := sphereDirection (Real.arccos s) φ
  let R (z : E) := directionResponse e lam mu τ z j
  have hLS : HasDerivAt (L ∘ S) u 0 := by
    have hS : HasDerivAt S (sphereDirection 0 0) 0 :=
      hasDerivAt_sphereDirection_arccos_zero φ
    have h := (L.hasFDerivAt (x := S 0)).comp_hasDerivAt 0 hS
    exact (show L (sphereDirection 0 0) = u from hT) ▸ h
  have hn : L (S 0) ≠ 0 := by
    intro h
    have hs : (WithLp.toLp 2 (S 0) : E) = 0 := T.injective (h.trans T.map_zero.symm)
    have hv : S 0 = 0 := congrArg WithLp.ofLp hs
    have hsq := sphereDirection_sq_sum (Real.arccos 0) φ
    change sphereDirection (Real.arccos 0) φ = 0 at hv
    rw [hv] at hsq
    simp at hsq
  have hopen : IsOpen {z : E | z ≠ 0} := isClosed_singleton.isOpen_compl
  have hR : DifferentiableAt ℝ R (L (S 0)) :=
    ((contDiffOn_directionResponse e lam mu τ j hμ hLong).contDiffAt
      (hopen.mem_nhds hn)).differentiableAt (by simp)
  have h := hR.hasFDerivAt.comp_hasDerivAt 0 hLS
  change HasDerivAt _ (fderiv ℝ R (T (WithLp.toLp 2 (sphereDirection (Real.arccos 0) φ))) u) 0 at h
  rw [Real.arccos_zero] at h
  with_unfolding_all exact h

/-- Differentiate an azimuth integral in its parameter, keeping the azimuth
interval fixed. Joint smoothness provides continuity on the compact interval. -/
theorem hasDerivAt_azimuthIntegral_parameter {U : Set ℝ} (hU : IsOpen U)
    {a : ℝ} (ha : a ∈ U) (F : ℝ × ℝ → ℝ)
    (hF : ContDiffOn ℝ 1 F (U ×ˢ Set.univ)) :
    HasDerivAt (fun x => ∫ φ in (0 : ℝ)..(2 * Real.pi), F (x, φ))
      (∫ φ in (0 : ℝ)..(2 * Real.pi), deriv (fun x => F (x, φ)) a) a := by
  let b : ℝ := 2 * Real.pi
  let K := Set.Icc (0 : ℝ) b
  let I := Set.Ioc (0 : ℝ) b
  let D (p : ℝ × ℝ) := fderiv ℝ (fun x => F (x, p.2)) p.1
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hDiff (p : ℝ × ℝ) (hp : p.1 ∈ U) :
      HasFDerivAt (fun x => F (x, p.2))
        ((fderiv ℝ F p).comp (ContinuousLinearMap.inl ℝ ℝ ℝ)) p.1 := by
    have hd := (hF.contDiffAt ((hU.prod isOpen_univ).mem_nhds
      (show p ∈ U ×ˢ Set.univ from ⟨hp, Set.mem_univ _⟩))).differentiableAt (by simp)
    exact hd.hasFDerivAt.comp p.1 (hasFDerivAt_prodMk_left p.1 p.2)
  have hD : ContinuousOn D (U ×ˢ K) := by
    have hc := (hF.continuousOn_fderiv_of_isOpen (hU.prod isOpen_univ) le_rfl).clm_comp
      (continuousOn_const (c := ContinuousLinearMap.inl ℝ ℝ ℝ))
    apply (hc.mono (Set.prod_mono_right (Set.subset_univ K))).congr
    intro p hp
    exact (hDiff p hp.1).fderiv
  have h := hasFDerivAt_integral_of_continuousOn_fderiv (μ := volume)
    (hU.mem_nhds ha) (k := K) isCompact_Icc (s := I)
    (F := fun x φ => F (x, φ))
    measurableSet_Ioc measure_Ioc_lt_top.ne Set.Ioc_subset_Icc_self
    (hF.continuousOn.mono (Set.prod_mono_right (Set.subset_univ K)))
    (fun φ _ x hx => (hDiff (x, φ) hx).differentiableAt.differentiableWithinAt) hD
  have hint : IntegrableOn (fun φ => D (a, φ)) I := by
    have hc : ContinuousOn (fun φ => D (a, φ)) K :=
      hD.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hp => ⟨ha, hp⟩)
    exact (hc.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
  have hd := h.hasDerivAt
  change HasDerivAt (fun x => ∫ φ in I, F (x, φ))
    ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)) (∫ φ in I, D (a, φ))) a at hd
  rw [← (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).integral_comp_comm hint] at hd
  change HasDerivAt (fun x => ∫ φ in (0 : ℝ)..b, F (x, φ))
    (∫ φ in (0 : ℝ)..b, deriv (fun x => F (x, φ)) a) a
  rw [intervalIntegral.integral_of_le hb]
  simp_rw [intervalIntegral.integral_of_le hb]
  exact hd

/-- The ray coefficient is a circle integral of the Cartesian differential
of the acoustic response evaluated on the ray axis. -/
theorem tendsto_sq_mul_angularDisplacement_ray_eq_integral (e : Ellipsoid) (lam mu : ℝ)
    (τ : Tensor 3) (j : Fin 3) (hμ : mu ≠ 0) (hLong : lam + 2 * mu ≠ 0)
    (T : E ≃ₗᵢ[ℝ] E) (u : E) (hT : T (WithLp.toLp 2 (sphereDirection 0 0)) = u) :
    Tendsto (fun r : ℝ => r ^ 2 * angularDisplacement e lam mu τ (e.denormalized (r • u.ofLp)) j)
      atTop (𝓝 ((∫ φ in (0 : ℝ)..(2 * Real.pi),
        fderiv ℝ (fun z => directionResponse e lam mu τ z j)
          (T (WithLp.toLp 2 (sphereDirection (Real.pi / 2) φ))) u) / (6 * Real.pi))) := by
  let g (θ φ : ℝ) := directionResponse e lam mu τ (T (WithLp.toLp 2 (sphereDirection θ φ))) j
  let F (p : ℝ × ℝ) := g (Real.arccos p.1) p.2
  let U := Set.Ioo (-1 : ℝ) 1
  have h0 : (0 : ℝ) ∈ U := by norm_num [U]
  have hcos : ContDiffOn ℝ 1 Real.arccos U := fun s hs =>
    (Real.contDiffAt_arccos hs.1.ne' hs.2.ne).contDiffWithinAt
  have hg : ContDiff ℝ 1 (Function.uncurry g) :=
    (contDiff_polarFrame_directionResponse e lam mu τ j hμ hLong T).of_le (by simp)
  have hF : ContDiffOn ℝ 1 F (U ×ˢ Set.univ) := by
    have hfirst : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => Real.arccos p.1)
        (U ×ˢ Set.univ) := hcos.comp contDiffOn_fst (fun _ hp => hp.1)
    have hpair := hfirst.prodMk (contDiffOn_snd (s := U ×ˢ (Set.univ : Set ℝ)))
    change ContDiffOn ℝ 1 (Function.uncurry g ∘ fun p : ℝ × ℝ => (Real.arccos p.1, p.2)) _
    exact hg.comp_contDiffOn hpair
  have hd := (hasDerivAt_azimuthIntegral_parameter isOpen_Ioo h0 F hF).deriv
  change deriv (fun s => azimuthIntegral g (Real.arccos s)) 0 = _ at hd
  have h := tendsto_sq_mul_angularDisplacement_ray e lam mu τ j hμ hLong T u hT
  change Tendsto _ atTop (𝓝 (deriv (fun s => azimuthIntegral g (Real.arccos s)) 0 / _)) at h
  rw [hd] at h
  have he (φ : ℝ) : deriv (fun x => F (x, φ)) 0 =
      fderiv ℝ (fun z => directionResponse e lam mu τ z j)
        (T (WithLp.toLp 2 (sphereDirection (Real.pi / 2) φ))) u :=
    (hasDerivAt_equatorial_directionResponse e lam mu τ j hμ hLong T u hT φ).deriv
  simpa only [he] using h

end LeanSolid.Elastostatics.Eshelby
