module

public import LeanSolid.Elastostatics.Eshelby.KelvinBallLimit
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Uniform cancellation on a thin polar belt -/

@[expose] public section
namespace LeanSolid.Elastostatics.Eshelby
open LeanSolid.Math MeasureTheory
open scoped NNReal

local notation "E" => EuclideanSpace ℝ (Fin 3)

theorem lipschitz_directionResponse_sphere (e : Ellipsoid) (lam mu : ℝ)
    (τ : Tensor 3) (j : Fin 3) (hm : mu ≠ 0) (hl : lam + 2 * mu ≠ 0) :
    ∃ K, LipschitzOnWith K (fun z => directionResponse e lam mu τ z j)
      (Metric.sphere (0 : E) 1) := by
  apply LocallyLipschitzOn.exists_lipschitzOnWith_of_compact (isCompact_sphere _ _)
  intro z hz
  have hn : z ≠ 0 := norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp hz]; norm_num)
  have hc := (contDiffOn_directionResponse e lam mu τ j hm hl).contDiffAt
    (isOpen_ne.mem_nhds hn)
  obtain ⟨K,t,ht,hK⟩ := (hc.of_le (by simp)).exists_lipschitzOnWith
  exact ⟨K,t,mem_nhdsWithin_of_mem_nhds ht,hK⟩

noncomputable def polarPoint (t φ : ℝ) : E := WithLp.toLp 2 (sphereDirection (Real.arccos t) φ)

theorem polarPoint_mem (t φ : ℝ) : polarPoint t φ ∈ Metric.sphere (0 : E) 1 := by
  rw [mem_sphere_zero_iff_norm]
  have h : ‖polarPoint t φ‖ ^ 2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simpa [polarPoint, Real.norm_eq_abs] using sphereDirection_sq_sum (Real.arccos t) φ
  nlinarith [norm_nonneg (polarPoint t φ)]

theorem polarPoint_reflection {t : ℝ} (ht : |t| ≤ 1) (φ : ℝ) :
    dist (polarPoint t φ) (polarPoint (-t) φ) = 2 * |t| := by
  have he : polarPoint t φ - polarPoint (-t) φ = EuclideanSpace.single 2 (2 * t) := by
    ext i
    fin_cases i <;> simp [polarPoint, sphereDirection, ContinuumMechanics.Spherical.radial,
      Real.arccos_neg, Real.cos_arccos (abs_le.mp ht).1 (abs_le.mp ht).2,
      EuclideanSpace.single, two_mul]
  rw [dist_eq_norm, he, PiLp.norm_single, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]

theorem azimuth_reflection_bound (g : ℝ → ℝ → ℝ) (hg : Continuous (Function.uncurry g))
    {K : ℝ} {t : ℝ} (h : ∀ φ, ‖g (Real.arccos t) φ - g (Real.arccos (-t)) φ‖ ≤ K) :
    ‖azimuthIntegral g (Real.arccos t) - azimuthIntegral g (Real.arccos (-t))‖ ≤
      K * (2 * Real.pi) := by
  have hc (θ : ℝ) : Continuous (g θ) := hg.comp (continuous_const.prodMk continuous_id)
  unfold azimuthIntegral
  rw [← intervalIntegral.integral_sub ((hc _).intervalIntegrable _ _) ((hc _).intervalIntegrable _ _)]
  simpa only [sub_zero, abs_of_pos (by positivity : 0 < 2 * Real.pi)] using
    intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 2 * Real.pi)
      (f := fun φ => g (Real.arccos t) φ - g (Real.arccos (-t)) φ) (fun φ _ => h φ)

private theorem reflection_integral_bound (f : ℝ → ℝ) (hf : Continuous f) {B : ℝ}
    (h : ∀ s : ℝ, |s| ≤ 1 → ‖f s + f (-s)‖ ≤ B) :
    ‖∫ s in (-1 : ℝ)..1, f s‖ ≤ B := by
  have he : (∫ s in (-1 : ℝ)..1, f (-s)) = ∫ s in (-1 : ℝ)..1, f s := by
    rw [intervalIntegral.integral_comp_neg, neg_neg]
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := (-1 : ℝ)) (b := 1)
    (f := fun s => f s + f (-s)) (C := B) (fun s hs => h s (by
      rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hs
      exact abs_le.mpr ⟨hs.1.le,hs.2⟩))
  rw [intervalIntegral.integral_add (hf.intervalIntegrable _ _)
    ((show Continuous (fun s => f (-s)) from hf.comp continuous_neg).intervalIntegrable _ _), he, ← two_mul, norm_mul] at hb
  norm_num at hb
  rw [Real.norm_eq_abs]
  linarith


/-- Opposite latitudes eliminate the constant term of the azimuthal response. -/
theorem polarBelt_decay (g : ℝ → ℝ → ℝ) (hg : Continuous (Function.uncurry g))
    {K : ℝ} (hk : 0 ≤ K)
    (h : ∀ t : ℝ, |t| ≤ 1 → ∀ φ, ‖g (Real.arccos t) φ - g (Real.arccos (-t)) φ‖ ≤
      K * (2 * |t|)) (r : ℝ) (hr : 1 ≤ r) :
    r ^ 2 * ‖angularAverage (fun θ φ => g θ φ * sectionProfile (r * Real.cos θ))‖ ≤ K := by
  have hp : 0 < r := zero_lt_one.trans_le hr
  let H := fun t => azimuthIntegral g (Real.arccos t)
  have hc : Continuous H :=
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hg _ _).comp
      Real.continuous_arccos
  let f := fun s => s * H (s / r)
  have hf : Continuous f := continuous_id.mul (hc.comp (continuous_id.div_const _))
  have hb (s : ℝ) (hs : |s| ≤ 1) : ‖f s + f (-s)‖ ≤ K * (2 * (1 / r)) * (2 * Real.pi) := by
    have ht : |s / r| ≤ 1 / r := by
      rw [abs_div, abs_of_pos hp]
      exact div_le_div_of_nonneg_right hs hp.le
    have hu := ht.trans ((div_le_one hp).mpr hr)
    have ha := azimuth_reflection_bound g hg (h _ hu)
    unfold f
    rw [neg_div, neg_mul, ← sub_eq_add_neg, ← mul_sub, norm_mul, Real.norm_eq_abs]
    apply le_trans (mul_le_of_le_one_left (norm_nonneg _) hs)
    exact ha.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht (by norm_num)) hk) (by positivity))
  have hi := reflection_integral_bound f hf hb
  rw [angularAverage_sectionProfile_eq_fixedInterval g hg r hr, norm_div,
    Real.norm_of_nonneg (by positivity : 0 ≤ 4 * Real.pi * r)]
  refine le_trans (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right hi (by positivity : 0 ≤ 4 * Real.pi * r)) (sq_nonneg r)) ?_
  apply le_of_eq
  field_simp
  ring


theorem angularDisplacement_exterior_bound (e : Ellipsoid) (lam mu : ℝ)
    (τ : Tensor 3) (j : Fin 3) (hm : mu ≠ 0) (hl : lam + 2 * mu ≠ 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ u : E, ‖u‖ = 1 → ∀ r : ℝ, 1 ≤ r →
      r ^ 2 * ‖angularDisplacement e lam mu τ (e.denormalized (r • u.ofLp)) j‖ ≤ K := by
  obtain ⟨K, hK⟩ := lipschitz_directionResponse_sphere e lam mu τ j hm hl
  refine ⟨K, K.coe_nonneg, ?_⟩
  intro u hu r hr
  obtain ⟨T,hT⟩ := exists_polarFrame u hu
  rw [angularDisplacement_eq_polarFrame e lam mu τ j hm hl T u r hT]
  apply polarBelt_decay (fun θ φ => directionResponse e lam mu τ (T (WithLp.toLp 2 (sphereDirection θ φ))) j) (contDiff_polarFrame_directionResponse e lam mu τ j hm hl T).continuous
    K.coe_nonneg _ r hr
  intro t ht φ
  have hs (x : ℝ) : T (polarPoint x φ) ∈ Metric.sphere (0 : E) 1 := by
    rw [mem_sphere_zero_iff_norm, T.norm_map, mem_sphere_zero_iff_norm.mp (polarPoint_mem x φ)]
  have hb := hK.dist_le_mul _ (hs t) _ (hs (-t))
  rw [T.dist_map, polarPoint_reflection ht, dist_eq_norm] at hb
  exact hb


theorem angularDisplacement_bounded (e : Ellipsoid) (lam mu : ℝ)
    (τ : Tensor 3) (j : Fin 3) (hm : mu ≠ 0) (hl : lam + 2 * mu ≠ 0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖angularDisplacement e lam mu τ x j‖ ≤ M := by
  let w := fun p : ℝ × ℝ => angularResponse e lam mu τ p.1 p.2 j * Real.sin p.1
  have hw : Continuous w := (continuous_angularResponse e lam mu τ hm hl j).mul
    (Real.continuous_sin.comp continuous_fst)
  obtain ⟨C,hC⟩ := ((isCompact_uIcc (a := 0) (b := Real.pi)).prod
    (isCompact_uIcc (a := 0) (b := 2 * Real.pi))).exists_bound_of_continuousOn hw.continuousOn
  refine ⟨|C| * |2 * Real.pi - 0| * |Real.pi - 0| / ‖4 * Real.pi‖, by positivity, ?_⟩
  intro x
  unfold angularDisplacement angularAverage
  rw [norm_div]
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro θ hθ
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro φ hφ
  rw [mul_right_comm, norm_mul]
  have hp (s : ℝ) : ‖sectionProfile s‖ ≤ 1 := by
    unfold sectionProfile
    split
    · rw [Real.norm_eq_abs]; exact le_of_lt (by assumption)
    · simp
  exact (mul_le_of_le_one_right (norm_nonneg _) (hp _)).trans
    ((hC (θ, φ) ⟨Set.uIoc_subset_uIcc hθ, Set.uIoc_subset_uIcc hφ⟩).trans (le_abs_self _))


/-- The dominating constant does not depend on source radius or direction. -/
theorem ballDipole_uniform_bound (lam mu : ℝ) (τ : Tensor 3) (j : Fin 3)
    (hm : mu ≠ 0) (hl : lam + 2 * mu ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 < r → ∀ x : E, x ≠ 0 →
      ‖ballDipole lam mu τ j r x‖ ≤ C / ‖x‖ ^ 2 := by
  obtain ⟨K,hK,hout⟩ := angularDisplacement_exterior_bound referenceBall lam mu τ j hm hl
  obtain ⟨M,hM,hin⟩ := angularDisplacement_bounded referenceBall lam mu τ j hm hl
  refine ⟨max K M / (4 * Real.pi / 3), by positivity, ?_⟩
  intro r hr x hx
  have hp := norm_pos_iff.mpr hx
  have hb : (r * ‖x‖) ^ 2 * ‖angularDisplacement referenceBall lam mu τ (r • x.ofLp) j‖ ≤
      max K M := by
    rcases le_total (r * ‖x‖) 1 with h | h
    · have hs : (r * ‖x‖) ^ 2 ≤ 1 := by nlinarith [mul_pos hr hp]
      exact (mul_le_of_le_one_left (norm_nonneg _) hs).trans ((hin _).trans (le_max_right _ _))
    let u := ‖x‖⁻¹ • x
    have hu : ‖u‖ = 1 := by
      unfold u
      rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hp.ne']
    have he : (r * ‖x‖) • u = r • x := by rw [mul_smul, show ‖x‖ • u = x from smul_inv_smul₀ hp.ne' x]
    have hd : referenceBall.denormalized ((r * ‖x‖) • u.ofLp) = r • x.ofLp := by
      funext i
      simpa [referenceBall, Ellipsoid.denormalized] using congrArg (fun z : E => z i) he
    have hh := hout u hu _ h
    rw [hd] at hh
    exact hh.trans (le_max_left _ _)
  unfold ballDipole
  rw [norm_div, norm_mul, Real.norm_of_nonneg (sq_nonneg r),
    Real.norm_of_nonneg (by positivity : 0 ≤ 4 * Real.pi / 3)]
  rw [div_right_comm (max K M), div_le_div_iff_of_pos_right (by positivity), le_div_iff₀ (by positivity)]
  rw [mul_pow, mul_right_comm] at hb
  exact hb


private theorem projection_continuous (e : Ellipsoid) :
    Continuous (fun p : (Vector 3 × ℝ) × ℝ =>
      e.projection p.1.1 (sphereDirection p.1.2 p.2)) := by
  unfold Ellipsoid.projection Ellipsoid.normalized
  apply continuous_finsetSum
  intro i _
  have hs : Continuous (fun p : (Vector 3 × ℝ) × ℝ => sphereDirection p.1.2 p.2 i) := by
    fin_cases i <;> simp only [sphereDirection, ContinuumMechanics.Spherical.radial] <;> fun_prop
  exact hs.mul ((((continuous_apply i).comp (continuous_fst.comp continuous_fst)).sub
    continuous_const).div_const _)

private theorem measurable_polar_integral {X : Type*} [MeasurableSpace X]
    (f : (X × ℝ) × ℝ → ℝ) (hf : Measurable f) :
    Measurable (fun x => (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      f ((x, θ), φ)) / (4 * Real.pi)) := by
  simp_rw [intervalIntegral.integral_of_le Real.pi_pos.le,
    intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  have hi := hf.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Set.Ioc 0 (2 * Real.pi)))
  have ho := hi.integral_prod_right' (ν := volume.restrict (Set.Ioc 0 Real.pi))
  exact ho.measurable.div_const _

theorem measurable_angularDisplacement_component (e : Ellipsoid) (lam mu : ℝ)
    (τ : Tensor 3) (j : Fin 3) (hm : mu ≠ 0) (hl : lam + 2 * mu ≠ 0) :
    Measurable (fun x => angularDisplacement e lam mu τ x j) := by
  have hmeas : Measurable sectionProfile :=
    measurable_id.ite (isOpen_lt continuous_abs continuous_const).measurableSet measurable_const
  have hangle : Continuous (fun p : (Vector 3 × ℝ) × ℝ => (p.1.2, p.2)) := by fun_prop
  have hb := projection_continuous e
  have hw := (continuous_angularResponse e lam mu τ hm hl j).comp hangle
  have hf := (hw.measurable.mul (hmeas.comp hb.measurable)).mul
    (Real.continuous_sin.comp (continuous_fst.comp hangle)).measurable
  exact measurable_polar_integral _ hf

end LeanSolid.Elastostatics.Eshelby
