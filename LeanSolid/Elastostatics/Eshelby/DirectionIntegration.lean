module

public import LeanSolid.Elastostatics.Eshelby.AngularMoments
public import LeanSolid.Elastostatics.Eshelby.AngularDisplacement
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-! # Orthogonal changes of variables in direction integrals -/

@[expose] public section

namespace LeanSolid.Elastostatics.Eshelby

open LeanSolid.Math MeasureTheory

local notation "E" => EuclideanSpace ℝ (Fin 3)

private theorem norm_toLp_sq (x : Vector 3) : ‖(WithLp.toLp 2 x : E)‖ ^ 2 = x ⬝ᵥ x := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [Real.norm_eq_abs, dotProduct, pow_two, abs_mul_abs_self]

private theorem norm_toLp_sphereDirection (θ φ : ℝ) : ‖(WithLp.toLp 2 (sphereDirection θ φ) : E)‖ = 1 := by
  have h := norm_toLp_sq (sphereDirection θ φ)
  rw [show sphereDirection θ φ ⬝ᵥ sphereDirection θ φ = 1 by
    simpa only [dotProduct, pow_two] using sphereDirection_sq_sum θ φ] at h
  nlinarith [norm_nonneg (WithLp.toLp 2 (sphereDirection θ φ) : E)]

private theorem integrable_cartesianGaussian :
    Integrable (fun x : Vector 3 => Real.exp (-(x ⬝ᵥ x))) := by
  have hp : Integrable (fun x : Vector 3 => ∏ i, Real.exp (-(x i ^ 2))) :=
    Integrable.fintype_prod (μ := fun _ : Fin 3 => volume)
      (f := fun (_ : Fin 3) (t : ℝ) => Real.exp (-(t ^ 2))) (fun _ => by
        simpa only [neg_one_mul] using integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1))
  apply hp.congr
  exact ae_of_all _ fun x => by
    simp only [← Real.exp_sum, ← Finset.sum_neg_distrib, dotProduct, pow_two]

/-- The normalized sphere average is invariant under orthogonal transport.
The real-valued integrand may be measurable and bounded just on the unit sphere. -/
theorem angularAverage_linearIsometryEquiv (T : E ≃ₗᵢ[ℝ] E) (f : E → ℝ)
    (hf : Measurable f) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ x : E, ‖x‖ = 1 → ‖f x‖ ≤ M) :
    angularAverage (fun θ φ => f (T (WithLp.toLp 2 (sphereDirection θ φ)))) =
      angularAverage (fun θ φ => f (WithLp.toLp 2 (sphereDirection θ φ))) := by
  let F (z : E) := if z = 0 then 0 else f (‖z‖⁻¹ • z)
  let L : Vector 3 → E := WithLp.toLp 2
  have hL : Continuous L := PiLp.continuous_toLp 2 _
  have hF : Measurable F :=
    measurable_const.ite (isClosed_singleton (x := (0 : E))).measurableSet
      (hf.comp (measurable_norm.inv.smul measurable_id))
  have hFb (z : E) : ‖F z‖ ≤ M := by
    by_cases hz : z = 0
    · simpa [F, hz] using hM
    · simp only [F, ite_eq_right hz]
      apply hb
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
  have hFn (z : E) (hz : ‖z‖ = 1) : F z = f z := by
    have hz' : z ≠ 0 := fun h => by simp [h] at hz
    simp [F, hz', hz]
  have hScale (z : E) {r : ℝ} (hr : 0 < r) (hz : ‖z‖ = 1) : F (r • z) = F z := by
    have hn : ‖r • z‖ = r := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, hz, mul_one]
    have hne : r • z ≠ 0 := by rw [← norm_ne_zero_iff, hn]; exact hr.ne'
    rw [hFn z hz]
    simp [F, hne, hn, smul_smul, inv_mul_cancel₀ hr.ne']
  have hAngular (S : E ≃ₗᵢ[ℝ] E) :
      (∫ x : Vector 3, Real.exp (-(x ⬝ᵥ x)) * F (S (L x))) =
        (Real.pi * Real.sqrt Real.pi) * angularAverage
          (fun θ φ => f (S (L (sphereDirection θ φ)))) := by
    have hInt : Integrable (fun x : Vector 3 => Real.exp (-(x ⬝ᵥ x)) * F (S (L x))) := by
      refine (integrable_cartesianGaussian.mul_const M).mono' ?_ (ae_of_all _ fun x => ?_)
      · have hc : Continuous (fun x : Vector 3 => x ⬝ᵥ x) :=
          continuous_finsetSum _ fun i _ => (continuous_apply i).mul (continuous_apply i)
        exact (hc.neg.rexp.measurable.mul (hF.comp (S.continuous.comp hL).measurable)).aestronglyMeasurable
      · rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact mul_le_mul_of_nonneg_left (hFb _) (Real.exp_pos _).le
    have hRad (r θ φ : ℝ) (hr : 0 < r) :
        F (S (L (ContinuumMechanics.Spherical.position r θ φ))) = F (S (L (sphereDirection θ φ))) := by
      change F (S (r • L (sphereDirection θ φ))) = _
      rw [map_smul]
      exact hScale _ hr ((S.norm_map _).trans (norm_toLp_sphereDirection θ φ))
    rw [integral_gaussian_eq_angularAverage (fun x => F (S (L x))) hRad hInt]
    apply congrArg ((Real.pi * Real.sqrt Real.pi) * ·)
    apply congrArg angularAverage
    funext θ φ
    exact hFn _ ((S.norm_map _).trans (norm_toLp_sphereDirection θ φ))
  have hTransport :
      (∫ x : Vector 3, Real.exp (-(x ⬝ᵥ x)) * F (T (L x))) =
        ∫ x : Vector 3, Real.exp (-(x ⬝ᵥ x)) * F (L x) := by
    let g (z : E) := Real.exp (-(‖z‖ ^ 2)) * F z
    have hLvol := PiLp.volume_preserving_toLp (Fin 3)
    have hTvol := T.measurePreserving
    let Le : Vector 3 ≃ᵐ E := MeasurableEquiv.toLp 2 (Fin 3 → ℝ)
    have hLe : MeasurePreserving Le := hLvol
    have hTe : MeasurePreserving T.toMeasurableEquiv := hTvol
    have hTL : MeasurePreserving (Le.trans T.toMeasurableEquiv) := hTe.comp hLe
    have h1 := hTL.integral_comp' g
    have h2 := hLe.integral_comp' g
    change (∫ x : Vector 3, g (T (WithLp.toLp 2 x))) = _ at h1
    change (∫ x : Vector 3, g (WithLp.toLp 2 x)) = _ at h2
    simpa only [g, L, T.norm_map, norm_toLp_sq] using h1.trans h2.symm
  have hId : (∫ x : Vector 3, Real.exp (-(x ⬝ᵥ x)) * F (L x)) =
      (Real.pi * Real.sqrt Real.pi) * angularAverage (fun θ φ => f (L (sphereDirection θ φ))) :=
    hAngular (LinearIsometryEquiv.refl ℝ E)
  rw [hAngular T, hId] at hTransport
  exact mul_left_cancel₀ (mul_ne_zero Real.pi_ne_zero (Real.sqrt_pos.2 Real.pi_pos).ne') hTransport

/-- The Householder reflection in the line through `u + v` sends `u` to `v`
when the two vectors have equal norm. Away from `v = -u`, its coefficient
formula varies smoothly with `v`. -/
noncomputable def directionFrameTransport (u v : E) : E ≃ₗᵢ[ℝ] E :=
  (ℝ ∙ (u + v)).reflection

theorem directionFrameTransport_apply (u v z : E) :
    directionFrameTransport u v z =
      (2 * (inner ℝ (u + v) z / ‖u + v‖ ^ 2)) • (u + v) - z := by
  rw [directionFrameTransport, Submodule.reflection_singleton_apply]
  simp only [two_nsmul, ← add_smul, two_mul, RCLike.ofReal_real_eq_id, id_eq]

theorem contDiffOn_directionFrameTransport (u : E) :
    ContDiffOn ℝ ⊤ (fun p : E × E => directionFrameTransport u p.1 p.2)
      {p | u + p.1 ≠ 0} := by
  simp_rw [directionFrameTransport_apply]
  have hsum : ContDiff ℝ ⊤ (fun p : E × E => u + p.1) := contDiff_const.add contDiff_fst
  have hnum := hsum.inner ℝ (contDiff_snd : ContDiff ℝ ⊤ (Prod.snd : E × E → E))
  have hden := (contDiff_norm_sq ℝ).comp hsum
  exact ((contDiffOn_const.mul (hnum.contDiffOn.div hden.contDiffOn
    (fun p hp => pow_ne_zero _ (norm_ne_zero_iff.mpr hp)))).smul hsum.contDiffOn).sub contDiffOn_snd

theorem directionFrameTransport_eq (u v : E) (h : ‖u‖ = ‖v‖) :
    directionFrameTransport u v u = v := by
  have hs : ‖u‖ = ‖(-v : E)‖ := by simpa only [norm_neg] using h
  have hsub := Submodule.reflection_sub hs
  rw [sub_neg_eq_add, Submodule.reflection_orthogonal_apply, neg_inj] at hsub
  exact hsub

/-- A fixed orthogonal coordinate frame can take the north pole to any
given unit vector. -/
theorem exists_polarFrame (u : E) (hu : ‖u‖ = 1) :
    ∃ T : E ≃ₗᵢ[ℝ] E, T (WithLp.toLp 2 (sphereDirection 0 0)) = u := by
  let p : E := WithLp.toLp 2 (sphereDirection 0 0)
  have hp : ‖p‖ = ‖u‖ := (norm_toLp_sphereDirection 0 0).trans hu.symm
  exact ⟨(ℝ ∙ (p - u))ᗮ.reflection, Submodule.reflection_sub hp⟩

/-- In an orthogonal frame whose north pole is `u`, projection onto that
unit vector is just the polar cosine. -/
theorem inner_polarFrame_sphereDirection (T : E ≃ₗᵢ[ℝ] E) (u : E)
    (hT : T (WithLp.toLp 2 (sphereDirection 0 0)) = u) (θ φ : ℝ) :
    inner ℝ u (T (WithLp.toLp 2 (sphereDirection θ φ))) = Real.cos θ := by
  rw [← hT, T.inner_map_map]
  simp [PiLp.inner_apply, sphereDirection, ContinuumMechanics.Spherical.radial,
    Fin.sum_univ_three]

/-- In a frame adapted to the observation direction, the section factor of
the angular displacement depends only on the radius and the polar angle. -/
theorem angularAverage_sectionProfile_polarFrame (T : E ≃ₗᵢ[ℝ] E) (u : E) (r : ℝ)
    (hT : T (WithLp.toLp 2 (sphereDirection 0 0)) = u) (g : E → ℝ)
    (hg : Measurable g) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ z : E, ‖z‖ = 1 → ‖g z‖ ≤ M) :
    angularAverage (fun θ φ => g (WithLp.toLp 2 (sphereDirection θ φ)) *
      sectionProfile (r * inner ℝ u (WithLp.toLp 2 (sphereDirection θ φ)))) =
    angularAverage (fun θ φ => g (T (WithLp.toLp 2 (sphereDirection θ φ))) *
      sectionProfile (r * Real.cos θ)) := by
  let f (z : E) := g z * sectionProfile (r * inner ℝ u z)
  have hs : Measurable sectionProfile :=
    measurable_id.ite (isOpen_lt continuous_abs continuous_const).measurableSet measurable_const
  have hi : Continuous (fun z : E => r * inner ℝ u z) :=
    continuous_const.mul (continuous_const.inner continuous_id)
  have hf : Measurable f := hg.mul (hs.comp hi.measurable)
  have hfb (z : E) (hz : ‖z‖ = 1) : ‖f z‖ ≤ M := by
    have hbound (s : ℝ) : ‖sectionProfile s‖ ≤ 1 := by
      by_cases h : |s| < 1
      · simpa only [sectionProfile, ite_eq_left h, Real.norm_eq_abs] using h.le
      · simp [sectionProfile, h]
    exact (norm_mul _ _).le.trans
      ((mul_le_of_le_one_right (norm_nonneg _) (hbound _)).trans (hb z hz))
  have h := (angularAverage_linearIsometryEquiv T f hf hM hfb).symm
  simpa only [f, inner_polarFrame_sphereDirection T u hT] using h

/-- Exterior ray projections lie in the section support precisely between
the two polar angles at which the planes are tangent to the unit ball. -/
theorem abs_mul_cos_lt_one_iff {r θ : ℝ} (hr : 1 ≤ r) (hθ : θ ∈ Set.Icc 0 Real.pi) :
    |r * Real.cos θ| < 1 ↔ θ ∈ Set.Ioo (Real.arccos r⁻¹) (Real.arccos (-r⁻¹)) := by
  have hpos : 0 < r := zero_lt_one.trans_le hr
  have hi : r⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hr
  have hip : 0 < r⁻¹ := inv_pos.mpr hpos
  have ha : Real.arccos r⁻¹ ∈ Set.Icc 0 Real.pi := ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  have hb : Real.arccos (-r⁻¹) ∈ Set.Icc 0 Real.pi := ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  have hca := Real.cos_arccos (by linarith : -1 ≤ r⁻¹) hi
  have hcb := Real.cos_arccos (by linarith : -1 ≤ -r⁻¹) (by linarith : -r⁻¹ ≤ 1)
  rw [abs_lt, Set.mem_Ioo,
    ← Real.strictAntiOn_cos.lt_iff_gt hθ ha, ← Real.strictAntiOn_cos.lt_iff_gt hb hθ, hca, hcb]
  constructor
  · rintro ⟨hl, hu⟩
    have h₁ : Real.cos θ < 1 / r := (lt_div_iff₀ hpos).2 (by simpa only [mul_comm] using hu)
    have h₂ : -1 / r < Real.cos θ := (div_lt_iff₀ hpos).2 (by simpa only [mul_comm] using hl)
    simpa only [neg_div, one_div] using And.intro h₁ h₂
  · rintro ⟨hu, hl⟩
    exact ⟨by simpa only [neg_div, one_div, mul_comm] using (div_lt_iff₀ hpos).1 (show -1 / r < _ by simpa only [neg_div, one_div] using hl),
      by simpa only [mul_comm] using (lt_div_iff₀ hpos).1 (show Real.cos θ < 1 / r by simpa only [one_div] using hu)⟩

/-- On an exterior ray the clipped section profile is an ordinary integral
over a polar belt. This form exposes the endpoints for differentiation. -/
theorem angularAverage_sectionProfile_eq_polarBelt (g : ℝ → ℝ → ℝ) (r : ℝ) (hr : 1 ≤ r) :
    angularAverage (fun θ φ => g θ φ * sectionProfile (r * Real.cos θ)) =
      (∫ θ in (Real.arccos r⁻¹)..(Real.arccos (-r⁻¹)),
        ∫ φ in (0 : ℝ)..(2 * Real.pi), g θ φ * (r * Real.cos θ) * Real.sin θ) / (4 * Real.pi) := by
  let a := Real.arccos r⁻¹
  let b := Real.arccos (-r⁻¹)
  let G (θ : ℝ) := ∫ φ in (0 : ℝ)..(2 * Real.pi), g θ φ * (r * Real.cos θ) * Real.sin θ
  have hpos : 0 < r⁻¹ := inv_pos.mpr (zero_lt_one.trans_le hr)
  have hi : r⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hr
  have hab : a ≤ b := by
    apply (Real.strictAntiOn_cos.le_iff_ge
      (show b ∈ Set.Icc 0 Real.pi from ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩)
      (show a ∈ Set.Icc 0 Real.pi from ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩)).mp
    rw [show Real.cos b = -r⁻¹ from Real.cos_arccos (by linarith) (by linarith),
      show Real.cos a = r⁻¹ from Real.cos_arccos (by linarith) hi]
    linarith
  have hsub : Set.Ioo a b ⊆ Set.Ioc 0 Real.pi := fun θ h =>
    ⟨(Real.arccos_nonneg _).trans_lt h.1, h.2.le.trans (Real.arccos_le_pi _)⟩
  unfold angularAverage
  congr 1
  rw [intervalIntegral.integral_of_le Real.pi_pos.le, intervalIntegral.integral_of_le hab,
    integral_Ioc_eq_integral_Ioo (x := a) (y := b)]
  change _ = ∫ θ in Set.Ioo a b, G θ
  rw [← Measure.restrict_restrict_of_subset (μ := (volume : Measure ℝ)) hsub,
    ← integral_indicator measurableSet_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro θ hθ
  have ht := abs_mul_cos_lt_one_iff hr (Set.Ioc_subset_Icc_self hθ)
  by_cases h : θ ∈ Set.Ioo a b
  · simp only [Set.indicator_of_mem h, sectionProfile, ite_eq_left (ht.mpr h), G]
  · have hnot : ¬ |r * Real.cos θ| < 1 := mt ht.mp h
    simp only [Set.indicator_of_notMem h, sectionProfile, ite_eq_right hnot, mul_zero, zero_mul]
    simp

end LeanSolid.Elastostatics.Eshelby
