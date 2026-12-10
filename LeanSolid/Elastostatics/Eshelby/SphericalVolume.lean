module

public import LeanSolid.ContinuumMechanics.Spherical.Frame
public import LeanSolid.ContinuumMechanics.Theorems
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Differentiating the spherical chart as a Cartesian map -/

@[expose] public section

namespace LeanSolid.ContinuumMechanics.Spherical

open LeanSolid.Math
open Set MeasureTheory

/-- The spherical chart as a map of Cartesian triples ordered by radius,
polar angle, and azimuth. -/
noncomputable def coordinateChart (p : Vector 3) : Vector 3 :=
  position (p 0) (p 1) (p 2)

/-- The Fréchet derivative has the expected radial, polar, and azimuthal
coordinate tangent columns. -/
theorem deformationGradient_coordinateChart (p : Vector 3) :
    deformationGradient coordinateChart p =
      Matrix.of (fun (i j : Fin 3) => (![1, p 0, p 0 * Real.sin (p 1)] : Vector 3) j *
        frameMatrix (p 1) (p 2) i j) := by
  have hmul (f g : Vector 3 → ℝ) (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p)
      (v : Vector 3) : fderiv ℝ (fun x => f x * g x) p v =
        g p * fderiv ℝ f p v + f p * fderiv ℝ g p v := by
    simp [fderiv_fun_mul hf hg, add_comm]
  ext i j
  change fderiv ℝ (fun x => coordinateChart x i) p (Pi.single j 1) =
    (![1, p 0, p 0 * Real.sin (p 1)] : Vector 3) j * frameMatrix (p 1) (p 2) i j
  fin_cases i <;> fin_cases j <;>
    simp (disch := fun_prop) [coordinateChart, position, radial, polar, azimuthal,
      frameMatrix, frame, Pi.smul_apply, smul_eq_mul, hmul,
      (hasFDerivAt_apply (𝕜 := ℝ) _ p).fderiv, Pi.single_apply] <;> ring_nf <;> simp

/-- The Jacobian for spherical integration in radius, polar angle and
azimuth coordinates. -/
theorem det_deformationGradient_coordinateChart (p : Vector 3) :
    (deformationGradient coordinateChart p).det = (p 0) ^ 2 * Real.sin (p 1) := by
  rw [deformationGradient_coordinateChart]
  exact det_coordinateTangents (p 0) (p 1) (p 2)

/-- Chart domain using the usual cut for the azimuth and excluding the two
polar endpoints and the origin. -/
def coordinateChartDomain : Set (Vector 3) :=
  {p | 0 < p 0 ∧ p 1 ∈ Ioo 0 Real.pi ∧ p 2 ∈ Ioo (-Real.pi) Real.pi}

theorem coordinateChart_injOn : InjOn coordinateChart coordinateChartDomain := by
  intro p hp q hq h
  have hp' : 0 < p 0 ∧ p 1 ∈ Ioo 0 Real.pi ∧ p 2 ∈ Ioo (-Real.pi) Real.pi := hp
  have hq' : 0 < q 0 ∧ q 1 ∈ Ioo 0 Real.pi ∧ q 2 ∈ Ioo (-Real.pi) Real.pi := hq
  have hxy : polarCoord.symm (p 0 * Real.sin (p 1), p 2) =
      polarCoord.symm (q 0 * Real.sin (q 1), q 2) := by
    have hh := congrArg (fun x : Vector 3 => (x 0, x 1)) h
    simpa [coordinateChart, position, radial, Pi.smul_apply, smul_eq_mul, mul_assoc] using hh
  have hpφ : (p 0 * Real.sin (p 1), p 2) ∈ polarCoord.target :=
    ⟨mul_pos hp'.1 (Real.sin_pos_of_mem_Ioo hp'.2.1), hp'.2.2⟩
  have hqφ : (q 0 * Real.sin (q 1), q 2) ∈ polarCoord.target :=
    ⟨mul_pos hq'.1 (Real.sin_pos_of_mem_Ioo hq'.2.1), hq'.2.2⟩
  have hρφ := polarCoord.symm.injOn hpφ hqφ hxy
  have hzρ : polarCoord.symm (p 0, p 1) = polarCoord.symm (q 0, q 1) := by
    apply Prod.ext
    · have hh := congrFun h (2 : Fin 3)
      simpa [coordinateChart, position, radial, Pi.smul_apply, smul_eq_mul] using hh
    · exact congrArg Prod.fst hρφ
  have hneg : -Real.pi < 0 := neg_lt_zero.mpr Real.pi_pos
  have hpθ : (p 0, p 1) ∈ polarCoord.target :=
    ⟨hp'.1, ⟨hneg.trans hp'.2.1.1, hp'.2.1.2⟩⟩
  have hqθ : (q 0, q 1) ∈ polarCoord.target :=
    ⟨hq'.1, ⟨hneg.trans hq'.2.1.1, hq'.2.1.2⟩⟩
  have hrθ := polarCoord.symm.injOn hpθ hqθ hzρ
  funext i
  fin_cases i
  · exact congrArg Prod.fst hrθ
  · exact congrArg Prod.snd hrθ
  · exact congrArg Prod.snd hρφ

/-- The cut in the spherical chart is exactly the planar polar cut in the
first two Cartesian coordinates. -/
theorem coordinateChart_image : coordinateChart '' coordinateChartDomain =
    {x | (x 0, x 1) ∈ polarCoord.source} := by
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    have hp' : 0 < p 0 ∧ p 1 ∈ Ioo 0 Real.pi ∧ p 2 ∈ Ioo (-Real.pi) Real.pi := hp
    have htarget : (p 0 * Real.sin (p 1), p 2) ∈ polarCoord.target :=
      ⟨mul_pos hp'.1 (Real.sin_pos_of_mem_Ioo hp'.2.1), hp'.2.2⟩
    have h := polarCoord.symm.map_source htarget
    change (coordinateChart p 0, coordinateChart p 1) ∈ polarCoord.source
    simpa [coordinateChart, position, radial, Pi.smul_apply, smul_eq_mul, mul_assoc] using h
  · intro hx
    let Q := polarCoord (x 0, x 1)
    have hQ : Q ∈ polarCoord.target := polarCoord.map_source hx
    have hρ : 0 < Q.1 := hQ.1
    have hZ : (x 2, Q.1) ∈ polarCoord.source := Or.inr hρ.ne'
    let P := polarCoord (x 2, Q.1)
    have hP : P ∈ polarCoord.target := polarCoord.map_source hZ
    have hr : 0 < P.1 := hP.1
    have hθ : P.2 ∈ Ioo (-Real.pi) Real.pi := hP.2
    have hpairQ : polarCoord.symm Q = (x 0, x 1) := polarCoord.left_inv hx
    have hpairP : polarCoord.symm P = (x 2, Q.1) := polarCoord.left_inv hZ
    have hsin : P.1 * Real.sin P.2 = Q.1 := congrArg Prod.snd hpairP
    have hθpos : 0 < P.2 := by
      by_contra! hn
      have bad := mul_nonpos_of_nonneg_of_nonpos hr.le
        (Real.sin_nonpos_of_nonpos_of_neg_pi_le hn hθ.1.le)
      exact hρ.not_ge (hsin ▸ bad)
    refine ⟨![P.1, P.2, Q.2], ⟨hr, ⟨hθpos, hθ.2⟩, hQ.2⟩, ?_⟩
    funext i
    fin_cases i
    · change P.1 * (Real.sin P.2 * Real.cos Q.2) = x 0
      rw [← mul_assoc, hsin]
      exact congrArg Prod.fst hpairQ
    · change P.1 * (Real.sin P.2 * Real.sin Q.2) = x 1
      rw [← mul_assoc, hsin]
      exact congrArg Prod.snd hpairQ
    · exact congrArg Prod.fst hpairP

theorem differentiable_coordinateChart : Differentiable ℝ coordinateChart := by
  apply differentiable_pi.mpr
  intro i
  fin_cases i <;> simp [coordinateChart, position, radial, Pi.smul_apply, smul_eq_mul] <;> fun_prop

theorem measurableSet_coordinateChartDomain : MeasurableSet coordinateChartDomain :=
  (measurable_pi_apply 0 measurableSet_Ioi).inter
    ((measurable_pi_apply 1 measurableSet_Ioo).inter (measurable_pi_apply 2 measurableSet_Ioo))

theorem coordinateChart_image_ae :
    coordinateChart '' coordinateChartDomain =ᵐ[volume] (univ : Set (Vector 3)) := by
  have hne : ∀ᵐ x : Vector 3 ∂volume, x 1 ≠ 0 :=
    Measure.ae_eval_ne (fun _ : Fin 3 => (volume : Measure ℝ)) 1 0
  rw [coordinateChart_image]
  filter_upwards [hne] with x hx
  exact ⟨fun _ => mem_univ x, fun _ => Or.inr hx⟩

theorem abs_det_fderiv_coordinateChart {p : Vector 3} (hp : p ∈ coordinateChartDomain) :
    |(fderiv ℝ coordinateChart p).det| = (p 0) ^ 2 * Real.sin (p 1) := by
  have hdet : (fderiv ℝ coordinateChart p).det = (p 0) ^ 2 * Real.sin (p 1) := by
    change LinearMap.det (fderiv ℝ coordinateChart p).toLinearMap = _
    rw [← LinearMap.det_toMatrix', ← deformationGradient_eq_toMatrix
      (differentiable_coordinateChart p), det_deformationGradient_coordinateChart]
  have hθ : p 1 ∈ Ioo 0 Real.pi := hp.2.1
  rw [hdet, abs_of_nonneg (mul_nonneg (sq_nonneg _) (Real.sin_pos_of_mem_Ioo hθ).le)]

/-- Spherical change of variables for Cartesian volume. The omitted cut is
contained in the null plane with second coordinate zero. -/
theorem integral_coordinateChart {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Vector 3 → F) :
    (∫ x, f x) = ∫ p in coordinateChartDomain, ((p 0) ^ 2 * Real.sin (p 1)) • f (coordinateChart p) := by
  calc
    (∫ x, f x) = ∫ x in coordinateChart '' coordinateChartDomain, f x := by
      rw [← setIntegral_univ]
      exact setIntegral_congr_set coordinateChart_image_ae.symm
    _ = ∫ p in coordinateChartDomain, |(fderiv ℝ coordinateChart p).det| • f (coordinateChart p) :=
      integral_image_eq_integral_abs_det_fderiv_smul volume measurableSet_coordinateChartDomain
        (fun p _ => (differentiable_coordinateChart p).hasFDerivAt.hasFDerivWithinAt)
        coordinateChart_injOn f
    _ = _ := by
      apply setIntegral_congr_fun measurableSet_coordinateChartDomain
      intro p hp
      exact congrArg (fun t : ℝ => t • f (coordinateChart p)) (abs_det_fderiv_coordinateChart hp)

/-- An integrable Cartesian field pulls back to an integrable field with
the spherical volume weight on the chart domain. -/
theorem integrableOn_coordinateChart {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Vector 3 → F} (hf : Integrable f) :
    IntegrableOn (fun p => ((p 0) ^ 2 * Real.sin (p 1)) • f (coordinateChart p))
      coordinateChartDomain := by
  have hi := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
    measurableSet_coordinateChartDomain
    (fun p _ => (differentiable_coordinateChart p).hasFDerivAt.hasFDerivWithinAt)
    coordinateChart_injOn f).mp hf.integrableOn
  exact hi.congr_fun (fun p hp => congrArg (fun t : ℝ => t • f (coordinateChart p))
    (abs_det_fderiv_coordinateChart hp)) measurableSet_coordinateChartDomain

private theorem integral_spherical_prod {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Vector 3 → F} (hf : Integrable f) :
    let μ := volume.restrict (Ioi (0 : ℝ))
    let ν := volume.restrict (Ioo (0 : ℝ) Real.pi ×ˢ Ioo (-Real.pi) Real.pi)
    let g (p : ℝ × ℝ × ℝ) := (p.1 ^ 2 * Real.sin p.2.1) • f (position p.1 p.2.1 p.2.2)
    Integrable g (μ.prod ν) ∧ (∫ x, f x) = ∫ p, g p ∂(μ.prod ν) := by
  dsimp only
  let E₁ := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  let E₂ := MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ)
  let E : Vector 3 ≃ᵐ ℝ × ℝ × ℝ := E₁.trans ((MeasurableEquiv.refl ℝ).prodCongr E₂)
  have hE_apply (p : Vector 3) : E p = (p 0, p 1, p 2) := rfl
  have hE : MeasurePreserving E volume volume :=
    (MeasurePreserving.prod (MeasurePreserving.id (volume : Measure ℝ))
      (volume_preserving_piFinTwo (fun _ : Fin 2 => ℝ))).comp
        (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0)
  let T : Set (ℝ × ℝ) := Ioo 0 Real.pi ×ˢ Ioo (-Real.pi) Real.pi
  let D : Set (ℝ × ℝ × ℝ) := Ioi 0 ×ˢ T
  have hT : MeasurableSet T := measurableSet_Ioo.prod measurableSet_Ioo
  have hD : MeasurableSet D := measurableSet_Ioi.prod hT
  have hpre : E ⁻¹' D = coordinateChartDomain := by
    ext p
    rw [mem_preimage, hE_apply]
    rfl
  have hp := hE.restrict_preimage hD
  rw [hpre] at hp
  let g (p : ℝ × ℝ × ℝ) := (p.1 ^ 2 * Real.sin p.2.1) • f (position p.1 p.2.1 p.2.2)
  have hcomp (p : Vector 3) : g (E p) = ((p 0) ^ 2 * Real.sin (p 1)) • f (coordinateChart p) := by
    rw [hE_apply]
    rfl
  have hgi : IntegrableOn g D := by
    apply (hp.integrable_comp_emb E.measurableEmbedding).mp
    change Integrable (fun p => g (E p)) (volume.restrict coordinateChartDomain)
    simp_rw [hcomp]
    exact integrableOn_coordinateChart hf
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  refine ⟨hgi, ?_⟩
  calc
    (∫ x, f x) = ∫ p in coordinateChartDomain, g (E p) := by
      simp_rw [hcomp]
      exact integral_coordinateChart f
    _ = ∫ p in D, g p := hp.integral_comp' g

/-- Spherical integration with separate radial, polar and azimuthal
integrals for an integrable Cartesian field. -/
theorem integral_spherical {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Vector 3 → F} (hf : Integrable f) :
    (∫ x, f x) = ∫ r in Ioi (0 : ℝ), ∫ θ in Ioo 0 Real.pi, ∫ φ in Ioo (-Real.pi) Real.pi,
      (r ^ 2 * Real.sin θ) • f (position r θ φ) := by
  let g (p : ℝ × ℝ × ℝ) := (p.1 ^ 2 * Real.sin p.2.1) • f (position p.1 p.2.1 p.2.2)
  obtain ⟨hi, he⟩ := integral_spherical_prod hf
  dsimp only at hi he
  rw [he, integral_prod _ hi]
  apply integral_congr_ae
  filter_upwards [hi.prod_right_ae] with r hr
  apply setIntegral_prod (fun yz => g (r, yz))
  exact hr

/-- Angular integration can precede radial integration for integrable
Cartesian data. -/
theorem integral_spherical_angular_first {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Vector 3 → F} (hf : Integrable f) :
    (∫ x, f x) = ∫ θ in Ioo 0 Real.pi, ∫ φ in Ioo (-Real.pi) Real.pi, ∫ r in Ioi (0 : ℝ),
      (r ^ 2 * Real.sin θ) • f (position r θ φ) := by
  let g (p : ℝ × ℝ × ℝ) := (p.1 ^ 2 * Real.sin p.2.1) • f (position p.1 p.2.1 p.2.2)
  obtain ⟨hi, he⟩ := integral_spherical_prod hf
  dsimp only at hi he
  rw [he, integral_prod_symm _ hi]
  apply setIntegral_prod (fun yz => ∫ r in Ioi (0 : ℝ), g (r, yz))
  exact hi.integral_prod_right

/-- The full azimuthal interval can start at zero, giving the convention
used by the angular Eshelby tensor. -/
theorem integral_spherical_interval {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Vector 3 → F} (hf : Integrable f) :
    (∫ x, f x) = ∫ r in Ioi (0 : ℝ), ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      (r ^ 2 * Real.sin θ) • f (position r θ φ) := by
  rw [integral_spherical hf]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r _
  change (∫ θ in Ioo 0 Real.pi, ∫ φ in Ioo (-Real.pi) Real.pi,
    (r ^ 2 * Real.sin θ) • f (position r θ φ)) =
      ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        (r ^ 2 * Real.sin θ) • f (position r θ φ)
  rw [intervalIntegral.integral_of_le Real.pi_pos.le, integral_Ioc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro θ _
  change (∫ φ in Ioo (-Real.pi) Real.pi, (r ^ 2 * Real.sin θ) • f (position r θ φ)) =
    ∫ φ in (0 : ℝ)..(2 * Real.pi), (r ^ 2 * Real.sin θ) • f (position r θ φ)
  have hper : Function.Periodic
      (fun φ => (r ^ 2 * Real.sin θ) • f (position r θ φ)) (2 * Real.pi) := by
    intro φ
    simp [position, radial, Real.cos_periodic φ, Real.sin_periodic φ]
  have hφ := hper.intervalIntegral_add_eq (-Real.pi) 0
  have hπ : -Real.pi + 2 * Real.pi = Real.pi := by ring
  rw [hπ, zero_add, intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
    integral_Ioc_eq_integral_Ioo] at hφ
  exact hφ

/-- Angular-first spherical integration in the angular tensor convention. -/
theorem integral_spherical_interval_angular_first {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : Vector 3 → F} (hf : Integrable f) :
    (∫ x, f x) = ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ r in Ioi (0 : ℝ),
      (r ^ 2 * Real.sin θ) • f (position r θ φ) := by
  rw [integral_spherical_angular_first hf, intervalIntegral.integral_of_le Real.pi_pos.le,
    integral_Ioc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro θ _
  let g (φ : ℝ) := ∫ r in Ioi (0 : ℝ), (r ^ 2 * Real.sin θ) • f (position r θ φ)
  change (∫ φ in Ioo (-Real.pi) Real.pi, g φ) =
    ∫ φ in (0 : ℝ)..(2 * Real.pi), g φ
  have hper : Function.Periodic g (2 * Real.pi) := by
    intro φ
    simp [g, position, radial, Real.cos_periodic φ, Real.sin_periodic φ]
  have hφ := hper.intervalIntegral_add_eq (-Real.pi) 0
  have hπ : -Real.pi + 2 * Real.pi = Real.pi := by ring
  rw [hπ, zero_add, intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
    integral_Ioc_eq_integral_Ioo] at hφ
  exact hφ

end LeanSolid.ContinuumMechanics.Spherical
