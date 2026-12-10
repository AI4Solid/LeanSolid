module

public import LeanSolid.Elastostatics.Eshelby.AngularTensor
public import LeanSolid.LinearElasticity.SmallStrain
import LeanSolid.ContinuumMechanics.Theorems
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Angular displacement for a uniform polarization stress

The section of the unit ball by a plane at signed distance `s` has area
`π (1 - s²)` for `|s| < 1`, and zero outside. Its weak derivative is
`-2π` times `sectionProfile`. The angular displacement uses that profile
at the projection of the normalized observation point.
-/

@[expose] public section

namespace LeanSolid.Elastostatics.Eshelby

open LeanSolid.Math
open scoped ContDiff

/-- The derivative of the unit-ball plane-section area divided by `-2π`,
using zero as the value on the endpoint null set. -/
noncomputable def sectionProfile (s : ℝ) : ℝ :=
  if |s| < 1 then s else 0

/-- The polar projection of the angular probability measure is uniform on
`[-r,r]` along the polar axis. This is the one-dimensional integral identity
used before extending the projection formula to other directions. -/
theorem angularAverage_polarProjection (r : ℝ) (hr : r ≠ 0) (f : ℝ → ℝ)
    (hf : Continuous f) :
    angularAverage (fun θ _ => f (r * Real.cos θ)) =
      (∫ s in -r..r, f s) / (2 * r) := by
  have hsub := intervalIntegral.integral_comp_mul_deriv
    (a := (0 : ℝ)) (b := Real.pi) (g := f)
    (f := fun θ => r * Real.cos θ) (f' := fun θ => r * -Real.sin θ)
    (fun θ _ => (Real.hasDerivAt_cos θ).const_mul r)
    (by fun_prop) hf
  have hrewrite : (∫ θ in (0 : ℝ)..Real.pi, f (r * Real.cos θ) * (r * -Real.sin θ)) =
      -r * ∫ θ in (0 : ℝ)..Real.pi, f (r * Real.cos θ) * Real.sin θ := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro θ _
    ring
  simp only [Function.comp_apply, Real.cos_zero, Real.cos_pi, mul_one, mul_neg_one] at hsub
  rw [hrewrite, intervalIntegral.integral_symm (-r) r] at hsub
  have hpolar : r * (∫ θ in (0 : ℝ)..Real.pi, f (r * Real.cos θ) * Real.sin θ) =
      ∫ s in -r..r, f s := by linarith
  have hconst (θ : ℝ) :
      (∫ _ in (0 : ℝ)..(2 * Real.pi), f (r * Real.cos θ) * Real.sin θ) =
        (2 * Real.pi) * (f (r * Real.cos θ) * Real.sin θ) := by
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  unfold angularAverage
  simp_rw [hconst, intervalIntegral.integral_const_mul]
  rw [← hpolar]
  field_simp [hr, Real.pi_ne_zero]
  ring

/-- Angular averaging a smooth section derivative in the polar direction
reduces to the two endpoint values of the section. -/
theorem angularAverage_polarProjection_deriv (r : ℝ) (hr : r ≠ 0)
    (f df : ℝ → ℝ) (hdf : Continuous df) (h : ∀ s, HasDerivAt f (df s) s) :
    angularAverage (fun θ _ => df (r * Real.cos θ)) = (f r - f (-r)) / (2 * r) := by
  rw [angularAverage_polarProjection r hr df hdf,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => h s)
      (hdf.intervalIntegrable _ _)]

/-- Integration by parts for the normalized ball-section area on its support.
The endpoint terms vanish because the section area is zero at both ends. -/
theorem integral_sectionArea_mul_deriv (f df : ℝ → ℝ) (hf : Continuous f)
    (hdf : Continuous df) (h : ∀ s, HasDerivAt f (df s) s) :
    (∫ s in (-1 : ℝ)..1, (1 - s ^ 2) * df s) =
      2 * ∫ s in (-1 : ℝ)..1, sectionProfile s * f s := by
  have harea : Continuous (fun s : ℝ => 1 - s ^ 2) := by fun_prop
  have hdarea : Continuous (fun s : ℝ => -2 * s) := by fun_prop
  have hder (s : ℝ) : HasDerivAt (fun y : ℝ => 1 - y ^ 2) (-2 * s) s := by
    convert (hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_pow 2 s) using 1
    ring
  have hb := intervalIntegral.integral_deriv_mul_eq_sub_of_hasDerivAt (a := -1) (b := 1)
    harea.continuousOn hf.continuousOn (fun s _ => hder s) (fun s _ => h s)
    (hdarea.intervalIntegrable _ _) (hdf.intervalIntegrable _ _)
  have hsplit := intervalIntegral.integral_add (a := (-1 : ℝ)) (b := 1)
    (μ := MeasureTheory.volume)
    (f := fun s => -2 * s * f s) (g := fun s => (1 - s ^ 2) * df s)
    ((hdarea.mul hf).intervalIntegrable _ _) ((harea.mul hdf).intervalIntegrable _ _)
  rw [hsplit] at hb
  have hprof : (∫ s in (-1 : ℝ)..1, sectionProfile s * f s) =
      ∫ s in (-1 : ℝ)..1, s * f s := by
    apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
    intro s hs
    have hlt : |s| < 1 := abs_lt.mpr hs
    simp [sectionProfile, hlt]
  simp only [one_pow, neg_one_sq, sub_self, zero_mul, mul_assoc,
    intervalIntegral.integral_const_mul] at hb
  rw [hprof]
  linarith

/-- The sine transform of the section derivative profile is the cosine
transform of the section area factor multiplied by half the frequency. -/
theorem integral_sectionProfile_sin (frequency : ℝ) :
    (∫ s in (-1 : ℝ)..1, sectionProfile s * Real.sin (frequency * s)) =
      (frequency / 2) * ∫ s in (-1 : ℝ)..1, (1 - s ^ 2) * Real.cos (frequency * s) := by
  have hder (s : ℝ) : HasDerivAt (fun y : ℝ => Real.sin (frequency * y))
      (frequency * Real.cos (frequency * s)) s := by
    simpa only [Function.comp_def, id, mul_one, mul_comm] using
      (Real.hasDerivAt_sin (frequency * s)).comp s ((hasDerivAt_id s).const_mul frequency)
  have h := integral_sectionArea_mul_deriv (fun s => Real.sin (frequency * s))
    (fun s => frequency * Real.cos (frequency * s)) (by fun_prop) (by fun_prop) hder
  have heq : (fun s : ℝ => (1 - s ^ 2) * (frequency * Real.cos (frequency * s))) =
      fun s => frequency * ((1 - s ^ 2) * Real.cos (frequency * s)) := by
    funext s
    ring
  rw [heq, intervalIntegral.integral_const_mul] at h
  linarith

/-- The unit-ball plane coordinate of a normalized observation point. -/
noncomputable def Ellipsoid.projection (e : Ellipsoid) (x n : Vector 3) : ℝ :=
  ∑ i, n i * e.normalized x i

/-- Displacement polarization in one direction, obtained by solving the
acoustic equation with traction `τ ξ`. -/
noncomputable def angularResponse (e : Ellipsoid) (lam mu : ℝ)
    (τ : Tensor 3) (θ φ : ℝ) (j : Fin 3) : ℝ :=
  let ξ := e.scaledDirection θ φ
  let N := inverseAcoustic lam mu ξ
  ∑ k, ∑ l, N j k * τ k l * ξ l

theorem continuous_angularResponse (e : Ellipsoid) (lam mu : ℝ) (τ : Tensor 3)
    (hμ : mu ≠ 0) (hLong : lam + 2 * mu ≠ 0) (j : Fin 3) :
    Continuous (fun p : ℝ × ℝ => angularResponse e lam mu τ p.1 p.2 j) := by
  exact continuous_finsetSum _ fun k _ => continuous_finsetSum _ fun l _ =>
    ((continuous_inverseAcoustic_scaledDirection e lam mu hμ hLong j k).mul
      continuous_const).mul (continuous_scaledDirection e l)

/-- Applying the acoustic matrix to the displacement polarization recovers
the polarization traction in each direction. -/
theorem acoustic_angularResponse (e : Ellipsoid) (lam mu : ℝ) (τ : Tensor 3)
    (hμ : mu ≠ 0) (hLong : lam + 2 * mu ≠ 0) (θ φ : ℝ) :
    (acoustic lam mu (e.scaledDirection θ φ)).mulVec (angularResponse e lam mu τ θ φ) =
      τ.mulVec (e.scaledDirection θ φ) := by
  let ξ := e.scaledDirection θ φ
  have hr : angularResponse e lam mu τ θ φ =
      (inverseAcoustic lam mu ξ).mulVec (τ.mulVec ξ) := by
    funext j
    change (∑ k, ∑ l, inverseAcoustic lam mu ξ j k * τ k l * ξ l) =
      ∑ k, inverseAcoustic lam mu ξ j k * ∑ l, τ k l * ξ l
    simp_rw [Finset.mul_sum, mul_assoc]
  rw [hr, Matrix.mulVec_mulVec,
    acoustic_mul_inverseAcoustic lam mu ξ hμ hLong (scaledDirection_dot_self_ne_zero e θ φ),
    Matrix.one_mulVec]

/-- Candidate full-space displacement from the angular Green integral
for the prescribed constant polarization stress `τ`. -/
noncomputable def angularDisplacement (e : Ellipsoid) (lam mu : ℝ)
    (τ : Tensor 3) (x : Vector 3) : Vector 3 :=
  fun j => angularAverage fun θ φ =>
    angularResponse e lam mu τ θ φ j * sectionProfile (e.projection x (sphereDirection θ φ))

/-- The constant displacement-gradient matrix induced by the polarization
stress in the linear branch of the angular displacement. -/
noncomputable def angularGradient (e : Ellipsoid) (lam mu : ℝ) (τ : Tensor 3) : Tensor 3 :=
  fun j i => angularAverage fun θ φ =>
    angularResponse e lam mu τ θ φ j * e.scaledDirection θ φ i

/-- Each interior plane coordinate is in the linear part of the section
profile, for every angular direction. -/
theorem sectionProfile_projection_of_mem (e : Ellipsoid) {x : Vector 3}
    (hx : x ∈ e.interior) (θ φ : ℝ) :
    sectionProfile (e.projection x (sphereDirection θ φ)) =
      e.projection x (sphereDirection θ φ) := by
  have h : |e.projection x (sphereDirection θ φ)| < 1 :=
    e.abs_projection_lt_one hx (sphereDirection_sq_sum θ φ)
  simp [sectionProfile, h]

/-- The angular displacement is affine inside the ellipsoid. -/
theorem angularDisplacement_eq_mulVec (e : Ellipsoid) (lam mu : ℝ) (τ : Tensor 3)
    (hμ : mu ≠ 0) (hLong : lam + 2 * mu ≠ 0) {x : Vector 3} (hx : x ∈ e.interior) :
    angularDisplacement e lam mu τ x = (angularGradient e lam mu τ).mulVec (x - e.center) := by
  funext j
  change angularAverage _ = ∑ i, angularGradient e lam mu τ j i * (x i - e.center i)
  have hfun (θ φ : ℝ) :
      angularResponse e lam mu τ θ φ j * sectionProfile (e.projection x (sphereDirection θ φ)) =
        ∑ i, (angularResponse e lam mu τ θ φ j * e.scaledDirection θ φ i) *
          (x i - e.center i) := by
    rw [sectionProfile_projection_of_mem e hx, Ellipsoid.projection, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Ellipsoid.normalized, Ellipsoid.scaledDirection]
    ring
  simp_rw [hfun]
  rw [angularAverage_finsetSum]
  · simp only [angularAverage_mul_const, angularGradient]
  · intro i _
    exact ((continuous_angularResponse e lam mu τ hμ hLong j).mul
      (continuous_scaledDirection e i)).mul continuous_const

/-- The candidate displacement has the constant classical gradient inside
the ellipsoid. This uses only the interior section profile. -/
theorem displacementGradient_angularDisplacement (e : Ellipsoid) (lam mu : ℝ) (τ : Tensor 3)
    (hμ : mu ≠ 0) (hLong : lam + 2 * mu ≠ 0) {x : Vector 3} (hx : x ∈ e.interior) :
    LinearElasticity.displacementGradient (angularDisplacement e lam mu τ) x =
      angularGradient e lam mu τ := by
  let M := angularGradient e lam mu τ
  let L : Vector 3 →L[ℝ] Vector 3 := M.toLin'.toContinuousLinearMap
  have he : angularDisplacement e lam mu τ =ᶠ[nhds x] (fun y => L y + -L e.center) := by
    filter_upwards [e.isOpen_interior.mem_nhds hx] with y hy
    have h := angularDisplacement_eq_mulVec e lam mu τ hμ hLong hy
    change angularDisplacement e lam mu τ y = L (y - e.center) at h
    simpa only [map_sub, sub_eq_add_neg, map_add, map_neg] using h
  have hd := (L.hasFDerivAt (x := x) |>.add_const (-L e.center)).congr_of_eventuallyEq he
  unfold LinearElasticity.displacementGradient
  rw [ContinuumMechanics.deformationGradient_eq_toMatrix hd.differentiableAt, hd.fderiv]
  exact LinearMap.toMatrix'_toLin' M

/-- The affine interior branch is smooth on the open ellipsoid. -/
theorem contDiffOn_angularDisplacement (e : Ellipsoid) (lam mu : ℝ) (τ : Tensor 3)
    (hμ : mu ≠ 0) (hLong : lam + 2 * mu ≠ 0) :
    ContDiffOn ℝ ∞ (angularDisplacement e lam mu τ) e.interior := by
  let L : Vector 3 →L[ℝ] Vector 3 := (angularGradient e lam mu τ).toLin'.toContinuousLinearMap
  have hL : ContDiff ℝ ∞ (fun x => L (x - e.center)) :=
    L.contDiff.comp (contDiff_id.sub contDiff_const)
  exact hL.contDiffOn.congr fun _ hx => angularDisplacement_eq_mulVec e lam mu τ hμ hLong hx

theorem angularGradient_apply (e : Ellipsoid) (lam mu : ℝ) (τ : Tensor 3)
    (hμ : mu ≠ 0) (hLong : lam + 2 * mu ≠ 0) (j i : Fin 3) :
    angularGradient e lam mu τ j i = ∑ k, ∑ l,
      angularAverage (angularGradientKernel e lam mu j i k l) * τ k l := by
  have hk (θ φ : ℝ) : angularResponse e lam mu τ θ φ j * e.scaledDirection θ φ i =
      ∑ k, ∑ l, angularGradientKernel e lam mu j i k l θ φ * τ k l := by
    unfold angularResponse
    simp_rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    unfold angularGradientKernel
    ring
  simp only [angularGradient, hk]
  have hc (k l : Fin 3) : Continuous (fun p : ℝ × ℝ =>
      angularGradientKernel e lam mu j i k l p.1 p.2 * τ k l) :=
    (continuous_angularGradientKernel e lam mu hμ hLong j i k l).mul continuous_const
  rw [angularAverage_finsetSum Finset.univ (fun k θ φ => ∑ l,
    angularGradientKernel e lam mu j i k l θ φ * τ k l)
      (fun k _ => continuous_finsetSum _ fun l _ => hc k l)]
  apply Finset.sum_congr rfl
  intro k _
  rw [angularAverage_finsetSum Finset.univ (fun l θ φ =>
    angularGradientKernel e lam mu j i k l θ φ * τ k l) (fun l _ => hc k l)]
  simp_rw [angularAverage_mul_const]

/-- Pointwise small strain of the angular displacement inside the ellipsoid.
This identifies its interior strain with the Hill tensor applied to the
polarization stress. Whole-space equilibrium is a separate assertion. -/
theorem strainField_angularDisplacement (e : Ellipsoid) (lam mu : ℝ) (τ : Tensor 3)
    (hμ : mu ≠ 0) (hLong : lam + 2 * mu ≠ 0) {x : Vector 3} (hx : x ∈ e.interior) :
    LinearElasticity.strainField (angularDisplacement e lam mu τ) x = angularHill e lam mu τ := by
  unfold LinearElasticity.strainField LinearElasticity.strain
  rw [displacementGradient_angularDisplacement e lam mu τ hμ hLong hx]
  ext i j
  change (1 / 2 : ℝ) * (angularGradient e lam mu τ i j + angularGradient e lam mu τ j i) =
    ∑ k, ∑ l, hillComponent e lam mu i j k l * τ k l
  rw [angularGradient_apply e lam mu τ hμ hLong i j,
    angularGradient_apply e lam mu τ hμ hLong j i]
  simp_rw [← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  unfold hillComponent
  ring

/-- The total interior strain of the candidate with isotropic eigenstress
is the Eshelby integral applied to the prescribed eigenstrain. -/
theorem strainField_angularEigenstrain (e : Ellipsoid) (lam mu : ℝ) (εstar : Tensor 3)
    (hμ : 0 < mu) (hbulk : 0 < 3 * lam + 2 * mu) {x : Vector 3} (hx : x ∈ e.interior) :
    LinearElasticity.strainField
      (angularDisplacement e lam mu (LinearElasticity.stress lam mu εstar)) x =
        angularEshelby e lam mu εstar := by
  have hLong : lam + 2 * mu ≠ 0 := by
    have h : 0 < lam + 2 * mu := by linarith
    exact h.ne'
  exact strainField_angularDisplacement e lam mu _ hμ.ne' hLong hx

end LeanSolid.Elastostatics.Eshelby
