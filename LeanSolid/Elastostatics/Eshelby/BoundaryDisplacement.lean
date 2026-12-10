module

public import LeanSolid.Elastostatics.Eshelby.RadialInversion
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Ring

/-! # Displacement on the ellipsoid boundary -/

@[expose] public section

namespace LeanSolid.Elastostatics.Eshelby

open LeanSolid.Math MeasureTheory Filter
open scoped Topology

/-- The angular displacement has the affine interior value at each geometric
boundary point. The two potentially exceptional angular directions are null. -/
theorem angularDisplacement_eq_mulVec_of_boundary (e : Ellipsoid) (lam mu : ℝ)
    (τ : Tensor 3) (hμ : mu ≠ 0) (hLong : lam + 2 * mu ≠ 0) (x : Vector 3)
    (hx : ∑ i, (e.normalized x i) ^ 2 = 1) :
    angularDisplacement e lam mu τ x = (angularGradient e lam mu τ).mulVec (x - e.center) := by
  funext j
  let b (p : ℝ × ℝ) := e.projection x (sphereDirection p.1 p.2)
  have hb : Continuous b := by
    unfold b Ellipsoid.projection
    apply continuous_finsetSum
    intro i _
    have he (p : ℝ × ℝ) : sphereDirection p.1 p.2 i =
        e.scaledDirection p.1 p.2 i * e.semiaxis i := by
      rw [Ellipsoid.scaledDirection, div_mul_cancel₀ _ (e.semiaxis_pos i).ne']
    simp_rw [he]
    exact ((continuous_scaledDirection e i).mul continuous_const).mul continuous_const
  have ha (p : ℝ × ℝ) : |b p| ≤ 1 := by
    have hs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (sphereDirection p.1 p.2) (e.normalized x)
    rw [sphereDirection_sq_sum, hx, mul_one] at hs
    apply abs_le_of_sq_le_sq _ zero_le_one
    simpa only [b, Ellipsoid.projection, one_pow] using hs
  have hgood := ae_projection_abs_ne_one_of_boundary e x hx
  change ∀ᵐ p ∂_, |b p| ≠ 1 at hgood
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at hgood
  have hmeas : MeasurableSet {p : ℝ × ℝ | |b p| ≠ 1} :=
    (isClosed_eq hb.abs continuous_const).isOpen_compl.measurableSet
  have hsections := (Measure.ae_prod_iff_ae_ae hmeas).mp hgood
  have hAvg : angularDisplacement e lam mu τ x j = angularAverage (fun θ φ =>
      angularResponse e lam mu τ θ φ j * b (θ, φ)) := by
    unfold angularDisplacement angularAverage
    congr 1
    rw [intervalIntegral.integral_of_le Real.pi_pos.le, intervalIntegral.integral_of_le Real.pi_pos.le]
    apply integral_congr_ae
    filter_upwards [hsections] with θ hθ
    rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
      intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    apply integral_congr_ae
    filter_upwards [hθ] with φ hφ
    have hlt := lt_of_le_of_ne (ha (θ, φ)) hφ
    simp [sectionProfile, show |e.projection x (sphereDirection θ φ)| < 1 from hlt, b]
  rw [hAvg]
  change angularAverage _ = ∑ i, angularGradient e lam mu τ j i * (x i - e.center i)
  have hfun (θ φ : ℝ) : angularResponse e lam mu τ θ φ j * b (θ, φ) =
      ∑ i, (angularResponse e lam mu τ θ φ j * e.scaledDirection θ φ i) *
        (x i - e.center i) := by
    dsimp only [b, Ellipsoid.projection]
    rw [Finset.mul_sum]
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

/-- The whole-space angular displacement is continuous at each point on the
ellipsoid surface. The limit here is taken through the full ambient space. -/
theorem continuousAt_angularDisplacement_of_boundary (e : Ellipsoid) (lam mu : ℝ)
    (τ : Tensor 3) (hμ : mu ≠ 0) (hLong : lam + 2 * mu ≠ 0) (x : Vector 3)
    (hx : ∑ i, (e.normalized x i) ^ 2 = 1) :
    ContinuousAt (angularDisplacement e lam mu τ) x := by
  apply continuousAt_pi.2
  intro j
  let D := Set.Ioc (0 : ℝ) Real.pi ×ˢ Set.Ioc (0 : ℝ) (2 * Real.pi)
  let m := (volume : Measure (ℝ × ℝ)).restrict D
  let b (y : Vector 3) (p : ℝ × ℝ) := e.projection y (sphereDirection p.1 p.2)
  let w (p : ℝ × ℝ) := angularResponse e lam mu τ p.1 p.2 j * Real.sin p.1
  let f (y : Vector 3) (p : ℝ × ℝ) := w p * sectionProfile (b y p)
  have hw : Continuous w := (continuous_angularResponse e lam mu τ hμ hLong j).mul
    (Real.continuous_sin.comp continuous_fst)
  have hbLeft (p : ℝ × ℝ) : Continuous (fun y => b y p) := by
    unfold b Ellipsoid.projection Ellipsoid.normalized
    exact continuous_finsetSum _ fun i _ => continuous_const.mul
      (((continuous_apply i).sub continuous_const).div_const _)
  have hbRight (y : Vector 3) : Continuous (b y) := by
    unfold b Ellipsoid.projection
    apply continuous_finsetSum
    intro i _
    have hd (p : ℝ × ℝ) : sphereDirection p.1 p.2 i =
        e.scaledDirection p.1 p.2 i * e.semiaxis i := by
      rw [Ellipsoid.scaledDirection, div_mul_cancel₀ _ (e.semiaxis_pos i).ne']
    simp_rw [hd]
    exact ((continuous_scaledDirection e i).mul continuous_const).mul continuous_const
  have hmeas : Measurable sectionProfile :=
    measurable_id.ite (isOpen_lt continuous_abs continuous_const).measurableSet measurable_const
  have hfMeas (y : Vector 3) : AEStronglyMeasurable (f y) m :=
    (hw.measurable.mul (hmeas.comp (hbRight y).measurable)).aestronglyMeasurable
  have hbound (y : Vector 3) (p : ℝ × ℝ) : ‖f y p‖ ≤ ‖w p‖ := by
    dsimp only [f]
    rw [norm_mul]
    have hp := norm_sectionProfile_le_one (b y p)
    rw [Complex.norm_real] at hp
    exact mul_le_of_le_one_right (norm_nonneg _) hp
  have hi : Integrable (fun p => ‖w p‖) m :=
    hw.norm.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc) |>.mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  have hfCont : ∀ᵐ p ∂m, ContinuousAt (fun y => f y p) x := by
    filter_upwards [ae_projection_abs_ne_one_of_boundary e x hx] with p hp
    have hp' : |b x p| ≠ 1 := hp
    have hc : ContinuousAt (fun y => ((sectionProfile (b y p) : ℂ)).re) x :=
      Complex.continuous_re.continuousAt.comp
        (ContinuousAt.comp (f := fun y : Vector 3 => b y p)
          (continuousAt_sectionProfile_of_abs_ne_one hp') ((hbLeft p).continuousAt (x := x)))
    have hs : ContinuousAt (fun y => sectionProfile (b y p)) x := by
      simpa only [Function.comp_def, Complex.ofReal_re] using hc
    exact continuousAt_const.mul hs
  have hlim : Tendsto (fun y => ∫ p, f y p ∂m) (𝓝 x) (𝓝 (∫ p, f x p ∂m)) :=
    tendsto_integral_filter_of_dominated_convergence (fun p => ‖w p‖)
      (Eventually.of_forall hfMeas) (Eventually.of_forall fun y => ae_of_all _ (hbound y)) hi
      (hfCont.mono fun _ hp => hp.tendsto)
  have he (y : Vector 3) : (∫ p, f y p ∂m) / (4 * Real.pi) = angularDisplacement e lam mu τ y j := by
    have hy : IntegrableOn (f y) D volume := hi.mono' (hfMeas y) (ae_of_all _ (hbound y))
    rw [Measure.volume_eq_prod] at hy
    unfold angularDisplacement angularAverage
    congr 1
    rw [intervalIntegral.integral_of_le Real.pi_pos.le]
    simp_rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    change (∫ p in D, f y p) = _
    rw [Measure.volume_eq_prod, setIntegral_prod _ hy]
    simp only [f, b, w, mul_right_comm]
  simpa only [ContinuousAt, he] using hlim.div_const (4 * Real.pi)

/-- In particular, approaching the surface from the matrix recovers the
same displacement as the affine field on the inclusion side. -/
theorem tendsto_angularDisplacement_exterior_boundary (e : Ellipsoid) (lam mu : ℝ)
    (τ : Tensor 3) (hμ : mu ≠ 0) (hLong : lam + 2 * mu ≠ 0) (x : Vector 3)
    (hx : ∑ i, (e.normalized x i) ^ 2 = 1) :
    Tendsto (angularDisplacement e lam mu τ)
      (𝓝[{y | 1 < ∑ i, (e.normalized y i) ^ 2}] x)
      (𝓝 ((angularGradient e lam mu τ).mulVec (x - e.center))) := by
  rw [← angularDisplacement_eq_mulVec_of_boundary e lam mu τ hμ hLong x hx]
  exact (continuousAt_angularDisplacement_of_boundary e lam mu τ hμ hLong x hx).continuousWithinAt

/-- Along the surface, the differential of displacement is the differential
of the same affine field as on the interior side. -/
theorem hasFDerivWithinAt_angularDisplacement_boundary (e : Ellipsoid) (lam mu : ℝ)
    (τ : Tensor 3) (hμ : mu ≠ 0) (hLong : lam + 2 * mu ≠ 0) (x : Vector 3)
    (hx : ∑ i, (e.normalized x i) ^ 2 = 1) :
    HasFDerivWithinAt (angularDisplacement e lam mu τ)
      ((angularGradient e lam mu τ).toLin'.toContinuousLinearMap)
      {y | ∑ i, (e.normalized y i) ^ 2 = 1} x := by
  let L := (angularGradient e lam mu τ).toLin'.toContinuousLinearMap
  have h (y : Vector 3) (hy : ∑ i, (e.normalized y i) ^ 2 = 1) :
      angularDisplacement e lam mu τ y = L y + -L e.center := by
    have he := angularDisplacement_eq_mulVec_of_boundary e lam mu τ hμ hLong y hy
    change angularDisplacement e lam mu τ y = L (y - e.center) at he
    simpa only [sub_eq_add_neg, map_add, map_neg] using he
  exact ((L.hasFDerivAt (x := x)).add_const (-L e.center)).hasFDerivWithinAt.congr'
    (fun y hy => h y hy) hx

end LeanSolid.Elastostatics.Eshelby
