module

public import LeanSolid.Constitutive.Hyperelasticity.Ericksen.Weak.Balance
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Radial averages of distributionally harmonic Cartesian scalar fields. -/

@[expose] public section

noncomputable section
namespace LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen

open LeanSolid.Math LeanSolid.ContinuumMechanics
open MeasureTheory TopologicalSpace Set Filter
open scoped ContDiff Distributions Convolution Topology Matrix Matrix.Norms.Operator

private def positivePower (n : ℕ) (t : ℝ) : ℝ := (max t 0)^n

private theorem hasDerivAt_positivePower (n : ℕ) (hn : 0 < n) (t : ℝ) :
    HasDerivAt (positivePower (n + 1)) ((n + 1 : ℕ) * positivePower n t) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have h : positivePower (n + 1) =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [gt_mem_nhds ht] with s hs
      simp [positivePower, max_eq_right hs.le]
    simpa [positivePower, max_eq_right ht.le, zero_pow hn.ne'] using
      (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq h
  · have hp : HasDerivWithinAt (positivePower (n+1)) 0 (Ici 0) 0 := by
      have hd := (hasDerivAt_id (0 : ℝ)).pow (n+1)
      have hz : (↑(n+1) * (0 : ℝ)^(n+1-1) * 1) = 0 := by simp [zero_pow hn.ne']
      simp only [id_eq, hz] at hd
      exact hd.hasDerivWithinAt.congr (fun s hs => by simp [positivePower, max_eq_left (show 0 ≤ s from hs)]) (by
        simp [positivePower])
    have hm : HasDerivWithinAt (positivePower (n+1)) 0 (Iic 0) 0 :=
      (hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr
        (fun s hs => by simp [positivePower, max_eq_right (show s ≤ 0 from hs)]) (by simp [positivePower])
    simpa [Ici_union_Iic, positivePower, zero_pow hn.ne'] using hp.union hm
  · have h : positivePower (n + 1) =ᶠ[𝓝 t] fun s => s^(n+1) := by
      filter_upwards [lt_mem_nhds ht] with s hs
      simp [positivePower, max_eq_left hs.le]
    simpa [positivePower, max_eq_left ht.le] using
      ((hasDerivAt_id t).pow (n+1)).congr_of_eventuallyEq h

private theorem positivePower_contDiff {n k : ℕ} (hn : k < n) :
    ContDiff ℝ k (positivePower n) := by
  induction k generalizing n with
  | zero =>
    exact contDiff_zero.mpr ((continuous_id.max continuous_const).pow n)
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      have hkn : k < n := by omega
      have hn' : 0 < n := by omega
      have hd (x : ℝ) := hasDerivAt_positivePower n hn' x
      have hd' : deriv (positivePower (n+1)) = fun x => ((n+1 : ℕ) : ℝ) * positivePower n x :=
        funext fun x => (hd x).deriv
      rw [Nat.cast_succ, contDiff_succ_iff_deriv]
      refine ⟨fun x => (hd x).differentiableAt, by simp, ?_⟩
      rw [hd']
      have hs : ContDiff ℝ k (positivePower n) := ih hkn
      exact ContDiff.mul contDiff_const hs

private def radialArgument (z : V) : ℝ := 1 - ∑ j : Fin 3, (z j)^2

private def radialWeight : V → ℝ := fun z => positivePower 3 (radialArgument z)
private def radialTest : V → ℝ := fun z => positivePower 4 (radialArgument z)

private theorem radialArgument_smooth {n : ℕ∞ω} : ContDiff ℝ n radialArgument := by
  unfold radialArgument
  exact contDiff_const.sub (ContDiff.sum fun j _ => ((ContinuousLinearMap.proj j :
    V →L[ℝ] ℝ).contDiff.pow 2))

private theorem radialWeight_c2 : ContDiff ℝ 2 radialWeight :=
  (positivePower_contDiff (n := 3) (k := 2) (by decide)).comp radialArgument_smooth

private theorem radialTest_c1 : ContDiff ℝ 1 radialTest :=
  (positivePower_contDiff (n := 4) (k := 1) (by decide)).comp radialArgument_smooth

private theorem radial_zero {z : V} (hz : z ∉ Metric.closedBall (0 : V) 1) {n : ℕ}
    (hn : n ≠ 0) : positivePower n (radialArgument z) = 0 := by
  have hnz : ¬ ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
  rw [pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1)] at hnz
  push Not at hnz
  obtain ⟨j, hj⟩ := hnz
  have h : (z j)^2 ≤ ∑ j : Fin 3, (z j)^2 :=
    Finset.single_le_sum (fun k _ => sq_nonneg (z k)) (Finset.mem_univ j)
  have : radialArgument z ≤ 0 := by
    unfold radialArgument
    rw [Real.norm_eq_abs] at hj
    nlinarith [sq_abs (z j), sq_nonneg (|z j| - 1)]
  simp [positivePower, max_eq_right this, zero_pow hn]

private theorem radialWeight_support : tsupport radialWeight ⊆ Metric.closedBall (0 : V) 1 :=
  closure_minimal (Function.support_subset_iff'.mpr fun _ hz => radial_zero hz (by decide : 3 ≠ 0))
    Metric.isClosed_closedBall

private theorem radialTest_support : tsupport radialTest ⊆ Metric.closedBall (0 : V) 1 :=
  closure_minimal (Function.support_subset_iff'.mpr fun _ hz => radial_zero hz (by decide : 4 ≠ 0))
    Metric.isClosed_closedBall

private theorem hasFDerivAt_radialArgument (z : V) :
    HasFDerivAt radialArgument
      (-∑ j : Fin 3, (2 * z j) • (ContinuousLinearMap.proj j : V →L[ℝ] ℝ)) z := by
  unfold radialArgument
  have hp (j : Fin 3) : HasFDerivAt (fun y : V => (y j)^2)
      ((2 * z j) • (ContinuousLinearMap.proj j : V →L[ℝ] ℝ)) z := by
    simpa using (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j).hasFDerivAt.pow 2
  exact (HasFDerivAt.fun_sum (u := Finset.univ) fun j _ => hp j).const_sub 1

private theorem radialTest_derivative (z a : V) :
    fderiv ℝ radialTest z a = (-8 * radialWeight z) * ∑ j : Fin 3, z j * a j := by
  have h := (hasDerivAt_positivePower 3 (by decide) (radialArgument z)).comp_hasFDerivAt z
    (hasFDerivAt_radialArgument z)
  change HasFDerivAt radialTest _ z at h
  rw [h.fderiv]
  simp only [smul_apply, neg_apply, sum_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  unfold radialWeight
  norm_num
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum]
  ring

private theorem exists_c1_cutoff {D : Set V} {u : V → ℝ} (ho : IsOpen D)
    (hu : ContDiffOn ℝ 1 u D) {X : V} (hx : X ∈ D) :
    ∃ (R : ℝ) (g : V → ℝ), 0 < R ∧ Metric.closedBall X R ⊆ D ∧
      ContDiff ℝ 1 g ∧ HasCompactSupport g ∧ EqOn g u (Metric.ball X R) := by
  obtain ⟨r, hr, hrD⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hx)
  let b : ContDiffBump X := ⟨r/2, r, half_pos hr, half_lt_self hr⟩
  let g (x : V) := b x * u x
  have hg : tsupport g ⊆ tsupport b := tsupport_mul_subset_left
  refine ⟨r/2, g, half_pos hr, (Metric.closedBall_subset_closedBall (half_le_self hr.le)).trans hrD,
    contDiff_iff_contDiffAt.mpr (fun x => ?_),
    b.hasCompactSupport.isCompact.of_isClosed_subset isClosed_closure hg, fun x hx' => ?_⟩
  · by_cases h : x ∈ D
    · exact b.contDiff.contDiffAt.mul (hu.contDiffAt (ho.mem_nhds h))
    · have hx' : x ∉ tsupport g := fun hx' => h (hrD (b.tsupport_eq ▸ hg hx'))
      exact (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
        (notMem_tsupport_iff_eventuallyEq.mp hx')
  · simp [g, b.one_of_mem_closedBall (Metric.ball_subset_closedBall hx')]

private def scaledTest (x : V) (r : ℝ) (y : V) : ℝ := radialTest (r⁻¹ • (y - x))

private theorem scaledTest_c1 (x : V) (r : ℝ) : ContDiff ℝ 1 (scaledTest x r) := by
  exact radialTest_c1.comp ((contDiff_id.sub (contDiff_const (c := x))).const_smul r⁻¹)

private theorem scaledTest_support (x : V) {r : ℝ} (hr : 0 < r) :
    tsupport (scaledTest x r) ⊆ Metric.closedBall x r := by
  refine closure_minimal (Function.support_subset_iff'.mpr fun y hy => ?_) Metric.isClosed_closedBall
  have hz : r⁻¹ • (y - x) ∉ Metric.closedBall (0 : V) 1 := by
    intro hh
    have h : r⁻¹ * ‖y - x‖ ≤ 1 := by
      simpa [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos hr] using hh
    apply hy
    rw [Metric.mem_closedBall, dist_eq_norm]
    rwa [inv_mul_eq_div, div_le_iff₀ hr, one_mul] at h
  exact radial_zero hz (by decide : 4 ≠ 0)

private theorem scaledTest_gradient (x y : V) (r : ℝ) (j : Fin 3) :
    coordinateGradient (scaledTest x r) y j =
      (-8 * r⁻¹) * radialWeight (r⁻¹ • (y - x)) * (r⁻¹ • (y-x)) j := by
  have ha : HasFDerivAt (fun z : V => r⁻¹ • (z - x)) (r⁻¹ • ContinuousLinearMap.id ℝ V) y :=
    ((hasFDerivAt_id (𝕜 := ℝ) y).sub_const x).const_smul r⁻¹
  have hd := (radialTest_c1.differentiable (by simp) _).hasFDerivAt.comp y ha
  change HasFDerivAt (scaledTest x r) _ y at hd
  unfold coordinateGradient partialDeriv
  rw [hd.fderiv]
  simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
    radialTest_derivative, Pi.smul_apply, smul_eq_mul]
  have hs : (∑ k : Fin 3, (r⁻¹ * (y - x) k) * (r⁻¹ * (Pi.single j 1 : V) k)) =
      (r⁻¹ * (y - x) j) * r⁻¹ := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk
      simp [Pi.single_eq_of_ne hk]
    · simp
  rw [hs]
  ring

set_option maxHeartbeats 400000 in
private theorem hasDerivAt_radialAverage {g : V → ℝ} (hg : ContDiff ℝ 1 g)
    (hgc : HasCompactSupport g) (x : V) (r : ℝ) :
    HasDerivAt (fun t : ℝ => ∫ z, radialWeight z * g (x + t • z))
      (∫ z, radialWeight z * fderiv ℝ g (x + r • z) z) r := by
  let K := Metric.closedBall (0 : V) 1
  let μ := (volume : Measure V).restrict K
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (isCompact_closedBall (0 : V) 1).measure_ne_top
  let F (t : ℝ) (z : V) := radialWeight z * g (x + t • z)
  let G (t : ℝ) (z : V) := radialWeight z * fderiv ℝ g (x + t • z) z
  have hwc : HasCompactSupport radialWeight :=
    (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure radialWeight_support
  obtain ⟨M, hM⟩ := radialWeight_c2.continuous.bounded_above_of_compact_support hwc
  have hc := hg.continuous_fderiv (by simp)
  obtain ⟨N, hN⟩ := hc.bounded_above_of_compact_support (hgc.fderiv ℝ)
  have hN0 : 0 ≤ N := (norm_nonneg _).trans (hN 0)
  have ha (t : ℝ) : Continuous (fun z : V => x + t • z) :=
    continuous_const.add (continuous_id.const_smul t)
  have hF (t : ℝ) : Continuous (F t) := radialWeight_c2.continuous.mul (hg.continuous.comp (ha t))
  have hGc (t : ℝ) : Continuous (G t) := radialWeight_c2.continuous.mul
    ((hc.comp (ha t)).clm_apply continuous_id)
  have hFint : Integrable (F r) μ := (hF r).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hdiff (z : V) (t : ℝ) : HasDerivAt (fun s => F s z) (G t z) t := by
    have ht : HasDerivAt (fun s : ℝ => x + s • z) z t := by
      simpa using ((hasDerivAt_id t).smul_const z).const_add x
    exact ((hg.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t ht).const_mul _
  have hdom : ∀ᵐ z ∂μ, ∀ t : ℝ, ‖G t z‖ ≤ M * N := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := K) Metric.isClosed_closedBall.measurableSet] with z hz
    intro t
    have hz' : ‖z‖ ≤ 1 := by simpa [K, Metric.mem_closedBall, dist_zero_right] using hz
    change ‖radialWeight z * fderiv ℝ g (x + t • z) z‖ ≤ M * N
    rw [norm_mul]
    refine mul_le_mul (hM z) ?_ (norm_nonneg _) ((norm_nonneg _).trans (hM z))
    calc
      _ ≤ ‖fderiv ℝ g (x + t • z)‖ * ‖z‖ := (fderiv ℝ g (x + t • z)).le_opNorm z
      _ ≤ N * 1 := mul_le_mul (hN _) hz' (norm_nonneg _) hN0
      _ = _ := mul_one _
  have hh := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (bound := fun _ => M * N) (s := univ) (F := F) (F' := G) univ_mem
    (Eventually.of_forall fun t => (hF t).aestronglyMeasurable) hFint
    (hGc r).aestronglyMeasurable (hdom.mono fun _ h t _ => h t) (integrable_const _)
    (Eventually.of_forall fun z t _ => hdiff z t)).2
  have hz (z : V) (h : z ∉ K) : radialWeight z = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h' => h (radialWeight_support h'))
  have he (t : ℝ) : (∫ z, F t z ∂μ) = ∫ z, F t z :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz' => by simp [F, hz z hz']
  have he' : (∫ z, G r z ∂μ) = ∫ z, G r z :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz' => by simp [G, hz z hz']
  rw [show (fun t => ∫ z, F t z ∂μ) = (fun t => ∫ z, F t z) from funext he, he'] at hh
  exact hh

private theorem radialAverage_deriv_zero {D : Set V} {u g : V → ℝ} (ho : IsOpen D)
    (hh : ∀ φ : 𝓓^{1}(⟨D, ho⟩, ℝ),
      ∫ y in D, coordinateGradient u y ⬝ᵥ coordinateGradient φ y = 0)
    (x : V) {r : ℝ} (hr : 0 < r) (hball : Metric.closedBall x r ⊆ D)
    (hgu : ∀ y ∈ Metric.closedBall x r, fderiv ℝ g y = fderiv ℝ u y) :
    (∫ z, radialWeight z * fderiv ℝ g (x + r • z) z) = 0 := by
  let φ : 𝓓^{1}(⟨D, ho⟩, ℝ) := ⟨scaledTest x r, scaledTest_c1 x r,
    (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure (scaledTest_support x hr),
    (scaledTest_support x hr).trans hball⟩
  let f (y : V) := coordinateGradient u y ⬝ᵥ coordinateGradient φ y
  have hf : (∫ y, f y) = 0 := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := D)]
    · exact hh φ
    · intro y hy
      have hp : fderiv ℝ (φ : V → ℝ) y = 0 :=
        fderiv_of_notMem_tsupport ℝ (fun hv => hy (φ.tsupport_subset hv))
      simp [f, coordinateGradient, partialDeriv, hp, dotProduct]
  have hsubst : (∫ z : V, f (x + r • z)) = 0 := by
    rw [Measure.integral_comp_smul_of_nonneg (volume : Measure V) (fun y => f (x + y)) r (hR := hr.le),
      integral_add_left_eq_self, hf, smul_zero]
  have hscalar (z : V) : r⁻¹ • (x + r • z - x) = z := by
    rw [add_comm x, add_sub_cancel_right, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  have hpoint (z : V) :
      f (x + r • z) = (-8 * r⁻¹) * (radialWeight z * fderiv ℝ g (x + r • z) z) := by
    simp only [f, dotProduct, show (φ : V → ℝ) = scaledTest x r from rfl,
      scaledTest_gradient, hscalar]
    by_cases hz : z ∈ Metric.closedBall (0 : V) 1
    · have hy : x + r • z ∈ Metric.closedBall x r := by
        simp only [Metric.mem_closedBall, dist_zero_right] at hz
        rw [Metric.mem_closedBall, dist_eq_norm, add_comm x, add_sub_cancel_right, norm_smul,
          Real.norm_eq_abs, abs_of_pos hr]
        simpa using mul_le_mul_of_nonneg_left hz hr.le
      simp only [coordinateGradient, partialDeriv, ← hgu _ hy]
      rw [show fderiv ℝ g (x + r • z) z =
          ∑ j : Fin 3, z j * fderiv ℝ g (x + r • z) (Pi.single j 1) from by
        calc
          _ = fderiv ℝ g (x + r • z) (∑ j : Fin 3, Pi.single j (z j)) := by
            rw [LinearMap.sum_single_apply]
          _ = _ := ?_
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [show Pi.single j (z j) = z j • (Pi.single j (1 : ℝ) : V) by
          rw [← Pi.single_smul, smul_eq_mul, mul_one]]
        rw [map_smul]
        rfl]
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    · have hzero : radialWeight z = 0 := radial_zero hz (by decide : 3 ≠ 0)
      simp [hzero]
  simp_rw [hpoint, integral_const_mul] at hsubst
  exact (mul_eq_zero.mp hsubst).resolve_left (mul_ne_zero (by norm_num) (inv_ne_zero hr.ne'))

private theorem radialAverage_eq_convolution (r : ℝ) (hr : 0 < r) (g : V → ℝ) :
    ∃ f : V → ℝ, ContDiff ℝ 2 f ∧ HasCompactSupport f ∧
      ∀ x : V, (∫ z, radialWeight z * g (x + r • z)) =
        |(((-r) ^ Module.finrank ℝ V)⁻¹)| *
          (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x := by
  let f (z : V) := radialWeight ((-r⁻¹) • z)
  refine ⟨f, radialWeight_c2.comp (contDiff_id.const_smul _), ?_, fun x => ?_⟩
  · apply HasCompactSupport.intro (isCompact_closedBall (0 : V) r)
    intro z hz
    have h : (-r⁻¹) • z ∉ Metric.closedBall (0 : V) 1 := by
      intro hs
      have h : r⁻¹ * ‖z‖ ≤ 1 := by
        simpa [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hr] using hs
      apply hz
      rw [Metric.mem_closedBall, dist_zero_right]
      rwa [inv_mul_eq_div, div_le_iff₀ hr, one_mul] at h
    exact radial_zero h (by decide : 3 ≠ 0)
  · rw [MeasureTheory.convolution_def]
    let q (y : V) := f y * g (x - y)
    have he (z : V) : q ((-r) • z) = radialWeight z * g (x + r • z) := by
      have hs : (-r⁻¹) • (-r) • z = z := by
        rw [smul_smul, neg_mul_neg, inv_mul_cancel₀ hr.ne', one_smul]
      change radialWeight ((-r⁻¹) • (-r) • z) * g (x - (-r) • z) = _
      rw [hs, neg_smul, sub_neg_eq_add]
    simp_rw [← he]
    exact Measure.integral_comp_smul (volume : Measure V) q (-r)

/-- A continuously differentiable field that is distributionally harmonic is locally C². -/
theorem contDiffOn_two_of_weak_harmonic {D : Set V} {u : V → ℝ}
    (ho : IsOpen D) (hu : ContDiffOn ℝ 1 u D)
    (hh : ∀ φ : 𝓓^{1}(⟨D, ho⟩, ℝ),
      ∫ x in D, coordinateGradient u x ⬝ᵥ coordinateGradient φ x = 0) :
    ContDiffOn ℝ 2 u D := by
  intro X hx
  obtain ⟨R, g, hR, hRD, hg, hgc, hgu⟩ := exists_c1_cutoff ho hu hx
  let r := R/4
  have hr : 0 < r := by dsimp [r]; positivity
  let E := Metric.ball X r
  have hER : E ⊆ Metric.ball X R := Metric.ball_subset_ball (by dsimp [r]; linarith)
  have hball {x : V} (hxE : x ∈ E) {t : ℝ} (ht : t ≤ r) :
      Metric.closedBall x t ⊆ Metric.ball X R := by
    intro y hy
    have hy' := Metric.mem_closedBall.mp hy
    have hx' := Metric.mem_ball.mp hxE
    have h := dist_triangle y x X
    apply Metric.mem_ball.mpr
    dsimp [r] at ht hx'
    linarith
  let M := ∫ z, radialWeight z
  have hM : 0 < M := radialWeight_c2.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := (0 : V))
    ((isCompact_closedBall _ _).of_isClosed_subset isClosed_closure radialWeight_support)
    (fun z => pow_nonneg (le_max_right _ 0) _)
    (by norm_num [radialWeight, radialArgument, positivePower])
  have hmean {x : V} (hxE : x ∈ E) : (∫ z, radialWeight z * g (x + r • z)) = M * g x := by
    let a (t : ℝ) := ∫ z, radialWeight z * g (x + t • z)
    have hd (t : ℝ) := hasDerivAt_radialAverage hg hgc x t
    obtain ⟨s, hs, hms⟩ := exists_deriv_eq_slope a hr
      (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => (hd t).differentiableAt.differentiableWithinAt)
    have hb := hball hxE hs.2.le
    have hs0 : deriv a s = 0 := (hd s).deriv.trans
      (radialAverage_deriv_zero ho hh x hs.1 (hb.trans (Metric.ball_subset_closedBall.trans hRD))
        (fun y hy => (hgu.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds (hb hy))).fderiv_eq))
    rw [hs0, sub_zero, eq_comm, div_eq_zero_iff, or_iff_left hr.ne'] at hms
    calc
      a r = a 0 := sub_eq_zero.mp hms
      _ = M * g x := by simp [a, M, integral_mul_const]
  obtain ⟨f, hf, hfc, havg⟩ := radialAverage_eq_convolution r hr g
  let c := |(((-r) ^ Module.finrank ℝ V)⁻¹)|
  have hcd : ContDiff ℝ 2 (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) :=
    hfc.contDiff_convolution_left _ hf hg.continuous.locallyIntegrable
  have hcd' : ContDiff ℝ 2 (fun x => (c / M) *
      (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x) :=
    contDiff_const.mul hcd
  have he : (fun x => (c / M) * (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x) =ᶠ[𝓝 X] u := by
    filter_upwards [Metric.ball_mem_nhds X hr] with x hxE
    have hm := (havg x).symm.trans (hmean hxE)
    change c * (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x = M * g x at hm
    rw [div_mul_eq_mul_div, hm, mul_div_cancel_left₀ _ hM.ne', hgu (hER hxE)]
  exact (hcd'.contDiffAt.congr_of_eventuallyEq he.symm).contDiffWithinAt

/-- One compactly supported radial kernel reproduces every C¹ weakly harmonic field on interior balls. -/
theorem exists_radial_averaging_kernel {r : ℝ} (hr : 0 < r) :
    ∃ k : V → ℝ, ContDiff ℝ 2 k ∧ HasCompactSupport k ∧
      ∀ {D : Set V} {g : V → ℝ} (ho : IsOpen D) (_hg : ContDiff ℝ 1 g) (_hgc : HasCompactSupport g),
        (∀ φ : 𝓓^{1}(⟨D, ho⟩, ℝ),
          ∫ y in D, coordinateGradient g y ⬝ᵥ coordinateGradient φ y = 0) →
        ∀ x : V, Metric.closedBall x r ⊆ D →
          (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x = g x := by
  let f (z : V) := radialWeight ((-r⁻¹) • z)
  let c := |(((-r) ^ Module.finrank ℝ V)⁻¹)|
  let M := ∫ z, radialWeight z
  let k (z : V) := (c / M) * f z
  have hM : 0 < M := radialWeight_c2.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (x := (0 : V)) ((isCompact_closedBall _ _).of_isClosed_subset isClosed_closure radialWeight_support)
    (fun z => pow_nonneg (le_max_right _ 0) _) (by norm_num [radialWeight, radialArgument, positivePower])
  refine ⟨k, contDiff_const.mul (radialWeight_c2.comp (contDiff_id.const_smul _)), ?_, ?_⟩
  · apply HasCompactSupport.intro (isCompact_closedBall (0 : V) r)
    intro z hz
    have h : (-r⁻¹) • z ∉ Metric.closedBall (0 : V) 1 := by
      intro hs
      have h : r⁻¹ * ‖z‖ ≤ 1 := by
        simpa [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hr] using hs
      apply hz
      rw [Metric.mem_closedBall, dist_zero_right]
      rwa [inv_mul_eq_div, div_le_iff₀ hr, one_mul] at h
    change c / M * radialWeight ((-r⁻¹) • z) = 0
    have hzero : radialWeight ((-r⁻¹) • z) = 0 := radial_zero h (by decide : 3 ≠ 0)
    rw [hzero, mul_zero]
  · intro D g ho hg hgc hh x hx
    let a (t : ℝ) := ∫ z, radialWeight z * g (x + t • z)
    have hd (t : ℝ) := hasDerivAt_radialAverage hg hgc x t
    obtain ⟨s, hs, hms⟩ := exists_deriv_eq_slope a hr
      (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => (hd t).differentiableAt.differentiableWithinAt)
    have hs0 : deriv a s = 0 := (hd s).deriv.trans
      (radialAverage_deriv_zero ho hh x hs.1
        ((Metric.closedBall_subset_closedBall hs.2.le).trans hx) (fun _ _ => rfl))
    rw [hs0, sub_zero, eq_comm, div_eq_zero_iff, or_iff_left hr.ne'] at hms
    have havg : a r = M * g x := (sub_eq_zero.mp hms).trans (by simp [a, M, integral_mul_const])
    have hscale : a r = c * (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x := by
      rw [MeasureTheory.convolution_def]
      let q (y : V) := f y * g (x - y)
      have he (z : V) : q ((-r) • z) = radialWeight z * g (x + r • z) := by
        have hs : (-r⁻¹) • (-r) • z = z := by
          rw [smul_smul, neg_mul_neg, inv_mul_cancel₀ hr.ne', one_smul]
        change radialWeight ((-r⁻¹) • (-r) • z) * g (x - (-r) • z) = _
        rw [hs, neg_smul, sub_neg_eq_add]
      simp_rw [a, ← he]
      exact Measure.integral_comp_smul (volume : Measure V) q (-r)
    calc
      _ = (c / M) * (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x := by
        simp_rw [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul, k, mul_assoc,
          integral_const_mul]
      _ = g x := by
        rw [div_mul_eq_mul_div, ← hscale, havg, mul_div_cancel_left₀ _ hM.ne']

end LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen
end
