module

public import LeanSolid.Math.FieldCalculus
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Algebra.Module.Determinant
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Action invariance and localization

The closed-ball localization argument is adapted from LG's Apache-2.0
Formalpedia solution for NoetherIVP.invariance_pointwise, submission
089f1ba8-ecee-4fb3-86bf-962657c65222. The action derivative and moving-domain
change of variables are supplied separately before localization.
-/

@[expose] public section

open Filter MeasureTheory Set LeanSolid.Math
open scoped ContDiff Topology Matrix

namespace LeanSolid.Noether

variable {n : ℕ}

/-- The Jacobian of a linear perturbation of the identity has first
variation equal to the trace of the perturbation. -/
theorem hasDerivAt_det_one_add_smul (A : Matrix (Fin n) (Fin n) ℝ) :
    HasDerivAt (fun ε : ℝ => Matrix.det ((1 : Matrix (Fin n) (Fin n) ℝ) + ε • A)) A.trace 0 := by
  let Q := (Matrix.det (1 + (Polynomial.X : Polynomial ℝ) • A.map Polynomial.C)).divX.divX
  have hlin := ((hasDerivAt_id (0 : ℝ)).const_mul A.trace).const_add 1
  have hquad := (Q.hasDerivAt 0).mul ((hasDerivAt_id (0 : ℝ)).pow 2)
  have hd : HasDerivAt (fun ε : ℝ => 1 + A.trace * ε + Q.eval ε * ε ^ 2) A.trace 0 := by
    simpa using hlin.fun_add hquad
  have he : (fun ε : ℝ => Matrix.det ((1 : Matrix (Fin n) (Fin n) ℝ) + ε • A)) =
      fun ε : ℝ => 1 + A.trace * ε + Q.eval ε * ε ^ 2 := by
    funext ε
    exact Matrix.det_one_add_smul ε A
  rw [he]
  exact hd

/-- At the identity an affine-in-parameter Cartesian coordinate change
`x ↦ x + ε ξ(x)` has Jacobian rate `div ξ`. -/
theorem hasDerivAt_jacobian_affine (ξ : Vector n → Vector n)
    (x : Vector n) (hξ : Differentiable ℝ ξ) :
    HasDerivAt (fun ε : ℝ => (fderiv ℝ (fun y => y + ε • ξ y) x).det)
      (coordinateDivergence ξ x) 0 := by
  let A : Matrix (Fin n) (Fin n) ℝ := Matrix.of (fieldGradient ξ x)
  have htrace : A.trace = coordinateDivergence ξ x := rfl
  have he (ε : ℝ) :
      (fderiv ℝ (fun y => y + ε • ξ y) x).det = Matrix.det ((1 : Matrix (Fin n) (Fin n) ℝ) + ε • A) := by
    change (fderiv ℝ (fun y => y + ε • ξ y) x).toLinearMap.det = _
    rw [← LinearMap.det_toMatrix']
    congr 1
    ext i j
    have hdiff : Differentiable ℝ (fun y : Vector n => y + ε • ξ y) :=
      differentiable_id.add (hξ.const_smul ε)
    have hd (k : Fin n) : Differentiable ℝ (fun y => ξ y k) :=
      (differentiable_pi.mp hξ) k
    have hid : Differentiable ℝ (fun y : Vector n => y i) :=
      (differentiable_pi.mp differentiable_id) i
    rw [LinearMap.toMatrix'_apply]
    change (fderiv ℝ (fun y => y + ε • ξ y) x (Pi.single j 1)) i = _
    have hcomponent : partialDeriv (fun y => (y + ε • ξ y) i) j x =
        (fderiv ℝ (fun y => y + ε • ξ y) x (Pi.single j 1)) i := by
      rw [partialDeriv, fderiv_apply (hdiff x)]
      rfl
    rw [← hcomponent]
    change partialDeriv (fun y => y i + ε * ξ y i) j x = _
    rw [partial_add hid (hd i |>.const_mul ε) j]
    simp only [partial_const_mul ε (hd i) j, partial_coord, Matrix.add_apply,
      Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, A, fieldGradient]
    congr 1
    simp [Matrix.one_apply, Pi.single_apply]
  simpa only [← he, htrace] using hasDerivAt_det_one_add_smul A

private theorem integral_closedBall_eq_zero_imp_zero
    (G : Vector n → ℝ) (hG : Continuous G)
    (hI : ∀ c r, (∫ x in Metric.closedBall c r, G x) = 0) : ∀ x, G x = 0 := by
  have not_pos (F : Vector n → ℝ) (hF : Continuous F)
      (hFint : ∀ c r, (∫ x in Metric.closedBall c r, F x) = 0)
      (x : Vector n) (hx : 0 < F x) : False := by
    obtain ⟨δ, hδ, hball⟩ := Metric.continuous_iff.mp hF x (F x / 2) (by linarith)
    let K := Metric.closedBall x (δ / 2)
    have hK : IsCompact K := isCompact_closedBall _ _
    have hlower (y : Vector n) (hy : y ∈ K) : F x / 2 ≤ F y := by
      have hd : dist y x < δ := lt_of_le_of_lt (Metric.mem_closedBall.mp hy) (by linarith)
      have he := hball y hd
      rw [Real.dist_eq] at he
      linarith [(abs_lt.mp he).1]
    have hconst : IntegrableOn (fun _ : Vector n => F x / 2) K :=
      continuousOn_const.integrableOn_compact hK
    have hFi : IntegrableOn F K := hF.continuousOn.integrableOn_compact hK
    have hle := setIntegral_mono_on hconst hFi hK.measurableSet hlower
    have hzero : (∫ y in K, F y) = 0 := hFint _ _
    rw [hzero, setIntegral_const, smul_eq_mul, Measure.real] at hle
    have hvol : 0 < (volume K).toReal :=
      ENNReal.toReal_pos (Metric.measure_closedBall_pos volume x (r := δ / 2) (by linarith)).ne'
        hK.measure_lt_top.ne
    exact (not_lt_of_ge hle) (mul_pos hvol (by linarith))
  intro x
  rcases lt_trichotomy (G x) 0 with hx | hx | hx
  · exact (not_pos (fun y => -G y) hG.neg (fun c r => by simp [integral_neg, hI c r])
      x (by linarith)).elim
  · exact hx
  · exact (not_pos G hG hI x hx).elim

/-- A differentiable pulled-back action on a compact set. Its derivative is
the integral of the pointwise parameter derivatives. -/
theorem hasDerivAt_pulledBackAction_on (K : Set (Vector n)) (hK : IsCompact K)
    (F : ℝ → Vector n → ℝ) (D : Set ℝ) (hD : IsOpen D) (h0 : 0 ∈ D)
    (hF : ContDiffOn ℝ 1 (Function.uncurry F) (D ×ˢ K))
    (G : Vector n → ℝ) (hG : ∀ x ∈ K, HasDerivAt (fun ε => F ε x) (G x) 0) :
    HasDerivAt (fun ε => ∫ x in K, F ε x) (∫ x in K, G x) 0 := by
  have hd := hasFDerivAt_integral_of_contDiffOn (f := F) (μ := volume)
    (x₀ := 0) (u := D) (hD.mem_nhds h0) hK hK.measure_lt_top.ne subset_rfl hF
  have hc : ContinuousOn (fun x => fderiv ℝ (fun ε => F ε x) (0 : ℝ)) K :=
    (hF.fderiv_left hD (n := 0)).continuousOn.comp
      (continuous_const.prodMk continuous_id).continuousOn (fun x hx => ⟨h0, hx⟩)
  have hi : IntegrableOn (fun x => fderiv ℝ (fun ε => F ε x) (0 : ℝ)) K :=
    hc.integrableOn_compact hK
  have heval := (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).integral_comp_comm hi
  change (∫ x in K, deriv (fun ε => F ε x) 0) =
    (∫ x in K, fderiv ℝ (fun ε => F ε x) 0) 1 at heval
  have hh := hd.hasDerivAt
  change HasDerivAt _ ((∫ x in K, fderiv ℝ (fun ε => F ε x) 0) 1) 0 at hh
  rw [← heval] at hh
  refine hh.congr_deriv (setIntegral_congr_fun hK.measurableSet ?_)
  intro x hx
  exact (hG x hx).deriv

/-- The derivative of an action on a moving Cartesian domain is computed on
the fixed domain using the pulled-back density and positive Jacobian.
`χ` is the map of independent coordinates and `W` is the transformed
density per unit volume in those coordinates. The hypotheses are local in
the transformation parameter for change of variables. -/
theorem hasDerivAt_movingAction_on (K : Set (Vector n)) (hK : IsCompact K)
    (χ : ℝ → Vector n → Vector n) (W : ℝ → Vector n → ℝ)
    (F : ℝ → Vector n → ℝ) (D : Set ℝ) (hD : IsOpen D) (h0 : 0 ∈ D)
    (hF : ContDiffOn ℝ 1 (Function.uncurry F) (D ×ˢ K))
    (G : Vector n → ℝ) (hG : ∀ x ∈ K, HasDerivAt (fun ε => F ε x) (G x) 0)
    (hchange : ∀ᶠ ε : ℝ in 𝓝 0, InjOn (χ ε) K ∧
      ∀ x ∈ K, DifferentiableAt ℝ (χ ε) x ∧
        0 < (fderiv ℝ (χ ε) x).det ∧
        F ε x = (fderiv ℝ (χ ε) x).det * W ε (χ ε x)) :
    HasDerivAt (fun ε => ∫ y in χ ε '' K, W ε y) (∫ x in K, G x) 0 := by
  apply (hasDerivAt_pulledBackAction_on K hK F D hD h0 hF G hG).congr_of_eventuallyEq
  filter_upwards [hchange] with ε hε
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hK.measurableSet
    (fun x hx => (hε.2 x hx).1.hasFDerivAt.hasFDerivWithinAt) hε.1]
  apply setIntegral_congr_fun hK.measurableSet
  intro x hx
  change |(fderiv ℝ (χ ε) x).det| • W ε (χ ε x) = F ε x
  rw [abs_of_pos (hε.2 x hx).2.1, smul_eq_mul, (hε.2 x hx).2.2]

/-- A differentiable pulled-back action on a compact set. Its derivative is
the integral of the pointwise parameter derivatives. -/
theorem hasDerivAt_pulledBackAction (K : Set (Vector n)) (hK : IsCompact K)
    (F : ℝ → Vector n → ℝ) (hF : ContDiff ℝ 1 (Function.uncurry F))
    (G : Vector n → ℝ) (hG : ∀ x, HasDerivAt (fun ε => F ε x) (G x) 0) :
    HasDerivAt (fun ε => ∫ x in K, F ε x) (∫ x in K, G x) 0  :=
  hasDerivAt_pulledBackAction_on K hK F univ isOpen_univ (mem_univ _) hF.contDiffOn G (fun x _ => hG x)

/-- The derivative of an action on a moving Cartesian domain is computed on
the fixed domain using the pulled-back density and positive Jacobian.
`χ` is the map of independent coordinates and `W` is the transformed
density per unit volume in those coordinates. The hypotheses are local in
the transformation parameter for change of variables. -/
theorem hasDerivAt_movingAction (K : Set (Vector n)) (hK : IsCompact K)
    (χ : ℝ → Vector n → Vector n) (W : ℝ → Vector n → ℝ)
    (F : ℝ → Vector n → ℝ) (hF : ContDiff ℝ 1 (Function.uncurry F))
    (G : Vector n → ℝ) (hG : ∀ x, HasDerivAt (fun ε => F ε x) (G x) 0)
    (hchange : ∀ᶠ ε : ℝ in 𝓝 0, InjOn (χ ε) K ∧
      ∀ x ∈ K, DifferentiableAt ℝ (χ ε) x ∧
        0 < (fderiv ℝ (χ ε) x).det ∧
        F ε x = (fderiv ℝ (χ ε) x).det * W ε (χ ε x)) :
    HasDerivAt (fun ε => ∫ y in χ ε '' K, W ε y) (∫ x in K, G x) 0  :=
  hasDerivAt_movingAction_on K hK χ W F univ isOpen_univ (mem_univ _) hF.contDiffOn G
    (fun x _ => hG x) hchange

/-- Exact invariance of each moving closed-ball action forces its continuous
first-variation density to vanish pointwise. This combines differentiation of
the pulled-back action with the localization from equations (10)–(11). -/
theorem movingAction_local_invariance_near_zero
    (χ : ℝ → Vector n → Vector n) (W : ℝ → Vector n → ℝ)
    (F : ℝ → Vector n → ℝ) (hF : ∀ x, ContDiffAt ℝ 1 (Function.uncurry F) (0, x))
    (G : Vector n → ℝ) (hG : ∀ x, HasDerivAt (fun ε => F ε x) (G x) 0)
    (hGc : Continuous G)
    (hchange : ∀ c r, ∀ᶠ ε : ℝ in 𝓝 0, InjOn (χ ε) (Metric.closedBall c r) ∧
      ∀ x ∈ Metric.closedBall c r, DifferentiableAt ℝ (χ ε) x ∧
        0 < (fderiv ℝ (χ ε) x).det ∧
        F ε x = (fderiv ℝ (χ ε) x).det * W ε (χ ε x))
    (hinv : ∀ c r, ∀ᶠ ε : ℝ in 𝓝 0,
      (∫ y in χ ε '' Metric.closedBall c r, W ε y) =
        ∫ y in χ 0 '' Metric.closedBall c r, W 0 y) :
    ∀ x, G x = 0 := by
  apply integral_closedBall_eq_zero_imp_zero G hGc
  intro c r
  let K := Metric.closedBall c r
  have hK : IsCompact K := isCompact_closedBall _ _
  have he : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ x ∈ K,
      ContDiffAt ℝ 1 (Function.uncurry F) (ε, x) :=
    hK.eventually_forall_of_forall_eventually fun x _ => (hF x).eventually (by simp)
  obtain ⟨D, hD, hDopen, h0⟩ := mem_nhds_iff.mp he
  have hFK : ContDiffOn ℝ 1 (Function.uncurry F) (D ×ˢ K) :=
    fun p hp => (hD hp.1 p.2 hp.2).contDiffWithinAt
  have hd := hasDerivAt_movingAction_on K hK χ W F D hDopen h0 hFK G
    (fun x _ => hG x) (hchange c r)
  exact hd.unique ((hasDerivAt_const 0
    (∫ y in χ 0 '' Metric.closedBall c r, W 0 y)).congr_of_eventuallyEq (hinv c r))

/-- Exact invariance of each moving closed-ball action forces its continuous
first-variation density to vanish pointwise. This combines differentiation of
the pulled-back action with the localization from equations (10)–(11). -/
theorem movingAction_local_invariance
    (χ : ℝ → Vector n → Vector n) (W : ℝ → Vector n → ℝ)
    (F : ℝ → Vector n → ℝ) (hF : ContDiff ℝ 1 (Function.uncurry F))
    (G : Vector n → ℝ) (hG : ∀ x, HasDerivAt (fun ε => F ε x) (G x) 0)
    (hGc : Continuous G)
    (hchange : ∀ c r, ∀ᶠ ε : ℝ in 𝓝 0, InjOn (χ ε) (Metric.closedBall c r) ∧
      ∀ x ∈ Metric.closedBall c r, DifferentiableAt ℝ (χ ε) x ∧
        0 < (fderiv ℝ (χ ε) x).det ∧
        F ε x = (fderiv ℝ (χ ε) x).det * W ε (χ ε x))
    (hinv : ∀ c r, ∀ᶠ ε : ℝ in 𝓝 0,
      (∫ y in χ ε '' Metric.closedBall c r, W ε y) =
        ∫ y in χ 0 '' Metric.closedBall c r, W 0 y) :
    ∀ x, G x = 0 :=
  movingAction_local_invariance_near_zero χ W F (fun _ => hF.contDiffAt) G hG hGc hchange hinv

/-- Product and chain rule for the pulled-back density in Noether's equation
(10). The Jacobian rate is the divergence of the coordinate generator. -/
theorem hasDerivAt_pulledBackDensity
    (W : ℝ × Vector n → ℝ) (χ : ℝ → Vector n → Vector n)
    (J : ℝ → Vector n → ℝ) (ξ : Vector n → Vector n) (x : Vector n)
    (hχ₀ : χ 0 x = x) (hχ : HasDerivAt (fun ε => χ ε x) (ξ x) 0)
    (hJ₀ : J 0 x = 1)
    (hJ : HasDerivAt (fun ε => J ε x) (coordinateDivergence ξ x) 0)
    (hW : DifferentiableAt ℝ W (0, x))
    (hW₀ : Differentiable ℝ (fun y => W (0, y)))
    (hξ : ∀ j, Differentiable ℝ (fun y => ξ y j)) :
    HasDerivAt (fun ε => J ε x * W (ε, χ ε x))
      (fderiv ℝ W (0, x) (1, 0) +
        coordinateDivergence (fun y => W (0, y) • ξ y) x) 0 := by
  let T := fderiv ℝ W (0, x)
  have hp := (hasDerivAt_id (0 : ℝ)).prodMk hχ
  have hd := hW.hasFDerivAt.comp_hasDerivAt_of_eq 0 hp (by simp [hχ₀])
  have hmaterial : HasDerivAt (fun ε => W (ε, χ ε x))
      (T (1, 0) + T (0, ξ x)) 0 := by
    have hadd : T (1, ξ x) = T (1, 0) + T (0, ξ x) := by
      rw [← map_add]
      simp
    exact hd.congr_deriv hadd
  have hpartial (j : Fin n) :
      partialDeriv (fun y => W (0, y)) j x = T (0, Pi.single j 1) := by
    have he := hW.hasFDerivAt.comp x
      ((hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) x).prodMk (hasFDerivAt_id x))
    exact congrArg (fun D : Vector n →L[ℝ] ℝ => D (Pi.single j 1)) he.fderiv
  have hsum : (∑ j, partialDeriv (fun y => W (0, y)) j x * ξ x j) =
      T (0, ξ x) := by
    simp_rw [hpartial]
    have he : ((0 : ℝ), ξ x) = ∑ j : Fin n, ξ x j • ((0 : ℝ), Pi.single j 1) := by
      apply Prod.ext
      · simp [Prod.fst_sum]
      · ext k
        simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply, mul_ite]
    rw [he, map_sum]
    simp only [map_smul, smul_eq_mul, mul_comm]
  have hdiv : coordinateDivergence (fun y => W (0, y) • ξ y) x =
      T (0, ξ x) + W (0, x) * coordinateDivergence ξ x := by
    have he (j : Fin n) := congrFun (partial_mul hW₀ (hξ j) j) x
    change (∑ j, partialDeriv (fun y => W (0, y) * ξ y j) j x) = _
    simp only [he, Finset.sum_add_distrib, ← Finset.mul_sum, hsum, coordinateDivergence]
  have hprod := hJ.mul hmaterial
  apply hprod.congr_deriv
  change coordinateDivergence ξ x * W (0, χ 0 x) + J 0 x * (T (1, 0) + T (0, ξ x)) = _
  rw [hχ₀, hJ₀, one_mul, hdiv]
  ring

/-- Noether's equation (9). The field rate at fixed coordinates equals the
rate following the coordinate map minus the spatial derivative applied to the
coordinate generator. The target dimension is independent of the base dimension. -/
theorem fixedCoordinateRate_of_movingField {m : ℕ}
    (U : ℝ × Vector n → Vector m) (χ : ℝ → Vector n → Vector n)
    (x ξ : Vector n) (η : Vector m)
    (hχ₀ : χ 0 x = x) (hχ : HasDerivAt (fun ε => χ ε x) ξ 0)
    (hU : DifferentiableAt ℝ U (0, x))
    (hη : HasDerivAt (fun ε => U (ε, χ ε x)) η 0) :
    fderiv ℝ U (0, x) (1, 0) =
      η - fderiv ℝ (fun y => U (0, y)) x ξ := by
  let T := fderiv ℝ U (0, x)
  have hd := hU.hasFDerivAt.comp_hasDerivAt_of_eq 0
    ((hasDerivAt_id (0 : ℝ)).prodMk hχ) (by simp [hχ₀])
  have hsum : T (1, 0) + T (0, ξ) = η := by
    rw [← map_add]
    have hh : ((1 : ℝ), (0 : Vector n)) + (0, ξ) = (1, ξ) := by simp
    rw [hh]
    exact hd.unique hη
  have hb := hU.hasFDerivAt.comp x
    ((hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) x).prodMk (hasFDerivAt_id x))
  have hbase : fderiv ℝ (fun y => U (0, y)) x ξ = T (0, ξ) :=
    congrArg (fun D : Vector n →L[ℝ] Vector m => D ξ) hb.fderiv
  rw [hbase]
  exact eq_sub_of_add_eq hsum

/-- Equation (11) of Noether's paper for a moving Cartesian domain.
Exact action invariance on every closed ball implies that the fixed-coordinate
density rate plus the divergence of the transport term is zero. The pointwise
coordinate and Jacobian rates are supplied as hypotheses. -/
theorem local_density_invariance_of_movingAction
    (W : ℝ × Vector n → ℝ) (χ : ℝ → Vector n → Vector n)
    (J : ℝ → Vector n → ℝ) (ξ : Vector n → Vector n)
    (hχ₀ : ∀ x, χ 0 x = x) (hχ : ∀ x, HasDerivAt (fun ε => χ ε x) (ξ x) 0)
    (hJ₀ : ∀ x, J 0 x = 1)
    (hJ : ∀ x, HasDerivAt (fun ε => J ε x) (coordinateDivergence ξ x) 0)
    (hW : ∀ x, DifferentiableAt ℝ W (0, x))
    (hW₀ : Differentiable ℝ (fun y => W (0, y)))
    (hξ : ∀ j, Differentiable ℝ (fun y => ξ y j))
    (hF : ContDiff ℝ 1 (fun p : ℝ × Vector n => J p.1 p.2 * W (p.1, χ p.1 p.2)))
    (hRate : Continuous (fun x => fderiv ℝ W (0, x) (1, 0) +
      coordinateDivergence (fun y => W (0, y) • ξ y) x))
    (hchange : ∀ c r, ∀ᶠ ε : ℝ in 𝓝 0, InjOn (χ ε) (Metric.closedBall c r) ∧
      ∀ x ∈ Metric.closedBall c r, DifferentiableAt ℝ (χ ε) x ∧
        0 < (fderiv ℝ (χ ε) x).det ∧ J ε x = (fderiv ℝ (χ ε) x).det)
    (hinv : ∀ c r, ∀ᶠ ε : ℝ in 𝓝 0,
      (∫ y in χ ε '' Metric.closedBall c r, W (ε, y)) =
        ∫ y in χ 0 '' Metric.closedBall c r, W (0, y)) :
    ∀ x, fderiv ℝ W (0, x) (1, 0) +
      coordinateDivergence (fun y => W (0, y) • ξ y) x = 0 := by
  refine movingAction_local_invariance χ (fun ε y => W (ε, y))
    (fun ε x => J ε x * W (ε, χ ε x)) hF _ (fun x => ?_) hRate ?_ hinv
  · exact hasDerivAt_pulledBackDensity W χ J ξ x (hχ₀ x) (hχ x) (hJ₀ x) (hJ x)
      (hW x) hW₀ hξ
  · intro c r
    filter_upwards [hchange c r] with ε hε
    exact ⟨hε.1, fun x hx =>
      ⟨(hε.2 x hx).1, (hε.2 x hx).2.1, by rw [(hε.2 x hx).2.2]⟩⟩

end LeanSolid.Noether
