module

public import LeanSolid.Math.HigherVariation
public import LeanSolid.Math.FirstVariation
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! # Parameter differentiation of ordered Cartesian field derivatives

The mixed derivative calculation extends the existing LeanSolid
`partial_partial_comm_at` argument (adapted from lean-mechanics, Apache-2.0)
to independent parameter and coordinate directions.
-/

@[expose] public section

open Filter
open scoped ContDiff Topology

namespace LeanSolid.Math

variable {n : ℕ}

/-- Directional derivative on parameter-coordinate space in a constant direction. -/
noncomputable def parameterCoordinateDerivative
    (a : ℝ × Vector n) (F : ℝ × Vector n → ℝ) (z : ℝ × Vector n) : ℝ :=
  fderiv ℝ F z a

private theorem smooth_parameterCoordinateDerivative (a : ℝ × Vector n)
    {F : ℝ × Vector n → ℝ} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (parameterCoordinateDerivative a F) :=
  (hF.fderiv_right (by simp)).clm_apply contDiff_const

private theorem spatial_slice_derivative (F : ℝ × Vector n → ℝ)
    (t : ℝ) (j : Fin n) (x : Vector n) (hF : DifferentiableAt ℝ F (t, x)) :
    partialDeriv (fun y => F (t, y)) j x =
      parameterCoordinateDerivative (0, Pi.single j 1) F (t, x) := by
  have hd := hF.hasFDerivAt.comp x
    ((hasFDerivAt_const (𝕜 := ℝ) t x).prodMk (hasFDerivAt_id x))
  exact congrArg (fun D : Vector n →L[ℝ] ℝ => D (Pi.single j 1)) hd.fderiv

private theorem parameter_slice_hasDerivAt (F : ℝ × Vector n → ℝ)
    (hF : Differentiable ℝ F) (t : ℝ) (x : Vector n) :
    HasDerivAt (fun s => F (s, x))
      (parameterCoordinateDerivative (1, 0) F (t, x)) t := by
  exact (hF (t, x)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))

private noncomputable def spatialJetFamily :
    List (Fin n) → (ℝ × Vector n → ℝ) → ℝ × Vector n → ℝ
  | [], F => F
  | j :: js, F => parameterCoordinateDerivative (0, Pi.single j 1) (spatialJetFamily js F)

private theorem smooth_spatialJetFamily (js : List (Fin n)) {F : ℝ × Vector n → ℝ}
    (hF : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (spatialJetFamily js F) := by
  induction js with
  | nil => exact hF
  | cons j js ih => exact smooth_parameterCoordinateDerivative _ ih

private theorem spatialJetFamily_slice (js : List (Fin n)) {F : ℝ × Vector n → ℝ}
    (hF : ContDiff ℝ ∞ F) (t : ℝ) :
    (fun x => spatialJetFamily js F (t, x)) = iteratedPartial js (fun x => F (t, x)) := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    funext x
    change parameterCoordinateDerivative (0, Pi.single j 1) (spatialJetFamily js F) (t, x) =
      partialDeriv (iteratedPartial js (fun y => F (t, y))) j x
    rw [← spatial_slice_derivative _ _ _ _ ((smooth_spatialJetFamily js hF).differentiable (by simp) _), ih]

/-- Ordered spatial derivatives preserve joint smoothness at a point of the
parameter-coordinate space. Each slice is differentiated in space only. -/
theorem contDiffAt_iteratedPartial_family (js : List (Fin n))
    (F : ℝ × Vector n → ℝ) (p : ℝ × Vector n) (hF : ContDiffAt ℝ ∞ F p) :
    ContDiffAt ℝ ∞ (fun q : ℝ × Vector n =>
      iteratedPartial js (fun y => F (q.1, y)) q.2) p := by
  induction js with
  | nil => exact hF
  | cons j js ih =>
    let H (q : ℝ × Vector n) := iteratedPartial js (fun y => F (q.1, y)) q.2
    have hH : ContDiffAt ℝ ∞ H p := ih
    have hd : ContDiffAt ℝ ∞ (parameterCoordinateDerivative (0, Pi.single j 1) H) p :=
      (hH.fderiv_right (by simp)).clm_apply contDiffAt_const
    apply hd.congr_of_eventuallyEq
    have hnear := (hH.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp)
    filter_upwards [hnear] with q hq
    exact spatial_slice_derivative H q.1 j q.2 (hq.differentiableAt (by simp))

/-- A smooth Lagrangian evaluated on finitely many spatial derivative slots
defines a jointly differentiable density wherever the field is smooth. -/
theorem contDiffAt_higherOrderDensity_family {ι : Type*} [Fintype ι] {m : ℕ}
    (L : Vector n × (ι → ℝ) → ℝ) (U : ℝ × Vector n → Vector m)
    (owner : ι → Fin m) (dirs : ι → List (Fin n))
    (hL : ContDiff ℝ 1 L) (p : ℝ × Vector n) (hU : ContDiffAt ℝ ∞ U p) :
    ContDiffAt ℝ 1 (fun q : ℝ × Vector n =>
      L (q.2, fun i => iteratedPartial (dirs i) (fun y => U (q.1, y) (owner i)) q.2)) p := by
  apply hL.contDiffAt.comp p
  apply contDiffAt_snd.prodMk
  exact contDiffAt_pi.mpr fun i =>
    (contDiffAt_iteratedPartial_family (dirs i) _ p (contDiffAt_pi.mp hU (owner i))).of_le
      (by simp)

private theorem jet_eq_eventually (js : List (Fin n)) (F : ℝ × Vector n → ℝ)
    (p : ℝ × Vector n) (hF : ContDiffAt ℝ ∞ F p) :
    spatialJetFamily js F =ᶠ[𝓝 p] fun q =>
      iteratedPartial js (fun y => F (q.1, y)) q.2 := by
  induction js with
  | nil => exact Filter.EventuallyEq.rfl
  | cons j js ih =>
    have hd := (contDiffAt_iteratedPartial_family js F p hF).of_le
      (show (1 : WithTop ℕ∞) ≤ ∞ by simp)
    filter_upwards [ih.eventuallyEq_nhds, hd.eventually (by simp)] with q he hq
    change parameterCoordinateDerivative (0, Pi.single j 1) (spatialJetFamily js F) q = _
    unfold parameterCoordinateDerivative
    rw [he.fderiv_eq]
    exact (spatial_slice_derivative _ q.1 j q.2 (hq.differentiableAt (by simp))).symm

private theorem jet_smooth_at (js : List (Fin n)) (F : ℝ × Vector n → ℝ)
    (p : ℝ × Vector n) (hF : ContDiffAt ℝ ∞ F p) :
    ContDiffAt ℝ ∞ (spatialJetFamily js F) p :=
  (contDiffAt_iteratedPartial_family js F p hF).congr_of_eventuallyEq
    (jet_eq_eventually js F p hF)

private theorem parameter_comm_jet_eventually (js : List (Fin n))
    (F : ℝ × Vector n → ℝ) (p : ℝ × Vector n) (hF : ContDiffAt ℝ ∞ F p) :
    parameterCoordinateDerivative (1, 0) (spatialJetFamily js F) =ᶠ[𝓝 p]
      spatialJetFamily js (parameterCoordinateDerivative (1, 0) F) := by
  induction js with
  | nil => exact Filter.EventuallyEq.rfl
  | cons j js ih =>
    let H := spatialJetFamily js F
    have hH := (jet_smooth_at js F p hF).of_le (show (2 : WithTop ℕ∞) ≤ ∞ by simp)
    filter_upwards [ih.eventuallyEq_nhds, hH.eventually (by simp)] with q he hq
    have hd : DifferentiableAt ℝ (fderiv ℝ H) q :=
      (hq.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hcomm : parameterCoordinateDerivative (1, 0)
        (parameterCoordinateDerivative (0, Pi.single j 1) H) q =
        parameterCoordinateDerivative (0, Pi.single j 1)
          (parameterCoordinateDerivative (1, 0) H) q := by
      unfold parameterCoordinateDerivative
      rw [fderiv_clm_apply hd (differentiableAt_const _),
        fderiv_clm_apply hd (differentiableAt_const _)]
      simp only [fderiv_fun_const, Pi.zero_apply, ContinuousLinearMap.comp_zero, zero_add,
        ContinuousLinearMap.flip_apply]
      exact (hq.isSymmSndFDerivAt (by simp)) _ _
    change parameterCoordinateDerivative (1, 0)
      (parameterCoordinateDerivative (0, Pi.single j 1) H) q = _
    rw [hcomm]
    exact congrArg (fun D : (ℝ × Vector n) →L[ℝ] ℝ => D (0, Pi.single j 1)) he.fderiv_eq

/-- Ordered spatial derivatives depend only on the germ of the field. -/
theorem iteratedPartial_eq_of_eventuallyEq (js : List (Fin n))
    {f g : Vector n → ℝ} {x : Vector n} (h : f =ᶠ[𝓝 x] g) :
    iteratedPartial js f =ᶠ[𝓝 x] iteratedPartial js g := by
  induction js with
  | nil => exact h
  | cons j js ih =>
    filter_upwards [ih.eventuallyEq_nhds] with y he
    exact congrArg (fun D : Vector n →L[ℝ] ℝ => D (Pi.single j 1)) he.fderiv_eq

/-- Commutation of parameter and ordered spatial derivatives only uses
joint smoothness at the parameter-coordinate point. -/
theorem hasDerivAt_iteratedPartial_family_at (js : List (Fin n))
    (F : ℝ × Vector n → ℝ) (t : ℝ) (x : Vector n)
    (hF : ContDiffAt ℝ ∞ F (t, x)) :
    HasDerivAt (fun s => iteratedPartial js (fun y => F (s, y)) x)
      (iteratedPartial js (fun y => deriv (fun s => F (s, y)) t) x) t := by
  let R := parameterCoordinateDerivative (1, 0) F
  have hR : ContDiffAt ℝ ∞ R (t, x) :=
    (hF.fderiv_right (by simp)).clm_apply contDiffAt_const
  have hd := ((jet_smooth_at js F (t, x) hF).differentiableAt (by simp)).hasFDerivAt
  have hpath := (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  have hrate : (fun y => R (t, y)) =ᶠ[𝓝 x] fun y => deriv (fun s => F (s, y)) t := by
    have hc : ContinuousAt (fun y : Vector n => (t, y)) x :=
      (continuous_const.prodMk continuous_id).continuousAt
    have hn : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 1 F (t, y) :=
      hc ((hF.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp))
    filter_upwards [hn] with y hy
    have hdy : HasFDerivAt F (fderiv ℝ F (t, y)) (t, y) :=
      (hy.differentiableAt (by simp)).hasFDerivAt
    exact (hdy.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t y))).deriv.symm
  have he := (parameter_comm_jet_eventually js F (t, x) hF).eq_of_nhds
  have hr := (jet_eq_eventually js R (t, x) hR).eq_of_nhds
  have hj := (iteratedPartial_eq_of_eventuallyEq js hrate).eq_of_nhds
  have hh := hd.comp_hasDerivAt t hpath
  refine (hh.congr_deriv (he.trans (hr.trans hj))).congr_of_eventuallyEq ?_
  have hc : ContinuousAt (fun s : ℝ => (s, x)) t :=
    (continuous_id.prodMk continuous_const).continuousAt
  exact (show (fun s => spatialJetFamily js F (s, x)) =ᶠ[𝓝 t]
    (fun s => iteratedPartial js (fun y => F (s, y)) x) from
      hc (jet_eq_eventually js F (t, x) hF)).symm

/-- At fixed coordinates the parameter derivative of an arbitrary finite
ordered spatial derivative is the same spatial derivative of the field rate. -/
theorem hasDerivAt_iteratedPartial_family (js : List (Fin n))
    (F : ℝ × Vector n → ℝ) (hF : ContDiff ℝ ∞ F) (t : ℝ) (x : Vector n) :
    HasDerivAt (fun s => iteratedPartial js (fun y => F (s, y)) x)
      (iteratedPartial js (fun y => deriv (fun s => F (s, y)) t) x) t :=
  hasDerivAt_iteratedPartial_family_at js F t x hF.contDiffAt

/-- A smooth family induces a first-order state curve. Its rate is the
fixed-coordinate field rate and the spatial gradient of that rate. -/
theorem hasDerivAt_firstOrderState_family {m : ℕ}
    (U : ℝ × Vector n → Vector m)
    (hU : ∀ i, ContDiff ℝ ∞ (fun z => U z i)) (t : ℝ) (x : Vector n) :
    let v (y : Vector n) (i : Fin m) := deriv (fun s => U (s, y) i) t
    HasDerivAt (fun s => firstOrderState (fun y => U (s, y)) x)
      (0, v x, fieldGradient v x) t := by
  let v (y : Vector n) (i : Fin m) := deriv (fun s => U (s, y) i) t
  have hvalue : HasDerivAt (fun s => U (s, x)) (v x) t :=
    hasDerivAt_pi.mpr fun i => by
      have hd := parameter_slice_hasDerivAt (fun z => U z i)
        ((hU i).differentiable (by simp)) t x
      exact hd.congr_deriv hd.deriv.symm
  have hgrad : HasDerivAt (fun s => fieldGradient (fun y => U (s, y)) x)
      (fieldGradient v x) t :=
    hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j =>
      hasDerivAt_iteratedPartial_family [j] (fun z => U z i) (hU i) t x
  exact (hasDerivAt_const t x).prodMk (hvalue.prodMk hgrad)

/-- Rate of an arbitrary finite jet slot evaluated along a moving coordinate
path. The rate at fixed coordinates and the transport contribution are
computed from the same smooth field family. -/
theorem hasDerivAt_iteratedPartial_movingPoint (js : List (Fin n))
    (F : ℝ × Vector n → ℝ) (hF : ContDiff ℝ ∞ F)
    (χ : ℝ → Vector n) (t : ℝ) (ξ : Vector n) (hχ : HasDerivAt χ ξ t) :
    HasDerivAt (fun s => iteratedPartial js (fun y => F (s, y)) (χ s))
      (iteratedPartial js (fun y => deriv (fun s => F (s, y)) t) (χ t) +
        fderiv ℝ (iteratedPartial js (fun y => F (t, y))) (χ t) ξ) t := by
  let H := spatialJetFamily js F
  have hH := (smooth_spatialJetFamily js hF).differentiable (by simp)
  let T := fderiv ℝ H (t, χ t)
  have hs (s : ℝ) :
      (fun y => H (s, y)) = iteratedPartial js (fun y => F (s, y)) :=
    spatialJetFamily_slice js hF s
  have hd := (hH (t, χ t)).hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk hχ)
  have hparam : T (1, 0) = iteratedPartial js (fun y => deriv (fun s => F (s, y)) t) (χ t) := by
    apply HasDerivAt.unique (parameter_slice_hasDerivAt H hH t (χ t))
    have hfun : (fun s => H (s, χ t)) =
        fun s => iteratedPartial js (fun y => F (s, y)) (χ t) :=
      funext fun s => congrFun (hs s) (χ t)
    rw [hfun]
    exact hasDerivAt_iteratedPartial_family js F hF t (χ t)
  have hb := (hH (t, χ t)).hasFDerivAt.comp (χ t)
    ((hasFDerivAt_const (𝕜 := ℝ) t (χ t)).prodMk (hasFDerivAt_id (χ t)))
  have hspace : fderiv ℝ (iteratedPartial js (fun y => F (t, y))) (χ t) ξ = T (0, ξ) := by
    rw [← hs t]
    exact congrArg (fun D : Vector n →L[ℝ] ℝ => D ξ) hb.fderiv
  have hadd : T (1, ξ) = T (1, 0) + T (0, ξ) := by
    rw [← map_add]
    simp
  change HasDerivAt (fun s => H (s, χ s)) (T (1, ξ)) t at hd
  rw [hadd, hparam, ← hspace] at hd
  have he : (fun s => H (s, χ s)) = fun s => iteratedPartial js (fun y => F (s, y)) (χ s) :=
    funext fun s => congrFun (hs s) (χ s)
  exact he ▸ hd

/-- The density rate from the spatial jet of a locally smooth field family. -/
theorem hasDerivAt_higherOrderDensity_family_at {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ℕ} (L : Vector n × (ι → ℝ) → ℝ) (U : ℝ × Vector n → Vector m)
    (owner : ι → Fin m) (dirs : ι → List (Fin n))
    (t : ℝ) (x : Vector n) (hU : ContDiffAt ℝ ∞ U (t, x))
    (hL : DifferentiableAt ℝ L
      (x, fun i => iteratedPartial (dirs i) (fun y => U (t, y) (owner i)) x)) :
    let z (s : ℝ) (i : ι) := iteratedPartial (dirs i) (fun y => U (s, y) (owner i)) x
    let w (i : ι) := iteratedPartial (dirs i)
      (fun y => deriv (fun s => U (s, y) (owner i)) t) x
    HasDerivAt (fun s => L (x, z s))
      (∑ i, fderiv ℝ L (x, z t) (0, Pi.single i 1) * w i) t := by
  let z (s : ℝ) (i : ι) := iteratedPartial (dirs i) (fun y => U (s, y) (owner i)) x
  let w (i : ι) := iteratedPartial (dirs i)
    (fun y => deriv (fun s => U (s, y) (owner i)) t) x
  have hz : HasDerivAt z w t := hasDerivAt_pi.mpr fun i =>
    hasDerivAt_iteratedPartial_family_at (dirs i) _ t x (contDiffAt_pi.mp hU (owner i))
  have hd := hL.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t x).prodMk hz)
  let T := fderiv ℝ L (x, z t)
  have he : ((0 : Vector n), w) = ∑ i : ι, w i • ((0 : Vector n), Pi.single i 1) := by
    apply Prod.ext
    · simp [Prod.fst_sum]
    · ext j
      simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply, mul_ite]
  have hsum : T (0, w) = ∑ i, T (0, Pi.single i 1) * w i := by
    rw [he, map_sum]
    simp only [map_smul, smul_eq_mul, mul_comm]
  exact hd.congr_deriv hsum

/-- First variation of a density depending on finitely many field derivative
slots of arbitrary order. The slot rates are computed from the field family. -/
theorem hasDerivAt_higherOrderDensity_family {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ℕ} (L : Vector n × (ι → ℝ) → ℝ) (U : ℝ × Vector n → Vector m)
    (owner : ι → Fin m) (dirs : ι → List (Fin n))
    (hU : ∀ i, ContDiff ℝ ∞ (fun z => U z i)) (t : ℝ) (x : Vector n)
    (hL : DifferentiableAt ℝ L
      (x, fun i => iteratedPartial (dirs i) (fun y => U (t, y) (owner i)) x)) :
    let z (s : ℝ) (i : ι) := iteratedPartial (dirs i) (fun y => U (s, y) (owner i)) x
    let w (i : ι) := iteratedPartial (dirs i)
      (fun y => deriv (fun s => U (s, y) (owner i)) t) x
    HasDerivAt (fun s => L (x, z s))
      (∑ i, fderiv ℝ L (x, z t) (0, Pi.single i 1) * w i) t :=
  hasDerivAt_higherOrderDensity_family_at L U owner dirs t x
    (contDiffAt_pi.mpr fun i => (hU i).contDiffAt) hL

end LeanSolid.Math
