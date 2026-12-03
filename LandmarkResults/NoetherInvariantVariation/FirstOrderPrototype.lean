import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Noether's second theorem: a one-dimensional first-order prototype

For a generator of the form `R * f + S * f'`, the first variation after
eliminating the original field variation has the form `A * f + B * f'`.
The first theorem below proves the integration-by-parts and localization step.
The second applies it to a scalar Euler–Lagrange expression.

See §2 of Noether, *Invariante Variationsprobleme* (1918),
English translation at https://arxiv.org/abs/physics/0503066.
-/

open MeasureTheory
open scoped ContDiff

namespace LeanSolid.NoetherPrototype

/-- On the real time axis, a continuous coefficient `A` and a continuously
differentiable coefficient `B` define a variation that vanishes against every
smooth compactly supported real test function exactly when `A = B'` pointwise.
The integral is with respect to Lebesgue measure. -/
theorem vanishing_first_variation_iff
    (A B : ℝ → ℝ) (hA : Continuous A) (hB : ContDiff ℝ 1 B) :
    (∀ f : ℝ → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      (∫ t : ℝ, A t * f t + B t * deriv f t) = 0) ↔
      ∀ t, A t = deriv B t := by
  have hB' := hB.continuous_deriv le_rfl
  have transfer (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
      (∫ t : ℝ, A t * f t + B t * deriv f t) =
        ∫ t : ℝ, f t * (A t - deriv B t) := by
    have hf' : Continuous (deriv f) := hf.continuous_deriv (by simp)
    have hAf : Integrable (fun t => A t * f t) :=
      (hA.mul hf.continuous).integrable_of_hasCompactSupport hfc.mul_left
    have hBf' : Integrable (B * deriv f) :=
      (hB.continuous.mul hf').integrable_of_hasCompactSupport hfc.deriv.mul_left
    have hB'f : Integrable (deriv B * f) :=
      (hB'.mul hf.continuous).integrable_of_hasCompactSupport hfc.mul_left
    have hBf : Integrable (B * f) :=
      (hB.continuous.mul hf.continuous).integrable_of_hasCompactSupport hfc.mul_left
    have hibp := integral_mul_deriv_eq_deriv_mul_of_integrable
      (fun t _ => (hB.differentiable one_ne_zero t).hasDerivAt)
      (fun t _ => (hf.differentiable (by simp) t).hasDerivAt) hBf' hB'f hBf
    rw [integral_add hAf (show Integrable (fun t => B t * deriv f t) from hBf'), hibp]
    calc
      _ = ∫ t : ℝ, A t * f t - deriv B t * f t := by
        rw [integral_sub hAf (show Integrable (fun t => deriv B t * f t) from hB'f),
          sub_eq_add_neg]
      _ = _ := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun t => by ring
  constructor
  · intro hinvariant
    have hdiff : Continuous (fun t => A t - deriv B t) := hA.sub hB'
    have ha : (fun t => A t - deriv B t) =ᵐ[volume] (0 : ℝ → ℝ) := by
      apply ae_eq_zero_of_integral_contDiff_smul_eq_zero hdiff.locallyIntegrable
      intro f hf hfc
      simpa only [smul_eq_mul, ← transfer f hf hfc] using hinvariant f hf hfc
    have hp := Measure.eq_of_ae_eq ha hdiff continuous_const
    intro t
    exact sub_eq_zero.mp (congrFun hp t)
  · intro h f hf hfc
    rw [transfer f hf hfc]
    simp [h]

/-- For the scalar Euler–Lagrange expression `E` and first-order generator
`R * f + S * f'`, vanishing of the integrated variation implies the identity
`E * R = (E * S)'`. No equation of motion for the underlying field is assumed. -/
theorem first_order_noether_identity
    (E R S : ℝ → ℝ) (hER : Continuous (E * R)) (hES : ContDiff ℝ 1 (E * S))
    (hinvariant : ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      (∫ t : ℝ, E t * (R t * f t + S t * deriv f t)) = 0) :
    ∀ t, E t * R t = deriv (E * S) t := by
  apply (vanishing_first_variation_iff (E * R) (E * S) hER hES).mp
  intro f hf hfc
  convert hinvariant f hf hfc using 1
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun t => by
    simp only [Pi.mul_apply]
    ring


/-- Relative action on the real time axis for the dimensionless density
`(q' - v)^2 / 2`. Subtracting the base density makes compactly supported
variations integrable even when the base action on the whole line diverges.
The integration measure is Lebesgue time. -/
noncomputable def relativeAction (q v h k : ℝ → ℝ) (ε : ℝ) : ℝ :=
  ∫ t : ℝ, ((deriv (fun s => q s + ε * h s) t - (v t + ε * k t)) ^ 2 -
    (deriv q t - v t) ^ 2) / 2

/-- Exact invariance under the finite transformation
`q ↦ q + ε f`, `v ↦ v + ε f'`. The density difference vanishes pointwise. -/
theorem relativeAction_gauge_invariant (q v f : ℝ → ℝ)
    (hq : Differentiable ℝ q) (hf : Differentiable ℝ f) (ε : ℝ) :
    relativeAction q v f (deriv f) ε = 0 := by
  have hshift (t : ℝ) : deriv (fun s => q s + ε * f s) t =
      deriv q t + ε * deriv f t :=
    (((hq t).hasDerivAt).add ((hf t).hasDerivAt.const_mul ε)).deriv
  simp [relativeAction, hshift]

/-- First variation for independent compactly supported perturbations of the two
fields. The coefficients are the Euler–Lagrange expressions for `q` and `v`. -/
theorem hasDerivAt_relativeAction (q v h k : ℝ → ℝ)
    (hq : ContDiff ℝ 2 q) (hv : ContDiff ℝ 1 v)
    (hh : ContDiff ℝ 1 h) (hk : Continuous k)
    (hhc : HasCompactSupport h) (hkc : HasCompactSupport k) :
    HasDerivAt (relativeAction q v h k)
      (∫ t : ℝ, (-deriv (fun s => deriv q s - v s) t) * h t +
        (-(deriv q t - v t)) * k t) 0 := by
  let w (t : ℝ) := deriv q t - v t
  let z (t : ℝ) := deriv h t - k t
  have hw : ContDiff ℝ 1 w := (hq.deriv' (n := 1)).sub hv
  have hz : Continuous z := (hh.continuous_deriv le_rfl).sub hk
  have hzc : HasCompactSupport z := hhc.deriv.sub hkc
  have hwz : Integrable (fun t => w t * z t) :=
    (hw.continuous.mul hz).integrable_of_hasCompactSupport hzc.mul_left
  have hzz : Integrable (fun t => z t ^ 2 / 2) := by
    apply ((hz.pow 2).div_const 2).integrable_of_hasCompactSupport
    simp only [pow_two, div_eq_mul_inv]
    exact (hzc.mul_left (f := z)).mul_right
  have hshift (ε t : ℝ) : deriv (fun s => q s + ε * h s) t =
      deriv q t + ε * deriv h t :=
    (((hq.differentiable (by norm_num) t).hasDerivAt).add
      ((hh.differentiable one_ne_zero t).hasDerivAt.const_mul ε)).deriv
  have hpoly : relativeAction q v h k = fun ε =>
      ε * (∫ t : ℝ, w t * z t) + ε ^ 2 * (∫ t : ℝ, z t ^ 2 / 2) := by
    funext ε
    calc
      _ = ∫ t : ℝ, ε * (w t * z t) + ε ^ 2 * (z t ^ 2 / 2) := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun t => by
          simp only [hshift, w, z]
          ring
      _ = _ := by
        rw [integral_add (hwz.const_mul _) (hzz.const_mul _), integral_const_mul,
          integral_const_mul]
  have hw'h : Integrable (deriv w * h) :=
    ((hw.continuous_deriv le_rfl).mul hh.continuous).integrable_of_hasCompactSupport hhc.mul_left
  have hwh : Integrable (w * h) :=
    (hw.continuous.mul hh.continuous).integrable_of_hasCompactSupport hhc.mul_left
  have hwh' : Integrable (w * deriv h) :=
    (hw.continuous.mul (hh.continuous_deriv le_rfl)).integrable_of_hasCompactSupport
      hhc.deriv.mul_left
  have hwk : Integrable (fun t => w t * k t) :=
    (hw.continuous.mul hk).integrable_of_hasCompactSupport hkc.mul_left
  have hibp := integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun t _ => (hw.differentiable one_ne_zero t).hasDerivAt)
    (fun t _ => (hh.differentiable one_ne_zero t).hasDerivAt) hwh' hw'h hwh
  have hcoeff : (∫ t : ℝ, w t * z t) =
      ∫ t : ℝ, (-deriv w t) * h t + (-w t) * k t := by
    have hsplit : (fun t => w t * z t) = fun t => w t * deriv h t - w t * k t := by
      funext t
      exact mul_sub _ _ _
    have hw'hneg : Integrable (fun t => -(deriv w t * h t)) := hw'h.neg
    have hwkneg : Integrable (fun t => -(w t * k t)) := hwk.neg
    rw [hsplit]
    calc
      _ = (∫ t : ℝ, w t * deriv h t) - ∫ t : ℝ, w t * k t := integral_sub hwh' hwk
      _ = _ := by
        rw [hibp]
        simp only [neg_mul]
        rw [integral_add hw'hneg hwkneg, integral_neg, integral_neg, sub_eq_add_neg]
  change HasDerivAt (relativeAction q v h k)
    (∫ t : ℝ, (-deriv w t) * h t + (-w t) * k t) 0
  rw [← hcoeff, hpoly]
  simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (∫ t : ℝ, w t * z t)).fun_add
    (((hasDerivAt_id (0 : ℝ)).pow 2).mul_const (∫ t : ℝ, z t ^ 2 / 2)))

/-- The off-shell Noether identity for the two-field action with density
`(q' - v)^2 / 2`, obtained from its finite gauge symmetry. -/
theorem gauge_noether_identity (q v : ℝ → ℝ)
    (hq : ContDiff ℝ 2 q) (hv : ContDiff ℝ 1 v) :
    ∀ t, -deriv (fun s => deriv q s - v s) t =
      deriv (fun s => -(deriv q s - v s)) t := by
  have hw : ContDiff ℝ 1 (fun t => deriv q t - v t) :=
    (hq.deriv' (n := 1)).sub hv
  apply (vanishing_first_variation_iff _ _
    (hw.continuous_deriv le_rfl).neg hw.neg).mp
  intro f hf hfc
  have hf₁ : ContDiff ℝ 1 f := hf.of_le (by simp)
  have hvariation := hasDerivAt_relativeAction q v f (deriv f) hq hv hf₁
    (hf₁.continuous_deriv le_rfl) hfc hfc.deriv
  have hinvariant : relativeAction q v f (deriv f) = fun _ => 0 :=
    funext (relativeAction_gauge_invariant q v f (hq.differentiable (by norm_num))
      (hf₁.differentiable one_ne_zero))
  rw [hinvariant] at hvariation
  exact hvariation.unique (hasDerivAt_const 0 0)

end LeanSolid.NoetherPrototype

#print axioms LeanSolid.NoetherPrototype.first_order_noether_identity
#print axioms LeanSolid.NoetherPrototype.gauge_noether_identity
