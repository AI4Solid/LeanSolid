module

public import Mathlib.MeasureTheory.Integral.Prod
public import LeanSolid.Math.Calculus.EndpointTrace
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ContDiff.Deriv

public section
open MeasureTheory Set
namespace LeanSolid.Math

/-- Thin-layer bound with the boundary error retained. The constants are
independent of the slice and its thickness. -/
theorem strip_mass_bound {L : ℝ} (hL : 0 ≤ L) {u : ℝ → ℝ} (hu : ContDiff ℝ 1 u) :
    (∫ x in Ioc 0 L, u x ^ 2) ≤
      2 * L * u 0 ^ 2 + 4 * L ^ 2 * ∫ x in Ioc 0 L, deriv u x ^ 2 := by
  let F := fun x => u x ^ 2 + 2 * (x - L) * u x * deriv u x
  have hd (x : ℝ) : HasDerivAt (fun y => (y - L) * u y ^ 2) (F x) x := by
    convert ((hasDerivAt_id' x).sub_const L).mul
      (((hu.differentiable one_ne_zero x).hasDerivAt).pow 2) using 1
    change F x = 1 * u x ^ 2 + (x-L) * ((2 : ℝ) * u x ^ 1 * deriv u x)
    unfold F
    ring
  have hcu := hu.continuous
  have hcd := hu.continuous_deriv_one
  have hf : Continuous F := by unfold F; fun_prop
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => hd x) (hf.intervalIntegrable 0 L)
  rw [intervalIntegral.integral_of_le hL] at he
  simp only [sub_self, zero_mul, zero_sub, neg_mul, neg_neg] at he
  have int {g : ℝ → ℝ} (h : Continuous g) : IntegrableOn g (Ioc 0 L) :=
    (h.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  rw [mul_assoc 2 L, ← he, ← integral_const_mul, ← integral_const_mul,
    ← integral_add ((int hf).const_mul _) ((int (g := fun x => deriv u x ^ 2) (hcd.pow 2)).const_mul _)]
  apply integral_mono_ae (int (hcu.pow 2))
    (((int hf).const_mul _).add ((int (g := fun x => deriv u x ^ 2) (hcd.pow 2)).const_mul _))
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  simp only [F, Pi.add_apply, Pi.pow_apply]
  nlinarith only [sq_nonneg (u x + 2 * (x - L) * deriv u x),
    mul_nonneg (mul_nonneg hx.1.le (sub_nonneg.mpr hx.2)) (sq_nonneg (deriv u x)),
    sq_nonneg (x * deriv u x)]

/-- Integrate over the base of a chart, with no regularity in the transverse
variable beyond the integrability needed for Fubini. -/
theorem strip_mass_prod {X : Type*} [MeasurableSpace X] {ν : Measure X} [SFinite ν]
    {L : ℝ} (hL : 0 ≤ L) (u : X → ℝ → ℝ) (hu : ∀ y, ContDiff ℝ 1 (u y))
    (h0 : Integrable (fun y => u y 0 ^ 2) ν)
    (hi : Integrable (fun p : X × ℝ => u p.1 p.2 ^ 2) (ν.prod (volume.restrict (Ioc 0 L))))
    (hd : Integrable (fun p : X × ℝ => deriv (u p.1) p.2 ^ 2)
      (ν.prod (volume.restrict (Ioc 0 L)))) :
    (∫ p : X × ℝ, u p.1 p.2 ^ 2 ∂ν.prod (volume.restrict (Ioc 0 L))) ≤
      2 * L * (∫ y, u y 0 ^ 2 ∂ν) +
      4 * L ^ 2 * ∫ p : X × ℝ, deriv (u p.1) p.2 ^ 2 ∂ν.prod (volume.restrict (Ioc 0 L)) := by
  rw [integral_prod _ hi, integral_prod _ hd, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (h0.const_mul _) (hd.integral_prod_left.const_mul _)]
  apply integral_mono hi.integral_prod_left
    ((h0.const_mul _).add (hd.integral_prod_left.const_mul _))
  exact fun y => strip_mass_bound hL (hu y)

end LeanSolid.Math
