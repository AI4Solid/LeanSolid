module

public import LeanSolid.Constitutive.Hyperelasticity.Ericksen.Spatial.Representation.Finite.Flat
import LeanSolid.Constitutive.Hyperelasticity.Ericksen.Calculus
import LeanSolid.Math.Calculus.Theorems
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Division by the transverse coordinate with one derivative of loss -/

@[expose] public section

noncomputable section
namespace LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial.Representation.Finite

open LeanSolid.Math LeanSolid.ContinuumMechanics
open LeanSolid.ContinuumMechanics.Hyperelasticity
open scoped ContDiff Matrix.Norms.Operator Topology
open Filter
open MeasureTheory
variable {f g : V → ℝ} {n : ℕ}

/-- Smooth quotient of f by its last coordinate, given by Hadamard's integral formula. -/
def strip (f : V → ℝ) (v : V) : ℝ :=
  ∫ t in (0 : ℝ)..1, partialDeriv f 2 (stretch t v)

theorem strip_regular (hf : ContDiff ℝ ((n+1 : ℕ) : ℕ∞ω) f) :
    ContDiff ℝ n (strip f) := by
  have hd : ContDiff ℝ ((n : ℕ∞) : ℕ∞ω) (partialDeriv f 2) :=
    contDiff_partial hf (by norm_cast) 2
  have hs : ContDiff ℝ ((n : ℕ∞) : ℕ∞ω) (fun p : V × ℝ => stretch p.2 p.1) := by
    change ContDiff ℝ _ (fun p : V × ℝ => (![p.1 0, p.1 1, p.2 * p.1 2] : V))
    apply contDiff_pi.mpr
    intro i
    fin_cases i <;> simp <;> fun_prop
  exact_mod_cast (hd.comp hs).parametric_intervalIntegral (a := 0) (b := 1) (μ := volume)

theorem strip_identity (hf : ContDiff ℝ 1 f) (hz : ∀ v : V, v 2 = 0 → f v = 0) (v : V) :
    f v = v 2 * strip f v := by
  have hc : Continuous (partialDeriv f 2) :=
    (contDiff_partial hf (k := 0) (by simp) 2).continuous
  have h (t : ℝ) : HasDerivAt (fun a => f (stretch a v))
      (v 2 * partialDeriv f 2 (stretch t v)) t := by
    have ht := ((hf.differentiable one_ne_zero (stretch t v)).hasFDerivAt.comp_hasDerivAt
      t (stretch_path v t))
    rw [map_smul, smul_eq_mul] at ht
    exact ht
  have hu : Continuous (fun t => stretch t v) :=
    continuous_iff_continuousAt.mpr fun t => (stretch_path v t).continuousAt
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1) (fun t _ => h t)
    (continuous_const.mul (hc.comp hu) |>.intervalIntegrable _ _)
  have hv : stretch 1 v = v := by
    change ![v 0, v 1, 1 * v 2] = v
    funext i
    fin_cases i <;> simp
  rw [intervalIntegral.integral_const_mul, hv, hz _ (show stretch 0 v 2 = 0 from zero_mul _),
    sub_zero] at hi
  exact hi.symm

theorem Flat.quot_cont (h : Flat (n+1) f) :
    Continuous (fun v => f v / v 2) := by
  have he : (fun v => f v / v 2) = strip f := by
    funext v
    by_cases hv : v 2 = 0
    · have hz (t : ℝ) : partialDeriv f 2 (stretch t v) = 0 :=
        (h.partial 2).vanish (show t * v 2 = 0 by rw [hv, mul_zero])
      simp [hv, strip, hz]
    rw [strip_identity (h.regular.of_le (by simp)) (fun _ hy => h.vanish hy) v,
      mul_div_cancel_left₀ _ hv]
  rw [he]
  exact (strip_regular h.regular).continuous

theorem diff_quot {v : V} (hf : DifferentiableAt ℝ f v) (hg : DifferentiableAt ℝ g v)
    (hv : g v ≠ 0) : DifferentiableAt ℝ (fun w => f w / g w) v := by
  simp only [div_eq_mul_inv]
  exact hf.mul (hg.inv hv)

theorem quotient_partial {v : V} (hf : DifferentiableAt ℝ f v)
    (hg : DifferentiableAt ℝ g v) (hv : g v ≠ 0) (i : Fin 3) :
    partialDeriv (fun w => f w / g w) i v =
      (partialDeriv f i v - partialDeriv g i v * (f v / g v)) / g v := by
  have he : (fun w => g w * (f w / g w)) =ᶠ[𝓝 v] f := by
    filter_upwards [hg.continuousAt.eventually_ne hv] with w hw using mul_div_cancel₀ _ hw
  have h : partialDeriv (fun w => g w * (f w / g w)) i v = partialDeriv f i v := by
    rw [partialDeriv, he.fderiv_eq]
    rfl
  rw [partial_mul_at hg (diff_quot hf hg hv)] at h
  apply (eq_div_iff hv).mpr
  linarith

theorem partial_integral {F : V → ℝ → ℝ} (h : ContDiff ℝ 1 F.uncurry)
    (i : Fin 3) (v : V) :
    partialDeriv (fun w => ∫ t in (0 : ℝ)..1, F w t) i v =
      ∫ t in (0 : ℝ)..1, partialDeriv (fun w => F w t) i v := by
  let G (t : ℝ) (w : V) := F w t
  have hg : ContDiff ℝ 1 G.uncurry := h.comp (show ContDiff ℝ 1 (fun p : ℝ × V =>
    (p.2, p.1)) by fun_prop)
  have hc := (hg.fderiv (n := 0) (contDiff_const (c := v)) (by simp)).continuous
  have hd := intervalIntegral.hasFDerivAt_integral_of_contDiffOn
    (μ := volume) (a := 0) (b := 1) (f := F) (Filter.univ_mem (f := 𝓝 v)) h.contDiffOn
  rw [partialDeriv, hd.fderiv, ContinuousLinearMap.intervalIntegral_apply
    (hc.intervalIntegrable 0 1)]
  rfl

/-- Weighted average of f along the segment that shrinks the last coordinate to zero. -/
def average (a : ℝ → ℝ) (f : V → ℝ) (v : V) := ∫ t in (0 : ℝ)..1, a t * f (stretch t v)

theorem weighted_regular {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hf : ContDiff ℝ n f) :
    ContDiff ℝ n (Function.uncurry (fun v t => a t * f (stretch t v))) := by
  have hs : ContDiff ℝ n (fun p : V × ℝ => stretch p.2 p.1) := by
    change ContDiff ℝ _ (fun p : V × ℝ => (![p.1 0, p.1 1, p.2 * p.1 2] : V))
    apply contDiff_pi.mpr
    intro i
    fin_cases i <;> simp <;> fun_prop
  exact ((ha.of_le (by simp)).comp contDiff_snd).mul (hf.comp hs)

theorem Flat.average {a : ℝ → ℝ} (h : Flat n f) (ha : ContDiff ℝ ∞ a) :
    Flat n (average a f) := by
  induction n generalizing a f with
  | zero =>
    have hr := weighted_regular ha h.regular
    rw [Nat.cast_zero] at hr
    refine ⟨hr.parametric_intervalIntegral, fun v hv => ?_⟩
    have he (t : ℝ) := h.vanish (v := stretch t v) (show t * v 2 = 0 by rw [hv, mul_zero])
    simp [average, he]
  | succ n ih =>
    have hr := weighted_regular ha h.regular
    have hh : ContDiff ℝ (((n+1 : ℕ) : ℕ∞) : ℕ∞ω) (Function.uncurry
        (fun v t => a t * f (stretch t v))) := by exact_mod_cast hr
    refine ⟨?_, fun v hv => ?_, fun i => ?_⟩
    · exact_mod_cast hh.parametric_intervalIntegral (a := 0) (b := 1) (μ := volume)
    · have he (t : ℝ) := h.vanish (v := stretch t v) (show t * v 2 = 0 by rw [hv, mul_zero])
      simp [average, he]
    · have hd := h.regular.differentiable (by simp)
      have he : partialDeriv (average a f) i =
          average (fun t => a t * factor t i) (partialDeriv f i) := by
        funext v
        unfold average
        rw [partial_integral (hr.of_le (by simp))]
        have he' (t : ℝ) := partial_const_mul (a t) (hd.comp (stretch t).differentiable) i
        simp only [Function.comp_def] at he'
        simp only [he', show ∀ t, partialDeriv (fun w => f (stretch t w)) i v = _ from
          fun t => stretch_partial hd t i v,
          mul_assoc]
      rw [he]
      apply ih (h.partial i)
      by_cases hi : i = 2 <;> simp [factor, hi] <;> fun_prop

theorem Flat.quot (h : Flat (n+1) f) : Flat n (fun v => f v / v 2) := by
  have he : (fun v => f v / v 2) = Finite.average (fun _ => 1) (partialDeriv f 2) := by
    funext v
    by_cases hv : v 2 = 0
    · have hz (t : ℝ) : partialDeriv f 2 (stretch t v) = 0 :=
        (h.partial 2).vanish (show t * v 2 = 0 by rw [hv, mul_zero])
      simp [hv, Finite.average, hz]
    rw [strip_identity (h.regular.of_le (by simp)) (fun _ hy => h.vanish hy) v,
      mul_div_cancel_left₀ _ hv]
    simp [Finite.average, strip]
  rw [he]
  exact (h.partial 2).average contDiff_const

end LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial.Representation.Finite
