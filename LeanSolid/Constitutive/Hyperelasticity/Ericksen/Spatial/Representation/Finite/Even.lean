module

public import LeanSolid.Constitutive.Hyperelasticity.Ericksen.Spatial.Representation.Finite.Obstruction
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import LeanSolid.Math.Calculus.Theorems
import Mathlib.Tactic.Module
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Descent through the square of the last coordinate -/

@[expose] public section

noncomputable section
namespace LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial.Representation.Finite

open LeanSolid.Math LeanSolid.ContinuumMechanics
open LeanSolid.ContinuumMechanics.Hyperelasticity
open scoped ContDiff Matrix.Norms.Operator Topology
open Filter
open MeasureTheory
variable {f : V → ℝ}

/-- Linear map that multiplies the last coordinate by c. -/
def stretch (c : ℝ) : V →L[ℝ] V :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u : V => ![u 0, u 1, c * u 2]
      map_add' := by
        intro u v
        funext i
        fin_cases i <;> simp [mul_add]
      map_smul' := by
        intro a v
        funext i
        fin_cases i <;> simp
        ring }

/-- Diagonal entry i of `stretch c`. -/
def factor (c : ℝ) (i : Fin 3) : ℝ := if i = 2 then c else 1

theorem stretch_basis (c : ℝ) (i : Fin 3) :
    stretch c (Pi.single i 1) = factor c i • (Pi.single i 1 : V) := by
  funext j
  change ![(Pi.single i 1 : V) 0, (Pi.single i 1 : V) 1, c * (Pi.single i 1 : V) 2] j = _
  fin_cases i <;> fin_cases j <;> norm_num [factor, Pi.single_apply]

theorem stretch_partial (hf : Differentiable ℝ f) (c : ℝ) (i : Fin 3) (v : V) :
    partialDeriv (f ∘ stretch c) i v = factor c i * partialDeriv f i (stretch c v) := by
  unfold partialDeriv
  rw [((hf (stretch c v)).hasFDerivAt.comp v (stretch c).hasFDerivAt).fderiv,
    ContinuousLinearMap.comp_apply, stretch_basis, map_smul, smul_eq_mul]

/-- Evenness in the last coordinate. -/
def SymLast (f : V → ℝ) : Prop := f ∘ stretch (-1) = f

theorem SymLast.partial (he : SymLast f) (hf : Differentiable ℝ f) (i : Fin 3) (v : V) :
    partialDeriv f i v = factor (-1) i * partialDeriv f i (stretch (-1) v) := by
  have h := stretch_partial hf (-1) i v
  rw [show f ∘ stretch (-1) = f from he] at h
  exact h

theorem SymLast.vanish (he : SymLast f) (hf : Differentiable ℝ f) (v : V) :
    partialDeriv f 2 (stretch 0 v) = 0 := by
  have h := he.partial hf 2 (stretch 0 v)
  have hc : stretch (-1) (stretch 0 v) = stretch 0 v := by
    change ![v 0, v 1, (-1 : ℝ) * (0 * v 2)] = ![v 0, v 1, 0 * v 2]
    simp
  rw [hc, show factor (-1) 2 = -1 by simp [factor]] at h
  linarith

theorem SymLast.second (he : SymLast f) (hf : Differentiable ℝ f)
    (hd : Differentiable ℝ (partialDeriv f 2)) :
    SymLast (partialDeriv (partialDeriv f 2) 2) := by
  have h : partialDeriv f 2 ∘ stretch (-1) = -partialDeriv f 2 := by
    funext v
    change partialDeriv f 2 (stretch (-1) v) = -partialDeriv f 2 v
    have hh := he.partial hf 2 v
    simp [factor] at hh
    linarith
  funext v
  have hh := stretch_partial hd (-1) 2 v
  rw [h] at hh
  change partialDeriv (fun x => -partialDeriv f 2 x) 2 v = _ at hh
  rw [partial_neg] at hh
  simpa [factor] using hh.symm

/-- Smooth even quotient of the last derivative, equal to the derivative in the squared last
coordinate. -/
def normal (f : V → ℝ) (v : V) : ℝ :=
  (∫ t in (0 : ℝ)..1, partialDeriv (partialDeriv f 2) 2 (stretch t v)) / 2

theorem normal_regular {n : ℕ} (hf : ContDiff ℝ ((n + 2 : ℕ) : ℕ∞ω) f) :
    ContDiff ℝ n (normal f) := by
  have hd : ContDiff ℝ ((n + 1 : ℕ) : ℕ∞ω) (partialDeriv f 2) :=
    contDiff_partial hf (by norm_cast) 2
  have hh : ContDiff ℝ ((n : ℕ∞) : ℕ∞ω) (partialDeriv (partialDeriv f 2) 2) :=
    contDiff_partial hd (by norm_cast) 2
  have hs : ContDiff ℝ ((n : ℕ∞) : ℕ∞ω) (fun p : V × ℝ => stretch p.2 p.1) := by
    change ContDiff ℝ _ (fun p : V × ℝ => (![p.1 0, p.1 1, p.2 * p.1 2] : V))
    apply contDiff_pi.mpr
    intro i
    fin_cases i <;> simp <;> fun_prop
  have hi := (hh.comp hs).parametric_intervalIntegral (a := 0) (b := 1) (μ := volume)
  exact_mod_cast (hi.div_const (2 : ℝ))

theorem SymLast.normal_even (he : SymLast f) (hf : Differentiable ℝ f)
    (hd : Differentiable ℝ (partialDeriv f 2)) : SymLast (normal f) := by
  funext v
  change normal f (stretch (-1) v) = normal f v
  have h (t : ℝ) : stretch t (stretch (-1) v) = stretch (-1) (stretch t v) := by
    change ![v 0, v 1, t * (-1 * v 2)] = ![v 0, v 1, -1 * (t * v 2)]
    simp
  have heq (t : ℝ) := congrFun (show partialDeriv (partialDeriv f 2) 2 ∘ stretch (-1) =
    partialDeriv (partialDeriv f 2) 2 from he.second hf hd) (stretch t v)
  simp only [Function.comp_apply] at heq
  simp only [normal, h, heq]

theorem stretch_path (v : V) (t : ℝ) :
    HasDerivAt (fun a => stretch a v) (v 2 • (Pi.single 2 1 : V)) t := by
  let e : V := v 2 • (Pi.single 2 1 : V)
  have h : (fun a => stretch a v) = (fun a : ℝ => stretch 0 v + a • e) := by
    funext a i
    change ![v 0, v 1, a * v 2] i = ![v 0, v 1, 0 * v 2] i + a • e i
    fin_cases i <;> norm_num [e, Pi.single_apply]
  rw [h]
  simpa only [one_smul] using (((hasDerivAt_id' t).smul_const e).const_add (stretch 0 v))

theorem SymLast.normal_identity (he : SymLast f) (hf : ContDiff ℝ 2 f) (v : V) :
    partialDeriv f 2 v = 2 * v 2 * normal f v := by
  have hd : ContDiff ℝ 1 (partialDeriv f 2) := contDiff_partial hf (by norm_num) 2
  have hc : Continuous (partialDeriv (partialDeriv f 2) 2) :=
    (contDiff_partial hd (k := 0) (by simp) 2).continuous
  have h (t : ℝ) : HasDerivAt (fun a => partialDeriv f 2 (stretch a v))
      (v 2 * partialDeriv (partialDeriv f 2) 2 (stretch t v)) t := by
    have ht := ((hd.differentiable one_ne_zero (stretch t v)).hasFDerivAt.comp_hasDerivAt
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
  rw [intervalIntegral.integral_const_mul, hv,
    he.vanish (hf.differentiable (by norm_num)) v, sub_zero] at hi
  unfold normal
  linarith

end LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial.Representation.Finite
