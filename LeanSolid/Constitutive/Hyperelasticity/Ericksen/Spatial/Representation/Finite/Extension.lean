module

public import LeanSolid.Constitutive.Hyperelasticity.Ericksen.Spatial.Representation.Finite.Square
public import Mathlib.LinearAlgebra.Lagrange
import LeanSolid.Math.Calculus.Theorems
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Polynomial extrapolation across the square coordinate -/

@[expose] public section

noncomputable section
namespace LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial.Representation.Finite

open LeanSolid.Math LeanSolid.ContinuumMechanics
open LeanSolid.ContinuumMechanics.Hyperelasticity
open scoped ContDiff Matrix.Norms.Operator Topology
open Filter
variable {N k : ℕ} {b : Fin N → ℝ} {f : V → ℝ}

/-- The negative reflection nodes `-(i + 1)`. -/
def node (i : Fin N) : ℝ := -((i.val : ℝ) + 1)

theorem node_neg (i : Fin N) : node i < 0 := by
  unfold node
  linarith [Nat.cast_nonneg (α := ℝ) i.val]

/-- Lagrange weights that extrapolate polynomials from the nodes to one. -/
def weights (N : ℕ) (i : Fin N) :=
  (Lagrange.basis Finset.univ node i).eval (1 : ℝ)

theorem weights_poly (P : Polynomial ℝ) (hP : P.degree < N) :
    ∑ i : Fin N, weights N i * P.eval (node i) = P.eval 1 := by
  have h : Function.Injective (node : Fin N → ℝ) := by
    intro i j h
    simp only [node, neg_inj, add_left_inj, Nat.cast_inj] at h
    exact Fin.ext h
  have he := Lagrange.eq_interpolate h.injOn (s := Finset.univ) (f := P)
    (by simpa using hP)
  have hh := congrArg (Polynomial.eval (1 : ℝ)) he
  simpa [Lagrange.interpolate_apply, Polynomial.eval_finsetSum, weights, mul_comm] using hh.symm

/-- The weights reproduce every monomial up to degree k at one. -/
def Moments (k : ℕ) (b : Fin N → ℝ) : Prop :=
  ∀ j ≤ k, ∑ i, b i * node i ^ j = 1

theorem weights_moments (hk : k < N) : Moments k (weights N) := by
  intro j hj
  simpa using weights_poly (N := N) (Polynomial.X ^ j) (by
    rw [Polynomial.degree_X_pow]
    exact_mod_cast hj.trans_lt hk)

/-- Weights after differentiation along axis i, with a factor of the node for the last axis. -/
def shift (b : Fin N → ℝ) (i : Fin 3) (j : Fin N) := b j * factor (node j) i

theorem Moments.shifted (h : Moments (k + 1) b) (i : Fin 3) :
    Moments k (shift b i) := by
  intro a ha
  by_cases hi : i = 2
  · simp only [shift, factor, hi, ↓reduceIte, mul_assoc]
    simpa only [pow_succ'] using h (a + 1) (by omega)
  · simpa [shift, factor, hi] using h a (by omega)

/-- Extension of an even function of the last coordinate to negative values of its square by
weighted reflection. -/
def extendSq (b : Fin N → ℝ) (f : V → ℝ) (v : V) :=
  if 0 ≤ v 2 then f (rootAt 1 v) else ∑ i, b i * f (rootAt (node i) v)

theorem extendSq_continuous (hb : Moments k b) (hf : Continuous f) :
    Continuous (extendSq b f) := by
  have hr (c : ℝ) : Continuous (rootAt c) := by
    unfold rootAt
    apply continuous_pi
    intro i
    fin_cases i <;> simp <;> fun_prop
  have h : Continuous (fun v => ∑ i, b i * f (rootAt (node i) v)) :=
    continuous_finsetSum _ fun i _ => continuous_const.mul (hf.comp (hr _))
  apply (hf.comp (hr 1)).if_le h continuous_const (continuous_apply 2)
  intro v hv
  have he : ∑ i, b i = 1 := by simpa using hb 0 (Nat.zero_le _)
  simp only [Function.comp_apply, rootAt, ← hv, mul_zero, ← Finset.sum_mul, he, one_mul]

theorem extendSq_deriv_off (he : SymLast f) (hf : ContDiff ℝ 2 f)
    (b : Fin N → ℝ) {v : V} (hv : v 2 ≠ 0) :
    HasFDerivAt (extendSq b f)
      (covector fun i => extendSq (shift b i) (descend f i) v) v := by
  have hd (c : ℝ) (hc : 0 < c * v 2) : DifferentiableAt ℝ (f ∘ rootAt c) v :=
    (hf.differentiable (by norm_num) _).comp v (rootAt_deriv hc).differentiableAt
  rcases lt_or_gt_of_ne hv with h | h
  · have hp (j : Fin N) := mul_pos_of_neg_of_neg (node_neg j) h
    have hterm (j : Fin N) := (hd _ (hp j)).const_mul (b j)
    have ht : (extendSq b f) =ᶠ[𝓝 v] (fun u => ∑ j, b j * (f ∘ rootAt (node j)) u) := by
      filter_upwards [(continuous_apply 2).continuousAt.eventually (gt_mem_nhds h)] with u hu
      simp [extendSq, not_le.mpr (show u 2 < 0 from hu)]
    refine (partials_deriv (DifferentiableAt.fun_sum (fun j _ => hterm j)) ?_).congr_of_eventuallyEq ht
    intro i
    rw [partial_sum_at hterm]
    simp only [extendSq, not_le.mpr h, ↓reduceIte]
    apply Finset.sum_congr rfl
    intro j _
    rw [partial_const_mul_at _ (hd _ (hp j)), he.rootAt_partial hf (hp j), shift, mul_assoc]
  · have hp : 0 < (1 : ℝ) * v 2 := by simpa
    have ht : extendSq b f =ᶠ[𝓝 v] f ∘ rootAt 1 := by
      filter_upwards [(continuous_apply 2).continuousAt.eventually (lt_mem_nhds h)] with u hu
      simp [extendSq, (show 0 < u 2 from hu).le]
    refine (partials_deriv (hd 1 hp) ?_).congr_of_eventuallyEq ht
    intro i
    rw [he.rootAt_partial hf hp]
    simp [extendSq, h.le, factor]

theorem extendSq_regular (he : SymLast f) (hb : Moments k b)
    (hf : ContDiff ℝ ((2 * k : ℕ) : ℕ∞ω) f) : ContDiff ℝ k (extendSq b f) := by
  induction k generalizing b f with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    exact extendSq_continuous hb hf.continuous
  | succ k ih =>
    have hf2 : ContDiff ℝ 2 f := hf.of_le (by norm_cast; omega)
    have hfn : ContDiff ℝ ((2 * k + 2 : ℕ) : ℕ∞ω) f := by rwa [Nat.mul_succ] at hf
    let d (v : V) := covector fun i => extendSq (shift b i) (descend f i) v
    have hd : ContDiff ℝ k d := covector_regular
      (g := fun i => extendSq (shift b i) (descend f i))
      (fun i => ih (he.descend_even hf2 i) (hb.shifted i) (descend_regular hfn i))
    have hh := across_plane 2 (extendSq_continuous hb hf.continuous) hd.continuous
      (fun v hv => extendSq_deriv_off he hf2 b hv)
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    refine ⟨fun v => (hh v).differentiableAt, by simp, ?_⟩
    rwa [show fderiv ℝ (extendSq b f) = d from funext fun v => (hh v).fderiv]

theorem extendSq_value (he : SymLast f) (b : Fin N → ℝ) (m x t : ℝ) :
    extendSq b f ![m, x, t ^ 2] = f ![m, x, t] := by
  simp [extendSq, rootAt, sq_nonneg, Real.sqrt_sq_eq_abs]
  rcases le_total 0 t with h | h
  · rw [abs_of_nonneg h]
  rw [abs_of_nonpos h]
  have hh := congrFun (show f ∘ stretch (-1) = f from he) ![m, x, t]
  change f ![m, x, -1 * t] = _ at hh
  simpa using hh

theorem even_square_factor {k : ℕ} {g : V → ℝ}
    (hg : ContDiff ℝ ((2 * k : ℕ) : ℕ∞ω) g)
    (he : ∀ m x t : ℝ, g ![m, x, -t] = g ![m, x, t]) :
    ∃ H : V → ℝ, ContDiff ℝ k H ∧
      ∀ m x t : ℝ, g ![m, x, t] = H ![m, x, t ^ 2] := by
  have h : SymLast g := by
    funext u
    change g ![u 0, u 1, -1 * u 2] = g u
    rw [neg_one_mul, he]
    congr 1
    funext i
    fin_cases i <;> rfl
  exact ⟨_, extendSq_regular h (weights_moments (Nat.lt_succ_self k)) hg,
    fun m x t => (extendSq_value h _ m x t).symm⟩

end LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial.Representation.Finite
