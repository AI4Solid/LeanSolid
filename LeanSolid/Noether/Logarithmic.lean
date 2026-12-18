module

public import LeanSolid.Noether.Covariance
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Noether's final example. The Jacobian is positive. All statements
about the quotient density are made on the nonzero slope-difference locus. -/
@[expose] public section
noncomputable section
open Real MeasureTheory Set
namespace LeanSolid.Noether

theorem log_cocycle (u : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    u + log a + log b = u + log (b*a) := by
  rw [Real.log_mul hb.ne' ha.ne']
  ring

theorem log_generator (u q : ℝ) :
    HasDerivAt (fun t : ℝ => u + log (1 + t*q)) q 0 := by
  have h := ((hasDerivAt_id' (0:ℝ)).mul_const q).const_add 1
  simpa using (h.log (by simp)).const_add u

/-- First-order density per unit coordinate length for two scalar
fields u,v with slopes a,b. The quotient model uses a ≠ b. -/
def logDensity (Φ : ℝ → ℝ → ℝ) (u v a b : ℝ) :=
  (a-b) * Φ (u-v) (exp (-u)/(a-b))

theorem log_density_invariant (Φ : ℝ → ℝ → ℝ) (u v a b k : ℝ)
    {j : ℝ} (hj : 0 < j) :
    j * logDensity Φ (u + log j) (v + log j) ((a+k)/j) ((b+k)/j) =
      logDensity Φ u v a b := by
  have he : exp (-(u + log j)) = exp (-u) / j := by
    rw [neg_add_rev,add_comm,Real.exp_add,Real.exp_neg (log j),Real.exp_log hj,div_eq_mul_inv]
  unfold logDensity
  rw [he,add_sub_add_right_eq_sub,← sub_div,add_sub_add_right_eq_sub,
    div_div_div_cancel_right₀ hj.ne',← mul_assoc,mul_div_cancel₀ _ hj.ne']

/-- Normalization by a positive first derivative and a free logarithmic
derivative gives the general first-order density away from equal slopes. -/
theorem log_density_classification (F : ℝ → ℝ → ℝ → ℝ → ℝ)
    (h : ∀ u v a b k j : ℝ, a ≠ b → 0 < j →
      j * F (u + log j) (v + log j) ((a+k)/j) ((b+k)/j) = F u v a b) :
    ∃ Φ, ∀ u v a b : ℝ, a ≠ b → F u v a b = logDensity Φ u v a b := by
  refine ⟨fun z r => r * F 0 (-z) r⁻¹ 0,fun u v a b hab => ?_⟩
  have hn := sub_ne_zero.mpr hab
  have hh := h u v a b (-b) (exp (-u)) hab (exp_pos _)
  rw [log_exp,add_neg_cancel,add_neg_cancel,zero_div] at hh
  rw [← hh]
  dsimp only [logDensity]
  rw [inv_div,neg_sub,sub_eq_add_neg v u,← mul_assoc,mul_div_cancel₀ _ hn]
  rfl

theorem log_density_example (u v a b : ℝ) (h : a ≠ b) :
    logDensity (fun _ r => r^2) u v a b = exp (-2*u)/(a-b) := by
  have hn := sub_ne_zero.mpr h
  unfold logDensity
  rw [show -2*u = -u + -u by ring,exp_add]
  field_simp

/-- Differentiation of the transformed graph supplies the two velocity
slots, including the same logarithmic derivative in both. -/
theorem log_slope {u U y : ℝ → ℝ} {x : ℝ}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ U (y x))
    (hy : DifferentiableAt ℝ y x) (hj : 0 < deriv y x)
    (hk : DifferentiableAt ℝ (deriv y) x)
    (h : ∀ t, U (y t) = u t + log (deriv y t)) :
    deriv U (y x) = (deriv u x + deriv (deriv y) x / deriv y x) / deriv y x := by
  have hd := hv.hasDerivAt.comp x hy.hasDerivAt
  rw [show U ∘ y = fun t => u t + log (deriv y t) from funext h] at hd
  exact (eq_div_iff hj.ne').mpr (hd.unique (hu.hasDerivAt.add (hk.hasDerivAt.log hj.ne')))

theorem log_action (Φ : ℝ → ℝ → ℝ) {u v U V y : ℝ → ℝ} {K : Set ℝ}
    (hm : MeasurableSet K) (hi : InjOn y K)
    (hu : Differentiable ℝ u) (hv : Differentiable ℝ v)
    (hU : Differentiable ℝ U) (hV : Differentiable ℝ V)
    (hy : Differentiable ℝ y) (hj : ∀ x ∈ K, 0 < deriv y x)
    (hk : Differentiable ℝ (deriv y))
    (h₁ : ∀ t, U (y t) = u t + log (deriv y t))
    (h₂ : ∀ t, V (y t) = v t + log (deriv y t)) :
    (∫ t in y '' K, logDensity Φ (U t) (V t) (deriv U t) (deriv V t)) =
      ∫ x in K, logDensity Φ (u x) (v x) (deriv u x) (deriv v x) := by
  rw [integral_image_eq_integral_abs_deriv_smul hm
    (fun x _ => (hy x).hasDerivAt.hasDerivWithinAt) hi]
  apply setIntegral_congr_fun hm
  intro x hx
  dsimp only
  rw [abs_of_pos (hj x hx),smul_eq_mul,h₁,h₂,
    log_slope (hu x) (hU _) (hy x) (hj x hx) (hk x) h₁,
    log_slope (hv x) (hV _) (hy x) (hj x hx) (hk x) h₂]
  exact log_density_invariant _ _ _ _ _ _ (hj x hx)

/-- For the quotient example the momenta are -P and P. The Euler
expressions are -2L + P' and -P'. The energy current for the negative
translation characteristic is their sum, modulo a constant. -/
theorem log_energy {u v : ℝ → ℝ} {x : ℝ}
    (hu : DifferentiableAt ℝ u x)
    (hd : DifferentiableAt ℝ (fun t => deriv u t - deriv v t) x)
    (hn : deriv u x ≠ deriv v x) (c : ℝ) :
    let D := fun t => deriv u t - deriv v t
    let L := fun t => exp (-2*u t) / D t
    let P := fun t => exp (-2*u t) / (D t)^2
    let E₁ := fun t => -2*L t + deriv P t
    let E₂ := fun t => -deriv P t
    E₁ x * deriv u x + E₂ x * deriv v x +
      deriv (fun t => E₁ t + E₂ t + c) x = 0 := by
  intro D L P E₁ E₂
  have hz : D x ≠ 0 := sub_ne_zero.mpr hn
  have he := (hu.hasDerivAt.const_mul (-2:ℝ)).exp
  have hD : DifferentiableAt ℝ D x := hd
  have hL := he.div hD.hasDerivAt hz
  have hP := he.div (hD.hasDerivAt.pow 2) (pow_ne_zero 2 hz)
  have eq : (fun t => E₁ t + E₂ t + c) = fun t => -2*L t + c := by
    funext t; simp [E₁,E₂]
  change HasDerivAt L _ x at hL
  change HasDerivAt P _ x at hP
  rw [eq,((hL.const_mul (-2:ℝ)).add_const c).deriv]
  unfold E₁ E₂ L
  rw [hP.deriv]
  simp only [Pi.pow_apply,Nat.cast_ofNat, Nat.reduceSub, pow_one]
  rw [show deriv u x = D x + deriv v x by simp [D]]
  field_simp
  ring

/-- The four partial derivatives producing the Euler expressions used
in log_energy, in the order u, v, u', v'. -/
theorem log_density_derivatives (u v a b : ℝ) (h : a ≠ b) :
    let L := fun u _v a b : ℝ => exp (-2*u)/(a-b)
    let P := exp (-2*u)/(a-b)^2
    HasDerivAt (fun t => L t v a b) (-2 * L u v a b) u ∧
    HasDerivAt (fun t => L u t a b) 0 v ∧
    HasDerivAt (fun t => L u v t b) (-P) a ∧
    HasDerivAt (fun t => L u v a t) P b := by
  intro L P
  have hn := sub_ne_zero.mpr h
  refine ⟨?_,hasDerivAt_const _ _,?_,?_⟩
  · apply ((((hasDerivAt_id' u).const_mul (-2:ℝ)).exp).div_const (a-b)).congr_deriv
    unfold L
    ring
  · apply ((hasDerivAt_const a (exp (-2*u))).div
      ((hasDerivAt_id' a).sub_const b) hn).congr_deriv
    unfold P
    ring
  · apply ((hasDerivAt_const b (exp (-2*u))).div
      ((hasDerivAt_id' b).const_sub a) hn).congr_deriv
    unfold P
    ring

end LeanSolid.Noether
