module

public import LeanSolid.Constitutive.Hyperelasticity.RivlinInverseStrain
public import LeanSolid.Constitutive.Hyperelasticity.RivlinPrincipal
import LeanSolid.Math.Calculus.Theorems
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Rivlin (1948), Part IV, §§4–5. Inverse metric form of the stress law
and the mixed-partial obstruction for Seth's proposed elastic response. -/

@[expose] public section
noncomputable section
namespace LeanSolid.ContinuumMechanics.Hyperelasticity
open LeanSolid.Math
open scoped Matrix Topology

theorem rivlin_adj_polynomial (B : Tensor 3) :
    B.trace • B - B * B = invariant₂ B • (1 : Tensor 3) - B.adjugate := by
  rw [← rivlin_trace_adjugate, Matrix.adjugate_fin_three]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

/-- Equations (4.4)–(4.6). At J = 1 the scalar part can be combined
with the arbitrary pressure. The library uses a negative multiplier. -/
theorem rivlin_inverse_stress {F : Tensor 3} {W : Vector 3 → ℝ}
    (hw : DifferentiableAt ℝ W (principalInvariants (rightCauchyGreen F)))
    (hj : jacobian F ≠ 0) (p : ℝ) :
    let B := leftCauchyGreen F
    let J := jacobian F
    let w := fun i => partialDeriv W i (principalInvariants (rightCauchyGreen F))
    rivlinStress W p F =
      (2 / J * w 0) • B - (2 * J * w 1) • B⁻¹ +
        (2 / J * (invariant₂ B * w 1 + J^2 * w 2) - p) • (1 : Tensor 3) := by
  have ha : (leftCauchyGreen F).adjugate = jacobian F ^ 2 • (leftCauchyGreen F)⁻¹ := by
    have h := rivlin_spatial_minors F hj
    rw [almansiStrain, smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul,
      sub_sub_cancel] at h
    rw [h, smul_smul, mul_inv_cancel₀ (pow_ne_zero 2 hj), one_smul]
  dsimp only
  rw [rivlin_spatial_law hw hj, rivlin_adj_polynomial, ha]
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  field_simp
  ring

/-- Seth's proposed Cauchy stress (5.1), with Euler–Almansi strain.
The constants have units of stress. -/
def sethStress (lam mu : ℝ) (F : Tensor 3) : Tensor 3 :=
  (lam * (almansiStrain F).trace) • (1 : Tensor 3) + (2 * mu) • almansiStrain F

theorem rivlin_seth_trace (F : Tensor 3) (hj : jacobian F ≠ 0) :
    let B := leftCauchyGreen F
    (almansiStrain F).trace = (3 - invariant₂ B / invariant₃ B) / 2 := by
  have hd : (leftCauchyGreen F).det ≠ 0 := by
    rw [leftCauchyGreen, Matrix.det_mul, Matrix.det_transpose]
    exact mul_ne_zero hj hj
  have ht : (leftCauchyGreen F)⁻¹.trace =
      invariant₂ (leftCauchyGreen F) / invariant₃ (leftCauchyGreen F) :=
    congrFun (rivlin_reciprocal_invariants _ hd) 0
  rw [almansiStrain, Matrix.trace_smul, Matrix.trace_sub, ht]
  simp
  ring


/-- Coefficients of B, minus B inverse, and the spatial identity.
Injectivity means that the three tensor coefficients can be compared separately. -/
def spatialCombination (B : Tensor 3) (c : Vector 3) : Tensor 3 :=
  c 0 • B - c 1 • B⁻¹ + c 2 • (1 : Tensor 3)

theorem seth_combination (lam mu : ℝ) (F : Tensor 3) (hj : jacobian F ≠ 0) :
    let B := leftCauchyGreen F
    sethStress lam mu F = spatialCombination B
      ![0, mu, lam * ((3 - invariant₂ B / invariant₃ B) / 2) + mu] := by
  dsimp only
  rw [sethStress, rivlin_seth_trace F hj, almansiStrain, spatialCombination]
  ext i j
  by_cases h : i = j <;> simp [h]
  <;> ring

/-- The necessary I₂ derivative from (5.6). -/
def sethSecond (mu : ℝ) (v : Vector 3) : ℝ :=
  mu / (2 * Real.sqrt (v 2))

/-- The necessary I₃ derivative from (5.6). -/
def sethThird (lam mu : ℝ) (v : Vector 3) : ℝ :=
  (-(lam / 2 + mu) * (v 1 / v 2) + (3 * lam / 2 + mu)) / (2 * Real.sqrt (v 2))

theorem seth_required_derivatives {W : Vector 3 → ℝ} {F : Tensor 3} {lam mu : ℝ}
    (hw : DifferentiableAt ℝ W (principalInvariants (rightCauchyGreen F)))
    (hj : 0 < jacobian F) (hi : Function.Injective (spatialCombination (leftCauchyGreen F)))
    (he : rivlinStress W 0 F = sethStress lam mu F) :
    let v := principalInvariants (rightCauchyGreen F)
    partialDeriv W 0 v = 0 ∧ partialDeriv W 1 v = sethSecond mu v ∧
      partialDeriv W 2 v = sethThird lam mu v := by
  let v := principalInvariants (rightCauchyGreen F)
  let B := leftCauchyGreen F
  let J := jacobian F
  let w := fun i => partialDeriv W i v
  have h2 : invariant₂ B = v 1 := congrFun (rivlin_left_right_invariants F) 1
  have h3 : invariant₃ B = v 2 := congrFun (rivlin_left_right_invariants F) 2
  have hJ : v 2 = J^2 := invariant₃_rightCauchyGreen F
  have hc : (![2 / J * w 0, 2 * J * w 1, 2 / J * (invariant₂ B * w 1 + J^2 * w 2) - 0] :
      Vector 3) = ![0, mu, lam * ((3 - invariant₂ B / invariant₃ B) / 2) + mu] := by
    apply hi
    rw [rivlin_inverse_stress hw hj.ne', seth_combination lam mu F hj.ne'] at he
    exact he
  rw [h2, h3, hJ] at hc
  have ha : 2 / J * w 0 = 0 := congrFun hc 0
  have hb : 2 * J * w 1 = mu := congrFun hc 1
  have hd : 2 / J * (v 1 * w 1 + J^2 * w 2) - 0 =
      lam * ((3 - v 1 / J^2) / 2) + mu := congrFun hc 2
  change w 0 = 0 ∧ w 1 = sethSecond mu v ∧ w 2 = sethThird lam mu v
  have hpos : 0 < J := hj
  rw [sethSecond, sethThird, hJ, Real.sqrt_sq hpos.le]
  refine ⟨(mul_eq_zero.mp ha).resolve_left (by positivity), ?_, ?_⟩
  · exact (eq_div_iff (by positivity)).mpr ((mul_comm _ _).trans hb)
  · rw [← hb] at hd ⊢
    field_simp at hd ⊢
    linear_combination hd



/-- The two independent differentiations of (5.6), with positive volume. -/
theorem seth_mixed (lam mu : ℝ) (v : Vector 3) (hv : 0 < v 2) :
    partialDeriv (sethSecond mu) 2 v = -mu / (4 * Real.sqrt (v 2)^3) ∧
    partialDeriv (sethThird lam mu) 1 v =
      -(lam / 2 + mu) / (2 * Real.sqrt (v 2)^3) := by
  have h1 := hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 3) v
  have h2 := hasFDerivAt_apply (𝕜 := ℝ) (2 : Fin 3) v
  have hr := (h2.sqrt hv.ne').const_mul (2 : ℝ)
  have hp : 0 < Real.sqrt (v 2) := Real.sqrt_pos.mpr hv
  have hden := (hasDerivAt_inv (show 2 * Real.sqrt (v 2) ≠ 0 by positivity)).comp_hasFDerivAt v hr
  have hx := (hasDerivAt_inv hv.ne').comp_hasFDerivAt v h2
  have ha := hden.const_mul mu
  have hb := (((h1.mul hx).const_mul (-(lam / 2 + mu))).add_const (3 * lam / 2 + mu)).mul hden
  change HasFDerivAt (sethSecond mu) _ v at ha
  change HasFDerivAt (sethThird lam mu) _ v at hb
  constructor
  · rw [partialDeriv, ha.fderiv]
    simp
    field_simp
    ring
  · rw [partialDeriv, hb.fderiv]
    simp
    field_simp
    rw [Real.sq_sqrt hv.le, mul_comm]


/-- Section 5. A C² stored energy realizing Seth stress on a neighborhood
of invariant states with independent tensor coefficients forces λ = -μ.
No stress derivative or mixed-derivative equality is assumed. -/
theorem rivlin_seth_compatibility {W : Vector 3 → ℝ} {v : Vector 3} {lam mu : ℝ}
    (hv : 0 < v 2) (hw : ContDiffAt ℝ 2 W v)
    (h : ∀ᶠ u in 𝓝 v, ∃ F : Tensor 3, principalInvariants (rightCauchyGreen F) = u ∧
      0 < jacobian F ∧ Function.Injective (spatialCombination (leftCauchyGreen F)) ∧
      rivlinStress W 0 F = sethStress lam mu F) :
    lam = -mu := by
  have hdiff : ∀ᶠ u in 𝓝 v, DifferentiableAt ℝ W u :=
    (hw.eventually (by simp)).mono fun _ hu => hu.differentiableAt (by norm_num)
  have he : ∀ᶠ u in 𝓝 v, partialDeriv W 1 u = sethSecond mu u ∧
      partialDeriv W 2 u = sethThird lam mu u := by
    filter_upwards [h, hdiff] with u hu hd
    obtain ⟨F, rfl, hj, hi, hs⟩ := hu
    exact (seth_required_derivatives hd hj hi hs).2
  have h1 : partialDeriv W 1 =ᶠ[𝓝 v] sethSecond mu := he.mono fun _ hu => hu.1
  have h2 : partialDeriv W 2 =ᶠ[𝓝 v] sethThird lam mu := he.mono fun _ hu => hu.2
  have hm := partial_partial_comm_at hw 1 2
  have hmix : partialDeriv (sethSecond mu) 2 v = partialDeriv (sethThird lam mu) 1 v := by
    unfold partialDeriv at hm ⊢
    rw [← h1.fderiv_eq, ← h2.fderiv_eq]
    exact hm
  rw [(seth_mixed lam mu v hv).1, (seth_mixed lam mu v hv).2] at hmix
  have hp := Real.sqrt_pos.mpr hv
  field_simp at hmix
  linarith


/-- Distinct principal values justify the coefficient comparison in (5.5).
Multiplication by B reduces the comparison to a quadratic at three points. -/
theorem spatialCombination_injective {B : Tensor 3} {b : Vector 3}
    (hb : B = Matrix.diagonal b) (hu : B.det ≠ 0)
    (h01 : b 0 ≠ b 1) (h02 : b 0 ≠ b 2) (h12 : b 1 ≠ b 2) :
    Function.Injective (spatialCombination B) := by
  intro c d he
  have hc (i : Fin 3) :
      (c 0 - d 0) * (b i)^2 + (c 2 - d 2) * b i - (c 1 - d 1) = 0 := by
    have ht := congrArg (fun M : Tensor 3 => (M * B) i i) he
    dsimp only [spatialCombination] at ht
    simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.smul_mul, one_mul,
      Matrix.nonsing_inv_mul B (isUnit_iff_ne_zero.mpr hu)] at ht
    rw [hb] at ht
    simp [Matrix.diagonal_mul_diagonal] at ht
    linear_combination ht
  have hs (i j : Fin 3) (hij : b i ≠ b j) :
      (c 0 - d 0) * (b i + b j) + (c 2 - d 2) = 0 := by
    apply (mul_eq_zero.mp (show (b i - b j) *
        ((c 0 - d 0) * (b i + b j) + (c 2 - d 2)) = 0 by
      linear_combination hc i - hc j)).resolve_left (sub_ne_zero.mpr hij)
  have h0 : c 0 - d 0 = 0 := by
    apply (mul_eq_zero.mp (show (b 1 - b 2) * (c 0 - d 0) = 0 by
      linear_combination hs 0 1 h01 - hs 0 2 h02)).resolve_left (sub_ne_zero.mpr h12)
  have h2 := hs 0 1 h01
  rw [h0, zero_mul, zero_add] at h2
  have h1 := hc 0
  rw [h0, h2, zero_mul, zero_mul, zero_add, zero_sub, neg_eq_zero] at h1
  ext i
  fin_cases i
  · exact sub_eq_zero.mp h0
  · exact sub_eq_zero.mp h1
  · exact sub_eq_zero.mp h2

end LeanSolid.ContinuumMechanics.Hyperelasticity
