module

public import LeanSolid.ContinuumMechanics.Hyperelasticity.BiotTransport
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace LeanSolid.ContinuumMechanics.Hyperelasticity
open LeanSolid.Math

open scoped Matrix

/-- Reduced strain energy density per reference volume, with the third
stretch eliminated by the determinant-one constraint. Both arguments
are positive principal stretches. -/
def biotReduced (m x y : ℝ) := m/2 * (x^2+y^2+(1/(x*y))^2-3)

theorem biot_reduced_deriv (m : ℝ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    HasDerivAt (fun t => biotReduced m t y) (m*(x^2-(1/(x*y))^2)/x) x := by
  have h := hasDerivAt_id' x
  have hg := ((hasDerivAt_const x (1:ℝ)).div (h.mul_const y) (by positivity)).pow 2
  have hf := ((((h.pow 2).add_const (y^2)).add hg).sub_const 3).const_mul (m/2)
  convert hf using 1
  · rfl
  · norm_num [Pi.pow_apply]
    field_simp
    ring

/-- (3.6)–(3.7), with arbitrary imposed third stress C. -/
theorem biot_reduced_stresses (m C : ℝ) {x y z : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hj : x*y*z = 1) :
    let S := incompressibleNeoHookeanCauchy m (m*z^2-C) (Matrix.diagonal ![x,y,z])
    S 0 0 = x * deriv (fun t => biotReduced m t y) x + C ∧
    S 1 1 = y * deriv (fun t => biotReduced m x t) y + C ∧ S 2 2 = C := by
  have he : (fun t => biotReduced m x t) = fun t => biotReduced m t x := by
    funext t
    unfold biotReduced
    ring
  have hz : 1/(x*y) = z := (div_eq_iff (by positivity)).mpr (by nlinarith)
  dsimp only
  rw [he, (biot_reduced_deriv m hx hy).deriv, (biot_reduced_deriv m hy hx).deriv,
    mul_comm y x, hz]
  simp [incompressibleNeoHookeanCauchy, leftCauchyGreen]
  repeat' apply And.intro
  all_goals first | ring1 | (field_simp; ring)

/-- In a principal plane of a block diagonal spatial metric, the second
invariant term contributes a scalar shift plus the fixed transverse square
times the in-plane metric. This identifies the Mooney reduction on p. 177. -/
theorem biot_mooney_block (B : Tensor 3) (c₁ c₂ p : ℝ)
    (h₀ : B 0 2 = 0) (h₁ : B 1 2 = 0) :
    let M := (2:ℝ) • (c₁ • B + c₂ • (B.trace • B - B * B)) - p • (1 : Tensor 3)
    let D := B 0 0 * B 1 1 - B 0 1 * B 1 0
    biotBlock M = (2*(c₁+c₂*B 2 2)) • biotBlock B -
      (p-2*c₂*D) • (1 : Tensor 2) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [biotBlock, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_three, h₀,h₁] <;> ring


/-- Differentiating coaxiality of an isotropic stress and its metric
along a corotating path gives the shear coefficient without prescribing
an energy. The base principal stresses are S and zero. -/
theorem biot_coaxial_shear {B T : ℝ → Tensor 2} {D H : Tensor 2}
    {x S : ℝ} (hx : 0 < x) (hn : x ≠ 1)
    (hB : B 0 = Matrix.diagonal ![x^2,1/x^2])
    (hT : T 0 = Matrix.diagonal ![S,0])
    (hb : HasTensorDerivAt B (D * B 0 + B 0 * D) 0)
    (ht : HasTensorDerivAt T H 0)
    (hc : ∀ t, T t * B t = B t * T t) :
    H 0 1 = S * ((x^4+1)/(x^4-1)) * D 0 1 := by
  have h := ht.mul hb 0 1
  have ee : (fun s => (T s * B s) 0 1) = fun s => (B s * T s) 0 1 :=
    funext fun s => congrArg (fun A : Tensor 2 => A 0 1) (hc s)
  rw [ee] at h
  have eq := h.unique (hb.mul ht 0 1)
  simp only [hB, hT, Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one] at eq
  have h₁ : x^4-1 ≠ 0 := by
    apply sub_ne_zero.mpr
    rcases hn.lt_or_gt with hl | hl
    · exact (pow_lt_one₀ hx.le hl (by decide)).ne
    · exact (one_lt_pow₀ hl (by decide : (4:ℕ) ≠ 0)).ne'
  field_simp at eq ⊢
  linarith only [eq]

/-- The chain rule behind (3.31). The fractional axial increment is e. -/
theorem biot_stress_path {S x : ℝ → ℝ} {e : ℝ}
    (hs : DifferentiableAt ℝ S (x 0)) (hx : HasDerivAt x (x 0 * e) 0) :
    HasDerivAt (fun t => S (x t)) (x 0 * deriv S (x 0) * e) 0 := by
  convert hs.hasDerivAt.comp 0 hx using 1
  · rfl
  ring

end LeanSolid.ContinuumMechanics.Hyperelasticity
