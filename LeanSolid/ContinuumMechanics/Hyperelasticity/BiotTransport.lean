module

public import LeanSolid.ContinuumMechanics.Hyperelasticity.BiotIncrement
public import LeanSolid.ContinuumMechanics.Hyperelasticity.BiotCritical
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import LeanSolid.Math.Calculus.Theorems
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

/-- In-plane submatrix in principal axes one and two (zero-based 0 and 1).
The initial free face is normal to axis two. -/
def biotBlock (A : Tensor 3) : Tensor 2 :=
  !![A 0 0, A 0 1; A 1 0, A 1 1]

/-- Incremental nominal stress per area of the initially compressed state.
S is the corotating stress rate, L the spatial displacement gradient,
P positive in compression, along the first coordinate. The last term is
the variation of oriented area for trace-free L. -/
def biotTransport (P : ℝ) (L S : Tensor 2) : Tensor 2 :=
  let σ : Tensor 2 := !![-P,0;0,0]
  S + skewPart L * σ - σ * skewPart L - σ * L.transpose

theorem biot_transport_components (P : ℝ) (L S : Tensor 2) :
    let ω := (L 1 0 - L 0 1) / 2
    biotTransport P L S =
      !![S 0 0 + P*L 0 0, S 0 1 + P*(L 1 0 - ω);
         S 1 0 - P*ω, S 1 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [biotTransport, skewPart, Matrix.vecMul, dotProduct, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Push the incremental law back to the prestrained state. The coefficient
of the transposed gradient is the initial normal pressure m a₂². -/
theorem biot_increment_transport (m d : ℝ) (a : Vector 3) (L : Tensor 3) :
    let P := m * (a 1 ^ 2 - a 0 ^ 2)
    let G := biotBlock L
    biotTransport P G (biotBlock (biotIncrement m d a L)) =
      G * Matrix.diagonal ![m*a 0^2,m*a 1^2] +
        (m*a 1^2) • G.transpose - d • (1 : Tensor 2) := by
  dsimp only
  rw [biot_transport_components]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_diagonal] <;>
    simp [biotBlock, biotIncrement, symPart] <;> ring

/-- Identification with the stress used in the existing modal theorem.
d is now the amplitude of the normalized pressure. -/
theorem biot_mode_from_increment (m x s A d u v : ℝ) (a : Vector 3) (L : Tensor 3)
    (hL : biotBlock L = biotModeGradient s A u v)
    (ht : a 0 ^ 2 = x^4 * a 1 ^ 2) :
    biotTransport (m * (a 1 ^ 2 - a 0 ^ 2)) (biotBlock L)
      (biotBlock (biotIncrement m (m*a 1^2 * (d * Real.sin u * Real.exp (s*v))) a L)) =
      (m*a 1^2) • biotModeStress x s A d u v := by
  rw [biot_increment_transport, hL, biotModeStress, ht]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_diagonal] <;> ring

theorem biot_free_face_corotating (m d : ℝ) (a : Vector 3) (L : Tensor 3)
    (hm : 0 < m) (hn : 0 < a 1) :
    let P := m * (a 1 ^ 2 - a 0 ^ 2)
    let S := biotIncrement m d a L
    let T := biotTransport P (biotBlock L) (biotBlock S)
    (T 0 1 = 0 ∧ T 1 1 = 0) ↔ (symPart L 0 1 = 0 ∧ S 1 1 = 0) := by
  dsimp only
  rw [biot_increment_transport]
  have he : L 0 1 * (m*a 1^2) + m*a 1^2 * L 1 0 = 2*m*a 1^2 * symPart L 0 1 := by
    simp [symPart]
    ring
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_diagonal]
  simp [biotBlock, biotIncrement, he, hm.ne', hn.ne']
  simp [symPart]
  ring_nf
  simp

/-- Equations (2.1)–(2.3). For a trace-free displacement gradient the
transport terms leave exactly the two rotation derivatives. -/
theorem biot_transport_divergence (P : ℝ) (u : Vector 2 → Vector 2)
    (S : Vector 2 → Tensor 2) (x : Vector 2)
    (hu : ∀ i, ContDiff ℝ 2 (fun y => u y i))
    (hs : ∀ i j, Differentiable ℝ (fun y => S y i j))
    (htr : ∀ y, deformationGradient u y 0 0 + deformationGradient u y 1 1 = 0) :
    let L := deformationGradient u
    let ω := fun y => (L y 1 0 - L y 0 1)/2
    tensorDivergence (fun y => biotTransport P (L y) (S y)) x =
      tensorDivergence S x - P • ![partialDeriv ω 1 x, partialDeriv ω 0 x] := by
  intro L ω
  have hd (i j) : Differentiable ℝ (fun y => L y i j) :=
    (contDiff_partial (hu i) (k := 1) (by norm_num) j).differentiable one_ne_zero
  have hw : Differentiable ℝ ω := by
    unfold ω
    simp only [div_eq_mul_inv]
    exact ((hd 1 0).sub (hd 0 1)).mul_const _
  have h₀ : (fun y => L y 0 0) = fun y => -L y 1 1 :=
    funext fun y => eq_neg_of_add_eq_zero_left (htr y)
  have h₁ : partialDeriv (fun y => L y 0 0) 0 x =
      -partialDeriv (fun y => L y 1 0) 1 x := by
    rw [h₀]
    have he := congrFun (partial_partial_comm (hu 1) 1 0) x
    unfold partialDeriv at *
    rw [fderiv_fun_neg]
    exact congrArg Neg.neg he
  have ha : Differentiable ℝ (fun y => P * L y 0 0) := (hd 0 0).const_mul P
  have hb : Differentiable ℝ (fun y => L y 1 0 - ω y) := (hd 1 0).sub hw
  have hc : Differentiable ℝ (fun y => P * (L y 1 0 - ω y)) := hb.const_mul P
  have he : Differentiable ℝ (fun y => P * ω y) := hw.const_mul P
  ext i
  fin_cases i <;> simp only [tensorDivergence, Fin.sum_univ_two,
    biot_transport_components, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] <;> dsimp
  · rw [partial_add (hs 0 0) ha, partial_add (hs 0 1) hc, partial_const_mul P (hd 0 0),
      partial_const_mul P hb, partial_sub (hd 1 0) hw]
    dsimp only
    rw [h₁]
    ring
  · rw [partial_sub (hs 1 0) he, partial_const_mul P hw]
    ring

end LeanSolid.ContinuumMechanics.Hyperelasticity
