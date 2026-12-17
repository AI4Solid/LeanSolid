module

public import LeanSolid.ContinuumMechanics.Hyperelasticity.Biot
public import LeanSolid.Constitutive.Hyperelasticity.Incompressible
public import LeanSolid.ContinuumMechanics.Rates
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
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

/-- Biot (1963) §3. Increment of true stress in axes corotating with
the local spin. The initial axes are principal. a lists principal stretches,
L is the spatial displacement gradient, m the natural shear modulus and
d the increment of the subtractive pressure. The physical path is isochoric. -/
def biotIncrement (m d : ℝ) (a : Vector 3) (L : Tensor 3) : Tensor 3 :=
  Matrix.of fun i j => m * (a i ^ 2 + a j ^ 2) * symPart L i j - d * (1 : Tensor 3) i j

/-- The common incremental shear modulus of the i,j principal plane.
Use distinct indices, positive stretches and a positive natural modulus. -/
def biotModulus (m : ℝ) (a : Vector 3) (i j : Fin 3) : ℝ :=
  m / 2 * (a i ^ 2 + a j ^ 2)

/-- Differentiating the energy-derived Cauchy stress in the rotating frame
gives all three normal and shear relations (3.10)–(3.15) simultaneously.
Only the first jet of the frame enters. -/
theorem biot_corotating_increment {F Q : ℝ → Tensor 3} {p : ℝ → ℝ}
    {a : Vector 3} {L : Tensor 3} {d : ℝ}
    (m : ℝ) (hf : F 0 = Matrix.diagonal a) (hq : Q 0 = 1)
    (hF : HasTensorDerivAt F (L * Matrix.diagonal a) 0)
    (hQ : HasTensorDerivAt Q (skewPart L) 0) (hp : HasDerivAt p d 0) :
    HasTensorDerivAt (fun t => incompressibleNeoHookeanCauchy m (p t)
      ((Q t).transpose * F t)) (biotIncrement m d a L) 0 := by
  have h : HasTensorDerivAt (fun t => (Q t).transpose * F t)
      (symPart L * Matrix.diagonal a) 0 := by
    have he : (skewPart L).transpose + L = symPart L := by
      ext i j
      simp [skewPart, symPart]
      ring
    simpa only [hf, hq, Matrix.transpose_one, one_mul, ← Matrix.add_mul, he] using
      (hQ.transpose.mul hF)
  intro i j
  have hb := hasTensorDerivAt_leftCauchyGreen h i j
  have hc := (hb.const_mul m).sub (hp.mul_const ((1 : Tensor 3) i j))
  convert hc using 1
  · rfl
  · simp [hq, hf, Matrix.transpose_mul, Matrix.mul_diagonal, Matrix.diagonal_mul,
      biotIncrement, symPart]
    ring

theorem biot_plane_isotropy (m d : ℝ) (a : Vector 3) (L : Tensor 3)
    {i j : Fin 3} (hij : i ≠ j) (htr : L i i + L j j = 0) :
    let S := biotIncrement m d a L
    let s := (S i i + S j j) / 2
    let μ := biotModulus m a i j
    S i i - s = 2*μ*L i i ∧ S j j - s = 2*μ*L j j ∧
      S i j = 2*μ*symPart L i j := by
  refine ⟨?_,?_,?_⟩ <;> simp only [biotIncrement, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Matrix.add_apply, Matrix.transpose_apply, biotModulus, symPart, Matrix.one_apply, hij,
    show L j j = -L i i by linarith]
  all_goals split_ifs <;> first | contradiction | ring1

/-- Eliminate the third stretch in (3.3)–(3.5) using incompressibility.
The reciprocal is squared, as required by the third principal square. -/
theorem biot_reduced_energy (m x y z : ℝ) (hj : x*y*z = 1) :
    incompressibleNeoHookean m (rightCauchyGreen (Matrix.diagonal ![x,y,z])) =
      m/2 * (x^2 + y^2 + (1/(x*y))^2 - 3) := by
  have hn : x*y ≠ 0 := left_ne_zero_of_mul_eq_one hj
  have he : 1/(x*y) = z := (div_eq_iff hn).mpr (by nlinarith)
  simp [incompressibleNeoHookean, invariant₁, rightCauchyGreen, Matrix.trace,
    Fin.sum_univ_three, he]
  left
  ring

theorem biot_principal_difference (m p : ℝ) (a : Vector 3) (i j : Fin 3) :
    let σ := incompressibleNeoHookeanCauchy m p (Matrix.diagonal a)
    σ i i - σ j j = m * (a i ^ 2 - a j ^ 2) := by
  simp [incompressibleNeoHookeanCauchy, leftCauchyGreen]
  ring

end LeanSolid.ContinuumMechanics.Hyperelasticity
