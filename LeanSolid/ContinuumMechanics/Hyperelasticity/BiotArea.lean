module

public import LeanSolid.ContinuumMechanics.Hyperelasticity.BiotTransport
public import LeanSolid.ContinuumMechanics.Hyperelasticity.BiotResponse
import Mathlib.Tactic.FinCases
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

/-- Variation of the oriented area map at the compressed configuration.
For an incompressible in-plane motion the trace term is zero. -/
theorem biot_area_rate {G : ℝ → Tensor 2} {L : Tensor 2}
    (h : HasTensorDerivAt G L 0) (ht : L 0 0 + L 1 1 = 0) :
    HasTensorDerivAt (fun t => (G t).adjugate.transpose) (-L.transpose) 0 := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two]
  · rw [show -L 0 0 = L 1 1 by linarith]
    exact h 1 1
  · exact (h 1 0).neg
  · exact (h 0 1).neg
  · rw [show -L 1 1 = L 0 0 by linarith]
    exact h 0 0

/-- Rotate the true stress back to fixed axes and refer the traction
to the compressed area. Its first variation is exactly biotTransport. -/
theorem biot_transport_rate {Q G T : ℝ → Tensor 2} {L S : Tensor 2} {P : ℝ}
    (hq : Q 0 = 1) (hg : G 0 = 1) (ht : T 0 = !![-P,0;0,0])
    (hQ : HasTensorDerivAt Q (skewPart L) 0)
    (hG : HasTensorDerivAt G L 0) (hT : HasTensorDerivAt T S 0)
    (hd : L 0 0 + L 1 1 = 0) :
    HasTensorDerivAt (fun t => Q t * T t * (Q t).transpose * (G t).adjugate.transpose)
      (biotTransport P L S) 0 := by
  have h := ((hQ.mul hT).mul hQ.transpose).mul (biot_area_rate hG hd)
  have he : (skewPart L).transpose = -skewPart L := by
    ext i j
    simp [skewPart]
    ring
  simpa only [hq, hg, ht, Matrix.adjugate_one, Matrix.transpose_one, one_mul,
    mul_one, he, mul_neg, sub_eq_add_neg, biotTransport, add_comm] using h

/-- Surface amplitudes of the physical stress and displacement. θ is
horizontal phase, and the gradient contributes one factor of angular
wavenumber l. The normal modulus is m/x². -/
theorem biot_physical_load {x m l : ℝ} (hx : 0 < x) (hm : 0 < m) (hl : 0 < l)
    (A B V q : ℝ) :
    let k := x^2
    let T := fun θ => (m/k*l) •
      (if k = 1 then biotModeStress 1 1 A 0 θ 0 + B • biotRepeatedStress θ 0
       else biotModeStress x 1 A ((1-x^4)*A) θ 0 + biotModeStress x k B 0 θ 0)
    let U := fun θ =>
      (if k = 1 then biotModeDisplacement 1 A θ 0 + B • biotRepeatedDisplacement θ 0
       else biotModeDisplacement 1 A θ 0 + biotModeDisplacement k B θ 0)
    biotLoaded m l k A B V q ↔
      ∀ θ, U θ 1 = V*Real.sin θ ∧ T θ 0 1 = 0 ∧ T θ 1 1 = q*Real.sin θ := by
  intro k T U
  by_cases h : k = 1
  · simp only [T,U,biotLoaded,h,ite_true, Matrix.smul_apply, smul_eq_mul, div_one]
    constructor
    · rintro ⟨rfl,hs,rfl⟩ θ
      obtain ⟨hu,ht,hn⟩ := biot_load_repeated A B θ
      rw [hu,ht,hn,hs]
      simp only [zero_mul,mul_zero,true_and]
      ring
    · intro ha
      have he := ha (Real.pi/2)
      have hc := (ha 0).2.1
      rw [(biot_load_repeated A B 0).2.1,Real.cos_zero,mul_one] at hc
      obtain ⟨hu,_,hn⟩ := biot_load_repeated A B (Real.pi/2)
      rw [hu,hn,Real.sin_pi_div_two] at he
      simp only [mul_one] at he
      exact ⟨he.1,(mul_eq_zero.mp hc).resolve_left (by positivity),he.2.2⟩
  · simp only [T,U,biotLoaded,h,ite_false, Matrix.smul_apply, smul_eq_mul]
    have hk : 0 < k := by unfold k; positivity
    constructor
    · rintro ⟨rfl,hs,hn⟩ θ
      obtain ⟨hu,ht,he⟩ := biot_load_components x A B θ
      rw [hu,ht,he,hs]
      simp only [zero_mul,mul_zero,true_and]
      field_simp
      linear_combination Real.sin θ * hn
    · intro ha
      have he := ha (Real.pi/2)
      have hc := (ha 0).2.1
      rw [(biot_load_components x A B 0).2.1,Real.cos_zero,mul_one] at hc
      obtain ⟨hu,_,hn⟩ := biot_load_components x A B (Real.pi/2)
      rw [hu,hn,Real.sin_pi_div_two] at he
      simp only [mul_one] at he
      refine ⟨he.1,(mul_eq_zero.mp hc).resolve_left (by positivity),?_⟩
      have heq := he.2.2
      field_simp at heq
      unfold k at *
      linarith only [heq]

end LeanSolid.ContinuumMechanics.Hyperelasticity
