module

public import LeanSolid.ContinuumMechanics.Hyperelasticity.BiotRigidity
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

/-! Biot §4, (4.5)–(4.10). The horizontal phase is arbitrary, hence sine
or cosine. Positive amplitudes of normal load and displacement use the same
orientation. Area is measured before the incremental displacement. -/

/-- Surface displacement and traction amplitudes for the two decaying
modes. The decay ratio k is squared plane strain stretch. m is the
undeformed shear modulus, l the horizontal angular wavenumber.
For k=1 the second amplitude multiplies the generalized mode. -/
def biotLoaded (m l k A B V q : ℝ) : Prop :=
  if k = 1 then
    A = V ∧ 2*A+2*B = 0 ∧ m*l*(2*A) = q
  else
    A+B = V ∧ 2*A+(1+k^2)*B = 0 ∧ m*l*((1+k^2)*A+2*k*B) = k*q

theorem biot_load_components (x A B θ : ℝ) :
    let T := biotModeStress x 1 A ((1-x^4)*A) θ 0 + biotModeStress x (x^2) B 0 θ 0
    let U := biotModeDisplacement 1 A θ 0 + biotModeDisplacement (x^2) B θ 0
    U 1 = (A+B)*Real.sin θ ∧ T 0 1 = (2*A+(1+(x^2)^2)*B)*Real.cos θ ∧
      T 1 1 = ((1+(x^2)^2)*A+2*x^2*B)*Real.sin θ := by
  simp only [biotModeStress_components, biotModeDisplacement, Matrix.add_apply, Pi.add_apply]
  refine ⟨?_,?_,?_⟩ <;> simp <;> ring

theorem biot_load_repeated (A B θ : ℝ) :
    let T := biotModeStress 1 1 A 0 θ 0 + B • biotRepeatedStress θ 0
    let U := biotModeDisplacement 1 A θ 0 + B • biotRepeatedDisplacement θ 0
    U 1 = A*Real.sin θ ∧ T 0 1 = (2*A+2*B)*Real.cos θ ∧
      T 1 1 = 2*A*Real.sin θ := by
  dsimp only
  rw [biotModeStress_components, biotRepeatedStress_components]
  refine ⟨?_,?_,?_⟩ <;> simp [biotModeDisplacement, biotRepeatedDisplacement]
  ring

/-- Normal response with zero tangential load. This form is valid even
at criticality, where nonzero normal loading is incompatible with equilibrium. -/
theorem biot_load_iff (m l V q : ℝ) {k : ℝ} (hk : 0 < k) :
    (∃ A B, biotLoaded m l k A B V q) ↔ q = 2*m*l*biotRigidity k * V := by
  by_cases hn : k = 1
  · subst k
    simp only [biotLoaded, ite_true, biotRigidity]
    constructor
    · rintro ⟨A,B,rfl,_,rfl⟩
      ring
    · intro h
      exact ⟨V,-V,rfl,by ring,by rw [h]; ring⟩
  simp only [biotLoaded, hn, ite_false]
  have hd : k^2 - 1 ≠ 0 := by
    rw [show k^2-1 = (k-1)*(k+1) by ring]
    exact mul_ne_zero (sub_ne_zero.mpr hn) (by positivity)
  constructor
  · rintro ⟨A,B,rfl,hs,hl⟩
    unfold biotRigidity
    field_simp
    linear_combination -(k+1)*hl - m*l*(k-1)*hs
  · intro h
    refine ⟨(1+k^2)*V/(k^2-1), -2*V/(k^2-1), ?_, ?_, ?_⟩
    · field_simp
      ring
    · field_simp
      ring
    · rw [h]
      unfold biotRigidity
      field_simp
      ring

theorem biot_loaded_displacement {m l k : ℝ} (hm : 0 < m) (hl : 0 < l)
    (hk : 0 < k) (hr : biotRigidity k ≠ 0) (q V : ℝ) :
    (∃ A B, biotLoaded m l k A B V q) ↔ V = q/(2*m*l*biotRigidity k) := by
  rw [biot_load_iff _ _ _ _ hk, eq_div_iff (by positivity), mul_comm V, eq_comm]

theorem biot_loaded_critical {m l k : ℝ} (hk : 0 < k)
    (hz : biotCubic (biotZeta (k^2)) = 0) (q V : ℝ) :
    (∃ A B, biotLoaded m l k A B V q) ↔ q = 0 := by
  rw [biot_load_iff _ _ _ _ hk, (biot_rigidity_zero hk).mpr hz]
  simp

end LeanSolid.ContinuumMechanics.Hyperelasticity
