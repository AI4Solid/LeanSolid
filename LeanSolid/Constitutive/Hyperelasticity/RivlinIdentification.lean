module

public import LeanSolid.Constitutive.Hyperelasticity.RivlinStress
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! Invariant derivative identification for Rivlin's shear experiment.
Data on this one-parameter path determine energy differences along the path. -/

@[expose] public section
noncomputable section
namespace LeanSolid.ContinuumMechanics.Hyperelasticity
open LeanSolid.Math MeasureTheory
open scoped Matrix

/-- Two independent stress observations recover the tangential derivatives at
a nonzero shear. Both formulas cancel arbitrary hydrostatic pressure. -/
theorem rivlin_shear_identification {W : Vector 3 → ℝ} {γ : ℝ} (hg : γ ≠ 0)
    (hw : DifferentiableAt ℝ W ![3 + γ^2, 3 + γ^2, 1]) (p : ℝ) :
    let σ := rivlinStress W p (simpleShearGradient γ)
    let w := shearPartials W γ
    w 0 = σ 0 1 / (2 * γ) - (σ 2 2 - σ 1 1) / (2 * γ^2) ∧
    w 1 = (σ 2 2 - σ 1 1) / (2 * γ^2) := by
  rw [← rivlin_shear_invariants γ] at hw
  dsimp only
  rw [rivlinStress, rivlin_general_cauchy hw]
  simp
  constructor <;> field_simp
  ring

/-- Along the shear path, the measured shear stress is the derivative of
stored energy per reference volume with respect to shear amount. -/
theorem rivlin_shear_work {W : Vector 3 → ℝ} {γ : ℝ}
    (hw : DifferentiableAt ℝ W ![3 + γ^2, 3 + γ^2, 1]) (p : ℝ) :
    HasDerivAt (fun t : ℝ => W ![3 + t^2, 3 + t^2, 1])
      (rivlinStress W p (simpleShearGradient γ) 0 1) γ := by
  let v : Vector 3 := ![3 + γ^2, 3 + γ^2, 1]
  let L := fderiv ℝ W v
  have hc : HasDerivAt (fun t : ℝ => ![3 + t^2, 3 + t^2, (1 : ℝ)])
      (![2 * γ, 2 * γ, 0] : Vector 3) γ := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · simpa using (((hasDerivAt_id' γ).pow 2).const_add 3)
    · simpa using (((hasDerivAt_id' γ).pow 2).const_add 3)
    · exact hasDerivAt_const _ _
  have h := hw.hasFDerivAt.comp_hasDerivAt_of_eq γ hc rfl
  have he : (![2 * γ, 2 * γ, 0] : Vector 3) =
      (2 * γ) • (Pi.single 0 1 + Pi.single 1 1 : Vector 3) := by
    ext i
    fin_cases i <;> simp
  rw [he] at h
  have hs := hw
  rw [← rivlin_shear_invariants γ] at hs
  rw [rivlinStress, rivlin_general_cauchy hs]
  change HasDerivAt (fun t : ℝ => W ![3 + t^2, 3 + t^2, 1])
    (L ((2 * γ) • (Pi.single 0 1 + Pi.single 1 1 : Vector 3))) γ at h
  suffices hEq : 2 * (shearPartials W γ 0 + shearPartials W γ 1) * γ =
      L ((2 * γ) • (Pi.single 0 1 + Pi.single 1 1 : Vector 3)) by
    rw [← hEq] at h
    exact h
  simp [L, v, shearPartials, rivlin_shear_invariants, partialDeriv, smul_eq_mul]
  ring



/-- Integrating the recorded shear stress recovers the energy difference,
including when the interval crosses zero shear. -/
theorem rivlin_shear_energy_recovery {W : Vector 3 → ℝ} (a b : ℝ) (p : ℝ → ℝ)
    (hw : ∀ t ∈ Set.uIcc a b, DifferentiableAt ℝ W ![3 + t^2, 3 + t^2, 1])
    (hi : IntervalIntegrable (fun t => rivlinStress W (p t) (simpleShearGradient t) 0 1)
      volume a b) :
    (∫ t in a..b, rivlinStress W (p t) (simpleShearGradient t) 0 1) =
      W ![3 + b^2, 3 + b^2, 1] - W ![3 + a^2, 3 + a^2, 1] :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t : ℝ => W ![3 + t^2, 3 + t^2, 1])
    (fun t ht => rivlin_shear_work (hw t ht) (p t)) hi


/-- Energy differences from invariant derivatives along an arbitrary sampled
path. A constant third invariant eliminates the unknown third derivative. -/
theorem rivlin_invariant_work {W : Vector 3 → ℝ} {u v : ℝ → Vector 3}
    (a b : ℝ) (hu : ∀ t ∈ Set.uIcc a b, HasDerivAt u (v t) t)
    (hw : ∀ t ∈ Set.uIcc a b, DifferentiableAt ℝ W (u t))
    (hi : IntervalIntegrable (fun t => ∑ i, partialDeriv W i (u t) * v t i) volume a b) :
    (∫ t in a..b, ∑ i, partialDeriv W i (u t) * v t i) = W (u b) - W (u a) := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := W ∘ u) ?_ hi
  intro t ht
  have h := (hw t ht).hasFDerivAt.comp_hasDerivAt t (hu t ht)
  have he : fderiv ℝ W (u t) (v t) = ∑ i, partialDeriv W i (u t) * v t i := by
    have hb : v t = ∑ i : Fin 3, v t i • (Pi.single i (1 : ℝ) : Vector 3) := by
      funext i
      simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite]
    conv_lhs => rw [hb]
    simp [partialDeriv, smul_eq_mul, mul_comm]
  rw [← he]
  exact h

end LeanSolid.ContinuumMechanics.Hyperelasticity
