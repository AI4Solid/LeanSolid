module

public import LeanSolid.Constitutive.Hyperelasticity.Ericksen.Spatial.Metric
import LeanSolid.Constitutive.Hyperelasticity.Theorems
import LeanSolid.Constitutive.Hyperelasticity.RivlinInverseStrain
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
namespace LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial

open LeanSolid.Math LeanSolid.ContinuumMechanics
open LeanSolid.ContinuumMechanics.Hyperelasticity
open scoped ContDiff

variable {Ω U D : Set V} {χ ψ : V → V} {X x : V}
variable {W : V → ℝ} {c : V → Mat} {F : Mat}
open Filter
open scoped Topology Matrix

variable {p : ℝ → Mat} {H : Mat}

theorem adjugate_diff {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : E → Mat} {z : E} (h : ∀ i j, DifferentiableAt ℝ (fun t => a t i j) z)
    (i j : Fin 3) : DifferentiableAt ℝ (fun t => (a t).adjugate i j) z := by
  simp only [Matrix.adjugate_fin_three]
  fin_cases i <;> fin_cases j <;> simp <;> fun_prop (disch := apply h)

theorem path_positive (hF : 0 < jacobian F) (hp : p 0 = F)
    (hd : HasTensorDerivative p H) : ∀ᶠ t in 𝓝 0, 0 < jacobian (p t) := by
  apply (hasDerivAt_invariant₃ hd).continuousAt.eventually (lt_mem_nhds ?_)
  change 0 < jacobian (p 0)
  rwa [hp]

theorem inverse_path_diff (hF : 0 < jacobian F) (hp : p 0 = F)
    (hd : HasTensorDerivative p H) (i j : Fin 3) :
    DifferentiableAt ℝ (fun t => (p t)⁻¹ i j) 0 := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul]
  exact ((hasDerivAt_invariant₃ hd).differentiableAt.inv (by
    change jacobian (p 0) ≠ 0
    rw [hp]
    exact hF.ne')).mul (adjugate_diff (a := p) (fun r s => (hd r s).differentiableAt) i j)

theorem inverse_path (hF : 0 < jacobian F) (hp : p 0 = F)
    (hd : HasTensorDerivative p H) :
    HasTensorDerivative (fun t => (p t)⁻¹) (-(F⁻¹ * H * F⁻¹)) := by
  let q := fun t => (p t)⁻¹
  have hq : HasTensorDerivAt q (tensorRate q 0) 0 :=
    fun i j => (inverse_path_diff hF hp hd i j).hasDerivAt
  have hconst : HasTensorDerivAt (fun t => q t * p t) 0 0 := by
    intro i j
    apply (hasTensorDerivAt_const (1 : Mat) 0 i j).congr_of_eventuallyEq
    filter_upwards [path_positive hF hp hd] with t ht
    change ((p t)⁻¹ * p t) i j = (1 : Mat) i j
    rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr ht.ne')]
  have he := (hq.mul hd).unique hconst
  change tensorRate q 0 * p 0 + (p 0)⁻¹ * H = 0 at he
  rw [hp, add_eq_zero_iff_eq_neg] at he
  have hr := congrArg (fun A : Mat => A * F⁻¹) he
  rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hF.ne'),
    Matrix.mul_one, Matrix.neg_mul] at hr
  rw [← hr]
  exact hq

theorem inverse_work (G A B : Mat) :
    contract A (-(G * B * G)) = contract (-(G.transpose * A * G.transpose)) B := by
  simp only [LeanSolid.Math.contract_eq_trace, Matrix.transpose_neg, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
  rw [Matrix.trace_neg, Matrix.trace_neg, Matrix.trace_mul_comm G]
  simp only [Matrix.mul_assoc]

theorem reciprocal_gradient (hF : 0 < jacobian F) {A : Mat}
    (he : HasEnergyGradient (storedEnergy W) F⁻¹ A) :
    HasEnergyGradient (storedEnergy (W ∘ reciprocalTriple)) F
      (-((F⁻¹).transpose * A * (F⁻¹).transpose)) := by
  intro p H hp hd
  rw [← inverse_work]
  apply (he _ _ (congrArg (fun B : Mat => B⁻¹) hp) (inverse_path hF hp hd)).congr_of_eventuallyEq
  filter_upwards [path_positive hF hp hd] with t ht
  rw [← ericksenEnergy_eq W (p t) ht, ericksenInvariants, rivlin_inverse_metric]
  rfl

theorem pos_transpose {a : Mat} (ha : a.PosDef) : a.transpose = a := by
  simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using ha.isHermitian

theorem gradient_commutes {a : Mat} (ha : a.PosDef) (w : V) :
    a * invariantGradient a w = invariantGradient a w * a := by
  simp only [invariantGradient, pos_transpose ha, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.one_mul, Matrix.mul_one, Matrix.adjugate_transpose, Matrix.adjugate_mul,
    Matrix.mul_adjugate]

theorem paperStress_symmetric {a : Mat} (ha : a.PosDef) (hw : IsSpatialEnergy W) :
    (paperStress W a).transpose = paperStress W a := by
  have hd := (energy_smooth_at hw ha).differentiableAt (by simp)
  rw [paperStress, (hasEnergyGradient_invariantEnergy hd).eq_energyGradient,
    Matrix.transpose_smul, Matrix.transpose_mul, pos_transpose ha,
    invariantGradient_transpose a _ (pos_transpose ha), gradient_commutes ha]

theorem kirchhoff_inverse (hF : 0 < jacobian F) (A : Mat) :
    (-((F⁻¹).transpose * (F⁻¹ * ((2 : ℝ) • A)) * (F⁻¹).transpose)) * F.transpose =
      -((2 : ℝ) • (rightCauchyGreen F⁻¹ * A)) := by
  rw [Matrix.neg_mul, Matrix.mul_assoc _ (F⁻¹).transpose, ← Matrix.transpose_mul,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hF.ne'), Matrix.transpose_one,
    Matrix.mul_one, ← Matrix.mul_assoc, Matrix.mul_smul, rightCauchyGreen]

theorem stress_transform (hF : 0 < jacobian F) (hw : IsSpatialEnergy W) :
    paperStress W (leftCauchyGreen F)⁻¹ =
      cauchyFromPiola F (firstPiolaStress (storedEnergy (W ∘ reciprocalTriple)) F) := by
  have ha := (leftCauchyGreen_posDef F hF.ne').inv
  rw [rivlin_inverse_metric] at ha
  have hd := (energy_smooth_at hw ha).differentiableAt (by simp)
  have he := hasEnergyGradient_invariantEnergy hd
  have hg := hasEnergyGradient_rightCauchyGreen (F := F⁻¹) he
    (invariantGradient_transpose _ _ (pos_transpose ha))
  have hP := (reciprocal_gradient (W := W) hF hg).eq_energyGradient
  rw [paperStress, density_inverse hF, rivlin_inverse_metric, he.eq_energyGradient,
    cauchyFromPiola, firstPiolaStress, hP, kirchhoff_inverse hF, gradient_commutes ha]
  ext i j
  simp only [Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
  ring

theorem gradient_expansion (a : Mat) (w : V) :
    invariantGradient a w = ∑ n, w n • invariantGradient a (Pi.single n 1) := by
  simp [Fin.sum_univ_three, invariantGradient, Pi.single_apply]

theorem stress_expansion {a : Mat} (ha : a.PosDef) (hw : IsSpatialEnergy W) :
    paperStress W a = (-2 : ℝ) •
      ∑ n, partialDeriv W n (principalInvariants a) • fluxCoeff a n := by
  have hd := (energy_smooth_at hw ha).differentiableAt (by simp)
  rw [paperStress, (hasEnergyGradient_invariantEnergy hd).eq_energyGradient,
    gradient_expansion, Matrix.sum_mul, Finset.smul_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro n _
  rw [fluxCoeff, Matrix.smul_mul, smul_smul, smul_smul, smul_smul, mul_assoc, mul_comm (densityRatio a), mul_assoc]

end LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial
