module

public import LeanSolid.Constitutive.Hyperelasticity.Ericksen.TestEnergies
public import LeanSolid.Constitutive.Hyperelasticity.Ericksen.Calculus
import LeanSolid.ContinuumMechanics.Theorems
import LeanSolid.Math.Calculus.Theorems
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.NormNum

/-! Rigidity in reference coordinates, using the two test energies. -/

public section

noncomputable section

namespace LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen

open LeanSolid.Math LeanSolid.ContinuumMechanics
open scoped ContDiff Topology Matrix
open Filter

variable {Ω : Set V} {χ : V → V} {X : V}

/-- Each row of F is the gradient of one component of χ. -/
@[expose] def entry (χ : V → V) (p : Fin 3 × Fin 3) (X : V) : ℝ :=
  deformationGradient χ X p.1 p.2

/-- The trace of FᵀF is the sum of the squares of the nine gradient entries. -/
theorem stretchSq_eq_sum (χ : V → V) (X : V) :
    stretchSq χ X = ∑ p, (entry χ p X) ^ 2 := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp only [stretchSq, invariant₁, rightCauchyGreen, Matrix.trace, Matrix.diag_apply,
    Matrix.mul_apply, Matrix.transpose_apply, entry, pow_two]

/-- The placement is C³ componentwise at every interior point. -/
theorem IsDeformationOn.component_c3 (hχ : IsDeformationOn Ω χ) (hΩ : IsBody Ω)
    (i : Fin 3) (Y : V) (hy : Y ∈ Ω) : ContDiffAt ℝ 3 (fun Z => χ Z i) Y :=
  contDiffAt_pi.mp (hχ.1.contDiffAt (hΩ.1.mem_nhds hy)) i

/-- Each entry of F is C² on the body. -/
theorem IsDeformationOn.entry_c2 (hχ : IsDeformationOn Ω χ) (hΩ : IsBody Ω)
    (p : Fin 3 × Fin 3) (Y : V) (hy : Y ∈ Ω) : ContDiffAt ℝ 2 (entry χ p) Y :=
  partial_c2_at (hχ.component_c3 hΩ p.1 Y hy) p.2

/-- Differentiate the row-wise equilibrium equation to obtain ΔFᵢⱼ = 0. -/
theorem IsUniversalOn.entry_harmonic (hu : IsUniversalOn Ω χ) (hΩ : IsBody Ω)
    (hχ : IsDeformationOn Ω χ) (p : Fin 3 × Fin 3) (Y : V) (hy : Y ∈ Ω) :
    laplacian (entry χ p) Y = 0 :=
  harmonic_partial hΩ.1 (hχ.component_c3 hΩ p.1)
    (fun _ hz => congrFun (hu.div_gradient hz) p.1) hy p.2

/-- Regularity of I₁ for the product rule in the second equilibrium equation. -/
theorem IsDeformationOn.stretch_diff (hχ : IsDeformationOn Ω χ) (hΩ : IsBody Ω)
    (hx : X ∈ Ω) : DifferentiableAt ℝ (stretchSq χ) X := by
  rw [show stretchSq χ = _ from funext (stretchSq_eq_sum χ)]
  exact (ContDiffAt.sum (f := fun p Y => (entry χ p Y) ^ 2)
    (fun p _ => (hχ.entry_c2 hΩ p X hx).pow 2)).differentiableAt (by norm_num)

/-- Row-wise divergence contracts the material index in the product rule. -/
theorem div_scaled_gradient (hΩ : IsBody Ω) (hχ : IsDeformationOn Ω χ)
    (hx : X ∈ Ω) {q : V → ℝ} (hq : DifferentiableAt ℝ q X) :
    tensorDivergence (fun Y => q Y • deformationGradient χ Y) X =
      q X • tensorDivergence (deformationGradient χ) X +
        (deformationGradient χ X).mulVec (coordinateGradient q X) := by
  funext i
  change (∑ j, partialDeriv (fun Y => q Y * entry χ (i, j) Y) j X) =
    q X * (∑ j, partialDeriv (entry χ (i, j)) j X) +
      ∑ j, entry χ (i, j) X * partialDeriv q j X
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  exact partial_mul_at hq ((hχ.entry_c2 hΩ (i, j) X hx).differentiableAt (by norm_num)) j

/-- Subtract the first equilibrium equation from the second and use invertibility of F. -/
theorem IsUniversalOn.grad_stretch_zero (hu : IsUniversalOn Ω χ) (hΩ : IsBody Ω)
    (hχ : IsDeformationOn Ω χ) (hx : X ∈ Ω) :
    coordinateGradient (stretchSq χ) X = 0 := by
  have h := hu.div_weighted_gradient hx
  rw [div_scaled_gradient hΩ hχ hx (hχ.stretch_diff hΩ hx), hu.div_gradient hx,
    smul_zero, zero_add] at h
  have hF : IsUnit (deformationGradient χ X) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (ne_of_gt (hχ.2 X hx)))
  apply Matrix.mulVec_injective_of_isUnit hF
  rw [h, Matrix.mulVec_zero]

/-- Connectedness turns the pointwise identity into a single constant invariant. -/
theorem IsUniversalOn.stretch_constant (hu : IsUniversalOn Ω χ) (hΩ : IsBody Ω)
    (hχ : IsDeformationOn Ω χ) : ∃ a, ∀ Y ∈ Ω, stretchSq χ Y = a :=
  constant_of_partials hΩ (fun _ hy => hχ.stretch_diff hΩ hy)
    (fun _ hy k => congrFun (hu.grad_stretch_zero hΩ hχ hy) k)

/-- Apply the harmonic sum-of-squares argument to all nine entries simultaneously. -/
theorem IsUniversalOn.entry_partial_zero (hu : IsUniversalOn Ω χ) (hΩ : IsBody Ω)
    (hχ : IsDeformationOn Ω χ) (p : Fin 3 × Fin 3) (Y : V) (hy : Y ∈ Ω) (k : Fin 3) :
    partialDeriv (entry χ p) k Y = 0 := by
  obtain ⟨a, ha⟩ := hu.stretch_constant hΩ hχ
  exact flat_harmonic_family hΩ.1 (hχ.entry_c2 hΩ) (hu.entry_harmonic hΩ hχ)
    (a := a) (fun Z hz => (stretchSq_eq_sum χ Z).symm.trans (ha Z hz)) hy p k

/-- Every point of the body has the same deformation gradient as X. -/
theorem IsUniversalOn.gradient_constant (hu : IsUniversalOn Ω χ) (hΩ : IsBody Ω)
    (hχ : IsDeformationOn Ω χ) (hx : X ∈ Ω) (Y : V) (hy : Y ∈ Ω) :
    deformationGradient χ Y = deformationGradient χ X := by
  ext i j
  obtain ⟨a, ha⟩ := constant_of_partials (f := entry χ (i, j)) hΩ
    (fun Z hz => (hχ.entry_c2 hΩ (i, j) Z hz).differentiableAt (by norm_num))
    (hu.entry_partial_zero hΩ hχ (i, j))
  exact (ha Y hy).trans (ha X hx).symm

/-- Integrate the constant derivative on the connected open body, with no convexity assumption. -/
theorem IsUniversalOn.affine (hu : IsUniversalOn Ω χ) (hΩ : IsBody Ω)
    (hχ : IsDeformationOn Ω χ) : IsAffineOn Ω χ := by
  obtain ⟨X, hx⟩ := hΩ.2.nonempty
  let L := fderiv ℝ χ X
  have hd : DifferentiableOn ℝ χ Ω := hχ.1.differentiableOn (by norm_num)
  have he : Ω.EqOn (fderiv ℝ χ) (fderiv ℝ L) := by
    intro Y hy
    rw [L.hasFDerivAt.fderiv]
    apply ContinuousLinearMap.coe_injective
    apply LinearMap.toMatrix'.injective
    have hg := hu.gradient_constant hΩ hχ hx Y hy
    rw [deformationGradient_eq_toMatrix (hd.differentiableAt (hΩ.1.mem_nhds hy)),
      deformationGradient_eq_toMatrix (hd.differentiableAt (hΩ.1.mem_nhds hx))] at hg
    exact hg
  obtain ⟨b, hb⟩ := hΩ.1.exists_eq_add_of_fderiv_eq hΩ.2.isPreconnected hd
    L.differentiable.differentiableOn he
  refine ⟨deformationGradient χ X, b, hχ.2 X hx, ?_⟩
  intro Y hy
  rw [deformationGradient_eq_toMatrix (hd.differentiableAt (hΩ.1.mem_nhds hx)),
    LinearMap.toMatrix'_mulVec]
  exact hb hy

end LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen
