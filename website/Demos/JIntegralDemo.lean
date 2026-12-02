import LeanSolid.ContinuumMechanics.EnergyBalance
import LeanSolid.LinearElasticity.Kinematics

open LeanSolid.Math LeanSolid.ContinuumMechanics
open MeasureTheory Set
open scoped Matrix

-- Cartesian small-strain J flux in the first coordinate direction.
-- The inputs are strain energy density, Cauchy stress, and ∂u/∂x₁.
noncomputable def jFlux (W : Vector 2 → ℝ) (σ : Vector 2 → Tensor 2)
    (du_dx₁ : Vector 2 → Vector 2) (x : Vector 2) : Vector 2 :=
  W x • Pi.single (0 : Fin 2) (1 : ℝ) - stressPowerFlux σ du_dx₁ x

theorem j_zero_of_divergence_zero {a b : Vector 2} (hab : a ≤ b)
    (q : Vector 2 → Vector 2)
    (hq : ∀ i, Differentiable ℝ (fun x => q x i))
    (hdiv : ∀ x, spatialDivergence q x = 0) :
    boxBoundaryFlux a b q = 0 := by
  have hz : spatialDivergence q = 0 := funext hdiv
  rw [← integral_spatialDivergence_box hab q hq (by rw [hz]; exact integrableOn_zero)]
  simp [hz]


open LeanSolid.LinearElasticity
open scoped ContDiff

private theorem partial_quadratic {f : Vector 2 → ℝ} (hf : Differentiable ℝ f)
    (c : ℝ) (x : Vector 2) :
    partialDeriv (fun y => c * (f y * f y)) 0 x =
      2 * c * f x * partialDeriv f 0 x := by
  rw [partial_const_mul (f := fun y => f y * f y) c (hf.mul hf), partial_mul hf hf]
  ring

set_option maxHeartbeats 800000 in
/-- The rectangular J integral for homogeneous isotropic small-strain elasticity.
Displacement is C² on the ambient plane. Equilibrium is required on the rectangle. -/
theorem j_zero_of_lame_equilibrium {a b : Vector 2} (hab : a ≤ b)
    (lam mu : ℝ) (u : Vector 2 → Vector 2)
    (hu : ∀ i, ContDiff ℝ 2 (fun x => u x i))
    (heq : ∀ x ∈ Icc a b, tensorDivergence (fun y => stress lam mu (strainField u y)) x = 0) :
    boxBoundaryFlux a b
      (jFlux (fun x => energyDensity lam mu (strainField u x))
        (fun x => stress lam mu (strainField u x))
        (fun x i => partialDeriv (fun y => u y i) 0 x)) = 0 := by
  let D (i j : Fin 2) := partialDeriv (fun y => u y i) j
  let g (x : Vector 2) (i : Fin 2) := D i 0 x
  let W (x : Vector 2) := energyDensity lam mu (strainField u x)
  let σ (x : Vector 2) := stress lam mu (strainField u x)
  let A (x : Vector 2) := D 0 0 x
  let B (x : Vector 2) := D 1 1 x
  let C (x : Vector 2) := D 0 1 x + D 1 0 x
  let T (x : Vector 2) := A x + B x
  have hD (i j : Fin 2) : Differentiable ℝ (D i j) :=
    (contDiff_partial (hu i) (k := 1) (by norm_num) j).differentiable one_ne_zero
  have hA : Differentiable ℝ A := hD 0 0
  have hB : Differentiable ℝ B := hD 1 1
  have hC : Differentiable ℝ C := (hD 0 1).add (hD 1 0)
  have hT : Differentiable ℝ T := hA.add hB
  have hWform : W = fun x => (lam / 2) * (T x * T x) +
      mu * (A x * A x) + mu * (B x * B x) + (mu / 2) * (C x * C x) := by
    funext x
    simp [W, energyDensity, contract, Matrix.trace, Fin.sum_univ_two,
      strainField_apply, T, A, B, C, D]
    ring
  have hWT : Differentiable ℝ (fun x => (lam / 2) * (T x * T x)) :=
    (hT.mul hT).const_mul _
  have hWA : Differentiable ℝ (fun x => mu * (A x * A x)) := (hA.mul hA).const_mul _
  have hWB : Differentiable ℝ (fun x => mu * (B x * B x)) := (hB.mul hB).const_mul _
  have hWC : Differentiable ℝ (fun x => (mu / 2) * (C x * C x)) :=
    (hC.mul hC).const_mul _
  have hW : Differentiable ℝ W := hWform ▸ (((hWT.add hWA).add hWB).add hWC)
  have hσ (i j : Fin 2) : Differentiable ℝ (fun x => σ x i j) := by
    have he (k l : Fin 2) : Differentiable ℝ (fun x => strainField u x k l) := by
      simp only [strainField_apply]
      exact ((hD k l).add (hD l k)).const_mul _
    simp only [σ, stress, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply]
    exact ((((he 0 0).add (he 1 1)).const_mul lam).mul_const _).add
      ((he i j).const_mul (2 * mu))
  have hgrad (x : Vector 2) :
      partialDeriv W 0 x = contract (σ x) (deformationGradient g x) := by
    have h₁ : Differentiable ℝ (fun y => (lam / 2) * (T y * T y) + mu * (A y * A y)) := hWT.add hWA
    have h₂ : Differentiable ℝ (fun y => (lam / 2) * (T y * T y) + mu * (A y * A y) +
        mu * (B y * B y)) := h₁.add hWB
    rw [hWform, partial_add h₂ hWC,
      partial_add h₁ hWB, partial_add hWT hWA]
    dsimp only
    rw [
      partial_quadratic hT, partial_quadratic hA, partial_quadratic hB, partial_quadratic hC]
    have hcomm (i j : Fin 2) : partialDeriv (D i 0) j x = partialDeriv (D i j) 0 x :=
      congrFun (partial_partial_comm (hu i) 0 j) x
    simp [T, C, A, B, partial_add hA hB, partial_add (hD 0 1) (hD 1 0),
      σ, stress, contract, Matrix.trace, Fin.sum_univ_two, Matrix.one_apply,
      strainField_apply, deformationGradient, g, hcomm, D]
    ring
  let p := stressPowerFlux σ g
  have hp := differentiable_stressPowerFlux_component σ g hσ (fun i => hD i 0)
  let q := jFlux W σ g
  have hq (i : Fin 2) : Differentiable ℝ (fun x => q x i) :=
    (hW.mul_const _).sub (hp i)
  have hz (x : Vector 2) (hx : x ∈ Icc a b) : spatialDivergence q x = 0 := by
    have hsplit : spatialDivergence q x = partialDeriv W 0 x - spatialDivergence p x := by
      simp only [spatialDivergence, deformationGradient, Matrix.trace, Fin.sum_univ_two,
        Matrix.diag_apply, Matrix.of_apply]
      have q₀ : (fun y => q y 0) = fun y => W y - p y 0 := by
        funext y
        simp [q, jFlux, p]
      have q₁ : (fun y => q y 1) = fun y => -(p y 1) := by
        funext y
        simp [q, jFlux, p]
      rw [q₀, q₁, partial_sub hW (hp 0), partial_neg]
      ring
    have he : tensorDivergence σ x = 0 := heq x hx
    rw [hsplit, spatialDivergence_stressPowerFlux σ g hσ (fun i => hD i 0),
      he, dotProduct_zero, zero_add, hgrad, sub_self]
  have hInt : IntegrableOn (spatialDivergence q) (Icc a b) :=
    integrableOn_zero.congr_fun (fun x hx => (hz x hx).symm) measurableSet_Icc
  change boxBoundaryFlux a b q = 0
  rw [← integral_spatialDivergence_box hab q hq hInt]
  calc
    _ = ∫ _x in Icc a b, (0 : ℝ) :=
      setIntegral_congr_fun measurableSet_Icc hz
    _ = 0 := by simp

#print axioms j_zero_of_lame_equilibrium
