module

public import LeanSolid.Constitutive.Hyperelasticity.Ericksen.Definitions
import LeanSolid.ContinuumMechanics.Theorems
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! Strong equilibrium of a placement agreeing with an affine map on an open body. -/

public section

noncomputable section

namespace LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen

open LeanSolid.Math LeanSolid.ContinuumMechanics
open scoped ContDiff Topology Matrix
open Filter

variable {Ω : Set V} {χ : V → V} {X : V}

/-- An affine formula on Ω determines the gradient at each interior point. -/
theorem gradient_of_affine_on (ho : IsOpen Ω) {A : Mat} {b : V}
    (ha : ∀ Y ∈ Ω, χ Y = A.mulVec Y + b) (hx : X ∈ Ω) :
    deformationGradient χ X = A := by
  let L : V →L[ℝ] V := A.toLin'.toContinuousLinearMap
  have he : χ =ᶠ[𝓝 X] fun Y => L Y + b :=
    Filter.eventually_of_mem (ho.mem_nhds hx) ha
  have hd : HasFDerivAt χ L X := (L.hasFDerivAt.add_const b).congr_of_eventuallyEq he
  rw [deformationGradient_eq_toMatrix hd.differentiableAt, hd.fderiv]
  exact LinearMap.toMatrix'_toLin' A

/-- A stress field constant on Ω is componentwise differentiable there and has zero divergence. -/
theorem equilibrium_of_constant_on (ho : IsOpen Ω) {P : V → Mat} {S : Mat}
    (hp : ∀ Y ∈ Ω, P Y = S) : IsReferenceEquilibriumOn Ω P 0 := by
  refine ⟨ho, ?_, ?_⟩
  · intro i j
    apply (differentiableOn_const (S i j)).congr
    intro Y hy
    rw [hp Y hy]
  · intro Y hy
    rw [Pi.zero_apply, add_zero]
    funext i
    apply Finset.sum_eq_zero
    intro j _
    have he : (fun Z => P Z i j) =ᶠ[𝓝 Y] fun _ => S i j := by
      filter_upwards [ho.mem_nhds hy] with Z hz
      rw [hp Z hz]
    unfold partialDeriv
    rw [he.fderiv_eq, fderiv_const_apply]
    rfl

/-- The same gradient is used at every point, for each choice of constitutive law. -/
theorem IsAffineOn.universal (ha : IsAffineOn Ω χ) (ho : IsOpen Ω) :
    IsUniversalOn Ω χ := by
  obtain ⟨A, b, _, hab⟩ := ha
  intro W _
  apply equilibrium_of_constant_on ho (S := Hyperelasticity.firstPiolaStress (storedEnergy W) A)
  intro Y hy
  rw [piolaField, gradient_of_affine_on ho hab hy]

end LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen
