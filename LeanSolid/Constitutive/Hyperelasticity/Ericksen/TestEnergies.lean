module

public import LeanSolid.Constitutive.Hyperelasticity.Ericksen.Sanity
import LeanSolid.Constitutive.Hyperelasticity.Theorems
import LeanSolid.Math.Calculus.Theorems
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Two scalar test laws and their consequences for the material equilibrium equations. -/

public section

noncomputable section

namespace LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen

open LeanSolid.Math LeanSolid.ContinuumMechanics
open scoped ContDiff Topology Matrix
open Filter

variable {Ω : Set V} {χ : V → V} {X : V}

open LeanSolid.ContinuumMechanics.Hyperelasticity

/-- Squared length of the deformation gradient, expressed through the first invariant. -/
@[expose] def stretchSq (χ : V → V) (X : V) : ℝ :=
  invariant₁ (rightCauchyGreen (deformationGradient χ X))

/-- Chain rule for an energy depending on the first material invariant alone. -/
theorem piola_first_law (χ : V → V) (X : V) {φ : ℝ → ℝ} {d : ℝ}
    (hd : HasDerivAt φ d (stretchSq χ X)) :
    piolaField (fun q => φ (q 0)) χ X = (2 : ℝ) • (d • deformationGradient χ X) := by
  let q := principalInvariants (rightCauchyGreen (deformationGradient χ X))
  have h := HasDerivAt.comp_hasFDerivAt (𝕜 := ℝ) (f := fun u : V => u 0) q
    (show HasDerivAt φ d (q 0) from hd) (hasFDerivAt_apply 0 q)
  unfold piolaField storedEnergy
  rw [firstPiola_invariantEnergy (W := fun u => φ (u 0)) (F := deformationGradient χ X)
    h.differentiableAt]
  have hp (k : Fin 3) : partialDeriv (fun u : V => φ (u 0)) k q =
      d * (Pi.single k (1 : ℝ) : V) 0 := by
    change fderiv ℝ (φ ∘ fun u : V => u 0) q (Pi.single k 1) = _
    rw [h.fderiv]
    rfl
  change _ * invariantSecondPiola _ (fun i => partialDeriv (fun u : V => φ (u 0)) i q) = _
  simp [invariantSecondPiola, invariantGradient, hp]

/-- Extract the common factor two from the strong equilibrium equation. -/
theorem IsUniversalOn.div_first_law (hu : IsUniversalOn Ω χ) {φ d : ℝ → ℝ}
    (hs : ContDiff ℝ ∞ φ) (hd : ∀ t, HasDerivAt φ (d t) t) (hx : X ∈ Ω) :
    tensorDivergence (fun Y => d (stretchSq χ Y) • deformationGradient χ Y) X = 0 := by
  let A := fun Y => d (stretchSq χ Y) • deformationGradient χ Y
  have hW : IsSmoothEnergy (fun u => φ (u 0)) :=
    isSmoothEnergy_of_contDiff (hs.comp (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 0))
  have he := (hu _ hW).2.2 X hx
  have hp : piolaField (fun u => φ (u 0)) χ = fun Y => (2 : ℝ) • A Y :=
    funext fun Y => piola_first_law χ Y (hd _)
  rw [hp, Pi.zero_apply, add_zero] at he
  funext i
  have hi := congrFun he i
  have hscale (j : Fin 3) : partialDeriv (fun Y => ((2 : ℝ) • A Y) i j) j X =
      2 * partialDeriv (fun Y => A Y i j) j X := by
    change fderiv ℝ ((2 : ℝ) • fun Y => A Y i j) X _ = _
    rw [fderiv_const_smul_field]
    rfl
  change (∑ j, partialDeriv (fun Y => ((2 : ℝ) • A Y) i j) j X) = 0 at hi
  simp only [hscale, ← Finset.mul_sum] at hi
  exact (mul_eq_zero.mp hi).resolve_left (by norm_num)

/-- The test W = I₁ gives Div F = 0, componentwise the Laplace equations for χ. -/
theorem IsUniversalOn.div_gradient (hu : IsUniversalOn Ω χ) (hx : X ∈ Ω) :
    tensorDivergence (deformationGradient χ) X = 0 := by
  simpa only [one_smul] using
    hu.div_first_law (φ := id) (d := fun _ => 1) contDiff_id hasDerivAt_id hx

/-- The test W = I₁²/2 gives Div (I₁ F) = 0. -/
theorem IsUniversalOn.div_weighted_gradient (hu : IsUniversalOn Ω χ) (hx : X ∈ Ω) :
    tensorDivergence (fun Y => stretchSq χ Y • deformationGradient χ Y) X = 0 := by
  refine hu.div_first_law (φ := fun t => t ^ 2 / 2) (d := id)
    ((contDiff_id.pow 2).div_const 2) ?_ hx
  intro t
  have h := ((hasDerivAt_id t).fun_pow 2).div_const 2
  have he : ((2 : ℕ) : ℝ) * id t ^ (2 - 1 : ℕ) * 1 / 2 = id t := by ring
  rw [he] at h
  exact h

end LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen
