module

public import LeanSolid.Constitutive.Hyperelasticity.Ericksen.Definitions
import LeanSolid.Constitutive.Hyperelasticity.RivlinInverseStrain
import LeanSolid.ContinuumMechanics.Theorems
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.Convex

/-! Checks independent of the planned classification theorem. -/

public section

namespace LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen

open LeanSolid.Math LeanSolid.ContinuumMechanics
open scoped ContDiff

theorem isBody_univ : IsBody Set.univ :=
  ⟨isOpen_univ, isConnected_univ⟩

theorem isSmoothEnergy_of_contDiff {W : V → ℝ} (h : ContDiff ℝ ∞ W) :
    IsSmoothEnergy W :=
  ⟨Set.univ, isOpen_univ, fun _ _ => Set.mem_univ _, h.contDiffOn⟩

/-- The energy class includes each coordinate law W(I) = Iₖ. -/
theorem isSmoothEnergy_coordinate (k : Fin 3) :
    IsSmoothEnergy (fun I => I k) :=
  isSmoothEnergy_of_contDiff (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) k)

/-- With W(I) = I₃, the composed energy is the square of the signed volume ratio. -/
theorem storedEnergy_third (F : Mat) :
    storedEnergy (fun I => I 2) F = F.det ^ 2 :=
  invariant₃_rightCauchyGreen F

/-- Check the conversion between the invariant conventions using LeanSolid's
inverse-matrix and left/right Cauchy–Green identities. -/
theorem ericksenInvariants_eq (F : Mat) (hF : 0 < jacobian F) :
    ericksenInvariants F = reciprocalTriple (principalInvariants (rightCauchyGreen F)) := by
  have hd : F.det ≠ 0 := ne_of_gt hF
  have hB : (leftCauchyGreen F).det ≠ 0 := by
    rw [leftCauchyGreen, Matrix.det_mul, Matrix.det_transpose]
    exact mul_ne_zero hd hd
  rw [ericksenInvariants, Hyperelasticity.rivlin_reciprocal_invariants _ hB,
    ← Hyperelasticity.rivlin_left_right_invariants F]
  rfl

/-- An energy evaluated on the paper's invariants, expressed in material coordinates.
This checks values only, without asserting equality of stress or equilibrium equations. -/
theorem ericksenEnergy_eq (W : V → ℝ) (F : Mat) (hF : 0 < jacobian F) :
    W (ericksenInvariants F) = storedEnergy (W ∘ reciprocalTriple) F :=
  congrArg W (ericksenInvariants_eq F hF)

theorem isDeformationOn_id (Ω : Set V) : IsDeformationOn Ω id := by
  refine ⟨contDiffOn_id, ?_⟩
  intro X _
  simp [deformationGradient_id, jacobian]

/-- A constant placement fails the strictly positive determinant test. -/
theorem not_isDeformationOn_const {Ω : Set V} (hΩ : IsBody Ω) (c : V) :
    ¬ IsDeformationOn Ω (fun _ => c) := by
  obtain ⟨X, hX⟩ := hΩ.2.nonempty
  have hF : deformationGradient (fun _ => c) X = 0 := by
    ext i j
    simp [deformationGradient, partialDeriv]
  intro h
  simpa [hF, jacobian] using h.2 X hX

theorem isAffineOn_id (Ω : Set V) : IsAffineOn Ω id := by
  refine ⟨1, 0, by simp, ?_⟩
  intro X _
  simp

/-- Direct check of the balance law on the identity placement. -/
theorem isUniversalOn_id {Ω : Set V} (hΩ : IsBody Ω) : IsUniversalOn Ω id := by
  intro W _
  refine ⟨hΩ.1, ?_, ?_⟩
  · intro i j
    simp only [piolaField, deformationGradient_id]
    exact differentiableOn_const _
  · intro X _
    funext i
    simp [tensorDivergence, partialDeriv, piolaField, deformationGradient_id]

end LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen
