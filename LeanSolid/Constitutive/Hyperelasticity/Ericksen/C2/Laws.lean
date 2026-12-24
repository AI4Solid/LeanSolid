module

public import LeanSolid.Constitutive.Hyperelasticity.Ericksen.C2.Definitions
import LeanSolid.Constitutive.Hyperelasticity.Ericksen.Spatial.Representation.Finite.Optimal
import LeanSolid.Constitutive.Hyperelasticity.Theorems
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Finite-order constitutive laws and pointwise stress -/

@[expose] public section

noncomputable section
namespace LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial

open LeanSolid.Math LeanSolid.ContinuumMechanics
open LeanSolid.ContinuumMechanics.Hyperelasticity
open Spatial.Representation.Finite
open scoped ContDiff Matrix.Norms.Operator Topology Matrix
open Filter

theorem material_energy_iff_c2 (W : V → ℝ) :
    MaterialLaw 2 W ↔ SpatialLaw 2 (W ∘ reciprocalTriple) := by
  rw [← same_domain]
  exact ⟨SpatialLaw.reciprocal, fun hw =>
    (reciprocal_iff 2 W).mpr ((same_domain 2 (W ∘ reciprocalTriple)).mp hw)⟩

theorem exists_c2_not_smooth :
    ∃ W : V → ℝ, SpatialLaw 2 W ∧ MaterialLaw 2 W ∧
      ¬ IsSpatialEnergy W ∧ ¬ IsSmoothEnergy W := by
  obtain ⟨E, W, hw, hr, hn⟩ := two_without_three
  have hs : ¬ IsSpatialEnergy W := fun h => hn (regular_of_rep (spatial_finite h 3) hr).2
  exact ⟨W, hw, (same_domain 2 W).mp hw, hs,
    fun h => hs ((spatial_iff_smooth W).mpr h)⟩

theorem stored_gradient_c1 {W : V → ℝ} {F : Mat}
    (hw : MaterialLaw 1 W) (hF : 0 < jacobian F) :
    HasEnergyGradient (storedEnergy W) F (firstPiolaStress (storedEnergy W) F) := by
  have ha := rightCauchyGreen_posDef F hF.ne'
  have hd := (((same_domain 1 W).mpr hw).at_metric ha).differentiableAt one_ne_zero
  have hg := hasEnergyGradient_rightCauchyGreen (F := F) (hasEnergyGradient_invariantEnergy hd)
    (invariantGradient_transpose _ _ (pos_transpose ha))
  change HasEnergyGradient (storedEnergy W) F _ at hg
  rw [firstPiolaStress, hg.eq_energyGradient]
  exact hg

theorem paperStress_symmetric_c1 {W : V → ℝ} {a : Mat}
    (ha : a.PosDef) (hw : SpatialLaw 1 W) :
    (paperStress W a).transpose = paperStress W a := by
  have hd := (hw.at_metric ha).differentiableAt one_ne_zero
  rw [paperStress, (hasEnergyGradient_invariantEnergy hd).eq_energyGradient,
    Matrix.transpose_smul, Matrix.transpose_mul, pos_transpose ha,
    invariantGradient_transpose a _ (pos_transpose ha), gradient_commutes ha]

theorem stress_transform_c1 {W : V → ℝ} {F : Mat}
    (hF : 0 < jacobian F) (hw : SpatialLaw 1 W) :
    paperStress W (leftCauchyGreen F)⁻¹ =
      cauchyFromPiola F (firstPiolaStress (storedEnergy (W ∘ reciprocalTriple)) F) := by
  have ha := (leftCauchyGreen_posDef F hF.ne').inv
  rw [rivlin_inverse_metric] at ha
  have hd := (hw.at_metric ha).differentiableAt one_ne_zero
  have he := hasEnergyGradient_invariantEnergy hd
  have hg := hasEnergyGradient_rightCauchyGreen (F := F⁻¹) he
    (invariantGradient_transpose _ _ (pos_transpose ha))
  have hP := (reciprocal_gradient (W := W) hF hg).eq_energyGradient
  rw [paperStress, density_inverse hF, rivlin_inverse_metric, he.eq_energyGradient,
    cauchyFromPiola, firstPiolaStress, hP, kirchhoff_inverse hF, gradient_commutes ha]
  ext i j
  simp only [Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
  ring

end LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial
