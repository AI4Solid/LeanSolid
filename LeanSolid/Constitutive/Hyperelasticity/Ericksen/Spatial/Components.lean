module

public import LeanSolid.Constitutive.Hyperelasticity.Ericksen.Spatial.Expansion
import LeanSolid.Constitutive.Hyperelasticity.Theorems
import LeanSolid.Math.Calculus.Theorems

/-!
# Cartesian components of Ericksen (1955), equations (2.1), (2.7) and (2.8)

Matrix entry `j k` of `energyGradient` differentiates in the elementary matrix
direction Eⱼₖ. In the paper this derivative is contracted with entry `i k` of
the spatial metric. The divergence then contracts the free index `j`.
-/

@[expose] public section

noncomputable section
namespace LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial

open LeanSolid.Math LeanSolid.ContinuumMechanics
open LeanSolid.ContinuumMechanics.Hyperelasticity
open Filter
open scoped Topology Matrix

variable {a : Mat} {W : V → ℝ} {D : Set V} {c : V → Mat} {x : V}

/-- For any invariant weights the paper's contraction a Hᵀ equals H a. -/
theorem invariantGradient_contraction (ha : a.PosDef) (w : V) :
    a * (invariantGradient a w).transpose = invariantGradient a w * a := by
  rw [invariantGradient_transpose a w (pos_transpose ha), gradient_commutes ha]

/-- Contraction of the matrix derivative of W(I(a)) in (2.1). -/
theorem energyGradient_contraction (ha : a.PosDef) (hw : IsSpatialEnergy W) :
    a * (energyGradient (invariantEnergy W) a).transpose =
      energyGradient (invariantEnergy W) a * a := by
  have hd := (energy_smooth_at hw ha).differentiableAt (by simp)
  rw [(hasEnergyGradient_invariantEnergy hd).eq_energyGradient]
  exact invariantGradient_contraction ha _

/-- Equation (2.1), with the density ratio from (2.2), in the paper's index order. -/
theorem paperStress_component (ha : a.PosDef) (hw : IsSpatialEnergy W) (i j : Fin 3) :
    paperStress W a i j = (-2 * densityRatio a) *
      ∑ k, energyGradient (invariantEnergy W) a j k * a i k := by
  rw [paperStress, Matrix.smul_apply, smul_eq_mul, ← energyGradient_contraction ha hw,
    Matrix.mul_apply]
  simp only [Matrix.transpose_apply, mul_comm]

/-- Matrix partials of all three principal invariants, before contraction with a. -/
theorem principalInvariant_gradient (a : Mat) (n : Fin 3) :
    energyGradient (fun b : Mat => principalInvariants b n) a =
      invariantGradient a (Pi.single n 1) := by
  have hd : DifferentiableAt ℝ (fun s : V => s n) (principalInvariants a) :=
    (hasFDerivAt_apply n _).differentiableAt
  change energyGradient (invariantEnergy (fun s => s n)) a = _
  rw [(hasEnergyGradient_invariantEnergy hd).eq_energyGradient]
  congr 1
  funext k
  simp [partial_coord, Pi.single_apply, eq_comm]

/-- The coefficient of the Nth energy partial in (2.7), without the common factor −2. -/
theorem fluxCoeff_component (ha : a.PosDef) (n i j : Fin 3) :
    fluxCoeff a n i j = densityRatio a *
      ∑ k, energyGradient (fun b : Mat => principalInvariants b n) a j k * a i k := by
  rw [fluxCoeff, Matrix.smul_apply, smul_eq_mul, ← invariantGradient_contraction ha,
    Matrix.mul_apply, principalInvariant_gradient]
  simp only [Matrix.transpose_apply, mul_comm]

/-- Equation (2.7), with the density outside both sums and the index k contracted. -/
theorem paperStress_component_expansion (ha : a.PosDef) (hw : IsSpatialEnergy W)
    (i j : Fin 3) :
    paperStress W a i j = (-2 * densityRatio a) *
      ∑ n, partialDeriv W n (principalInvariants a) *
        ∑ k, energyGradient (fun b : Mat => principalInvariants b n) a j k * a i k := by
  simp only [stress_expansion ha hw, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
    fluxCoeff_component ha]
  rw [mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  exact mul_left_comm _ _ _

/-- The coefficient identity holds throughout a neighborhood of x, so it can be
used under the spatial derivative in (2.8), including the density factor. -/
theorem fluxCoeff_partial_component (hc : IsMetricOn D c) (hx : x ∈ D)
    (n i j l : Fin 3) :
    partialDeriv (fun y => fluxCoeff (c y) n i j) l x =
      partialDeriv (fun y => densityRatio (c y) *
        ∑ k, energyGradient (fun b : Mat => principalInvariants b n) (c y) j k * c y i k) l x := by
  apply partial_congr_at
  filter_upwards [hc.1.mem_nhds hx] with y hy
  exact fluxCoeff_component (hc.2.1 y hy) n i j

/-- Left side of (2.8), written using only scalar component derivatives and sums.
The local q is the sum over k in row i, column j, including √I₃. -/
def residualComponent (W : V → ℝ) (c : V → Mat) (x : V) (i : Fin 3) : ℝ :=
  let s := fun y => principalInvariants (c y)
  let q := fun (n j : Fin 3) (y : V) => densityRatio (c y) *
    ∑ k, energyGradient (fun b : Mat => principalInvariants b n) (c y) j k * c y i k
  (∑ n, partialDeriv W n (s x) * ∑ j, partialDeriv (q n j) j x) +
  ∑ n, ∑ m, partialDeriv (partialDeriv W n) m (s x) *
    ∑ j, q n j x * partialDeriv (fun y => s y m) j x

/-- Equation (2.8) agrees componentwise with the vector residual before imposing balance. -/
theorem paperResidual_component (hc : IsMetricOn D c) (hx : x ∈ D) (W : V → ℝ) (i : Fin 3) :
    paperResidual W c x i = residualComponent W c x i := by
  simp only [paperResidual, residualComponent, Pi.add_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, tensorDivergence, Matrix.mulVec, dotProduct,
    coordinateGradient, fluxCoeff_partial_component hc hx, fluxCoeff_component (hc.2.1 x hx)]

/-- Differentiating the actual sums in (2.7) gives −2 times the left side of (2.8).
This holds for each row, whether or not the stress is in equilibrium. -/
theorem divergence_component_expansion (hc : IsMetricOn D c) (hw : IsSpatialEnergy W)
    (hx : x ∈ D) (i : Fin 3) :
    (∑ j, partialDeriv (fun y => (-2 * densityRatio (c y)) *
      ∑ n, partialDeriv W n (principalInvariants (c y)) *
        ∑ k, energyGradient (fun b : Mat => principalInvariants b n) (c y) j k * c y i k) j x) =
      -2 * residualComponent W c x i := by
  calc
    _ = tensorDivergence (spatialStress W c) x i := by
      unfold tensorDivergence
      apply Finset.sum_congr rfl
      intro j _
      apply partial_congr_at
      filter_upwards [hc.1.mem_nhds hx] with y hy
      exact (paperStress_component_expansion (hc.2.1 y hy) hw i j).symm
    _ = _ := by
      rw [divergence_expansion hc hw hx, Pi.smul_apply, smul_eq_mul,
        paperResidual_component hc hx]

/-- For an allowed spatial energy, (2.3) is equivalent to all three scalar
equations (2.8) on the open metric domain. -/
theorem spatial_equilibrium_iff_components (hc : IsMetricOn D c) (hw : IsSpatialEnergy W) :
    IsSpatialEquilibriumOn D (spatialStress W c) 0 ↔
      ∀ x ∈ D, ∀ i : Fin 3, residualComponent W c x i = 0 := by
  rw [spatial_equilibrium_iff_residual hc hw]
  constructor
  · intro h y hy i
    rw [← paperResidual_component hc hy, h y hy, Pi.zero_apply]
  · intro h y hy
    funext i
    exact (paperResidual_component hc hy W i).trans (h y hy i)

end LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial
