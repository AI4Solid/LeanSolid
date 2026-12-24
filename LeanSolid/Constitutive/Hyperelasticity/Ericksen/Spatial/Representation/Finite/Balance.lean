module

public import LeanSolid.Constitutive.Hyperelasticity.Ericksen.Spatial.Representation.Finite.Law
import LeanSolid.Math.Calculus.Theorems
import LeanSolid.Constitutive.Hyperelasticity.Theorems
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Finite-order stress and balance in equations (2.7) and (2.8) -/

@[expose] public section

noncomputable section
namespace LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial.Representation.Finite

open LeanSolid.Math LeanSolid.ContinuumMechanics
open LeanSolid.ContinuumMechanics.Hyperelasticity
open scoped ContDiff Matrix.Norms.Operator Topology
open Filter

theorem stress_c1 {a : Mat} {W : V → ℝ}
    (ha : a.PosDef) (hw : SpatialLaw 1 W) :
    paperStress W a = (-2 : ℝ) •
      ∑ n, partialDeriv W n (principalInvariants a) • fluxCoeff a n := by
  have hd := (hw.at_metric ha).differentiableAt (by norm_num)
  rw [paperStress, (hasEnergyGradient_invariantEnergy hd).eq_energyGradient,
    gradient_expansion, Matrix.sum_mul, Finset.smul_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro n _
  rw [fluxCoeff, Matrix.smul_mul, smul_smul, smul_smul, smul_smul, mul_assoc,
    mul_comm (densityRatio a), mul_assoc]

theorem stress_component_c1 {a : Mat} {W : V → ℝ}
    (ha : a.PosDef) (hw : SpatialLaw 1 W) (i j : Fin 3) :
    paperStress W a i j = (-2 * densityRatio a) *
      ∑ n, partialDeriv W n (principalInvariants a) *
        ∑ k, energyGradient (fun b : Mat => principalInvariants b n) a j k * a i k := by
  simp only [stress_c1 ha hw, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
    fluxCoeff_component ha]
  rw [mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  exact mul_left_comm _ _ _

theorem partial_c2 {D : Set V} {c : V → Mat} {W : V → ℝ}
    (hc : IsMetricOn D c) (hw : SpatialLaw 2 W) {x : V} (hx : x ∈ D) (n : Fin 3) :
    DifferentiableAt ℝ (partialDeriv W n) (principalInvariants (c x)) :=
  partial_diff_at (by simpa using hw.at_metric (hc.2.1 x hx)) n

theorem entries_c2 {D : Set V} {c : V → Mat} {W : V → ℝ}
    (hc : IsMetricOn D c) (hw : SpatialLaw 2 W) {x : V} (hx : x ∈ D) (i j : Fin 3) :
    (fun y => spatialStress W c y i j) =ᶠ[𝓝 x] fun y =>
      (-2 : ℝ) * ∑ n, partialDeriv W n (principalInvariants (c y)) * fluxCoeff (c y) n i j := by
  filter_upwards [hc.1.mem_nhds hx] with y hy
  simp only [spatialStress, stress_c1 (hc.2.1 y hy) (hw.lower (by decide : 1 ≤ 2)),
    Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]

theorem stress_diff_c2 {D : Set V} {c : V → Mat} {W : V → ℝ}
    (hc : IsMetricOn D c) (hw : SpatialLaw 2 W) {x : V} (hx : x ∈ D)
    (i j : Fin 3) :
    DifferentiableAt ℝ (fun y => spatialStress W c y i j) x := by
  apply DifferentiableAt.congr_of_eventuallyEq _ (entries_c2 hc hw hx i j)
  apply DifferentiableAt.const_mul
  have hu (n : Fin 3) := (partial_c2 hc hw hx n).comp x (invariants_diff hc hx)
  exact sum_product_diff hu (fun n => flux_diff hc hx n i j)

theorem divergence_c2 {D : Set V} {c : V → Mat} {W : V → ℝ}
    (hc : IsMetricOn D c) (hw : SpatialLaw 2 W) {x : V} (hx : x ∈ D) :
    tensorDivergence (spatialStress W c) x = (-2 : ℝ) • paperResidual W c x := by
  let s := fun y => principalInvariants (c y)
  let u := fun n y => partialDeriv W n (s y)
  have hs : DifferentiableAt ℝ s x := invariants_diff hc hx
  have hu' (n : Fin 3) := (partial_c2 hc hw hx n).comp x hs
  have hu : ∀ n, DifferentiableAt ℝ (u n) x := hu'
  have hgrad (n : Fin 3) : coordinateGradient (u n) x =
      ∑ m, partialDeriv (partialDeriv W n) m (s x) •
        coordinateGradient (fun y => s y m) x :=
    chain_coordinate hs (partial_c2 hc hw hx n)
  rw [divergence_products (B := fun n y => fluxCoeff (c y) n)
    (-2) hu (flux_diff hc hx) (entries_c2 hc hw hx)]
  simp only [hgrad, Matrix.mulVec_sum, Matrix.mulVec_smul]
  rfl

theorem equilibrium_c2 {D : Set V} {c : V → Mat} {W : V → ℝ}
    (hc : IsMetricOn D c) (hw : SpatialLaw 2 W) :
    IsSpatialEquilibriumOn D (spatialStress W c) 0 ↔
      ∀ x ∈ D, ∀ i : Fin 3, residualComponent W c x i = 0 := by
  constructor
  · intro he y hy i
    have hz := he.2.2 y hy
    rw [Pi.zero_apply, add_zero, divergence_c2 hc hw hy] at hz
    have hr := (smul_eq_zero.mp hz).resolve_left (by norm_num)
    rw [← paperResidual_component hc hy, hr, Pi.zero_apply]
  · intro he
    refine ⟨hc.1, fun i j y hy => (stress_diff_c2 hc hw hy i j).differentiableWithinAt, ?_⟩
    intro y hy
    have hr : paperResidual W c y = 0 := by
      funext i
      exact (paperResidual_component hc hy W i).trans (he y hy i)
    rw [divergence_c2 hc hw hy, hr, smul_zero, Pi.zero_apply, add_zero]

end LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial.Representation.Finite
