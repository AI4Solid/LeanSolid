module

public import LeanSolid.Constitutive.Hyperelasticity.Ericksen.Spatial.Representation.Gluing
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Checks at simple and repeated spectra and at discontinuous energies -/

@[expose] public section

noncomputable section
namespace LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial.Representation

open LeanSolid.Math LeanSolid.ContinuumMechanics
open LeanSolid.ContinuumMechanics.Hyperelasticity
open Filter Metric
open scoped ContDiff Topology Matrix.Norms.Operator

theorem distinct_example :
    let u : V := ![1, 2, 3]
    Matrix.diagonal u ∈ metrics ∧ elementary u = ![6, 11, 6] ∧
      (deformationGradient elementary u).det = -2 := by
  dsimp only
  refine ⟨Matrix.PosDef.diagonal (fun i => ?_), ?_⟩
  · fin_cases i <;> norm_num
  · rw [elementary_det]
    norm_num [elementary, rivlin_diagonal_invariants]

theorem double_example :
    let u : V := ![1, 1, 2]
    Matrix.diagonal u ∈ metrics ∧ elementary u = ![4, 5, 2] ∧
      (deformationGradient elementary u).det = 0 := by
  dsimp only
  refine ⟨Matrix.PosDef.diagonal (fun i => ?_), ?_⟩
  · fin_cases i <;> norm_num
  · rw [elementary_det]
    norm_num [elementary, rivlin_diagonal_invariants]

theorem triple_example :
    (1 : Mat) ∈ metrics ∧ principalInvariants (1 : Mat) = ![3, 3, 1] ∧
      (deformationGradient elementary (fun _ => 1)).det = 0 := by
  refine ⟨Matrix.PosDef.one, ?_, ?_⟩
  · rw [← Matrix.diagonal_one, rivlin_diagonal_invariants]
    norm_num
  · rw [elementary_det]
    norm_num

theorem trace_example :
    IsSpatialEnergy (fun s => s 0) ∧ Represents (fun a => a.trace) (fun s => s 0) :=
  ⟨⟨Set.univ, isOpen_univ, fun _ _ => trivial, (show ContDiff ℝ ∞ (fun s : V => s 0)
    by fun_prop).contDiffOn⟩, fun _ _ => rfl⟩

/-- Step function of the trace, an isotropic energy that is not continuous. -/
def threshold (a : Mat) : ℝ := if 3 ≤ a.trace then 1 else 0

theorem threshold_isotropic : IsIsotropic threshold :=
  (isotropic_iff_representation _).mpr ⟨fun s => if 3 ≤ s 0 then 1 else 0, fun _ _ => rfl⟩

theorem threshold_no_smooth :
    ¬ ∃ W : V → ℝ, IsSpatialEnergy W ∧ Represents threshold W := by
  intro h
  have hs := smooth_axes ((smooth_isotropic_iff_representation _).mpr h).2
  let d (t : ℝ) : V := fun _ => t
  have hp : d 1 ∈ positive := fun _ => zero_lt_one
  have hc : ContinuousAt (onAxes threshold ∘ d) 1 :=
    (hs.contDiffAt (positive_open.mem_nhds hp)).continuousAt.comp
      (show ContinuousAt d 1 by unfold d; fun_prop)
  obtain ⟨δ, hd, hh⟩ := Metric.continuousAt_iff.mp hc 1 zero_lt_one
  have he : dist (1 - δ / 2) 1 < δ := by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hl : ¬ 3 ≤ (1 - δ / 2) + (1 - δ / 2) + (1 - δ / 2) := by linarith
  have hh' := hh he
  norm_num [Function.comp_def, onAxes, threshold, Matrix.trace, Fin.sum_univ_three, d,
    hl, Real.dist_eq] at hh'
  norm_num [show ¬ 3 * (δ / 2) ≤ 0 by linarith] at hh'

end LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial.Representation
