module

public import LeanSolid.Constitutive.Hyperelasticity.Ericksen.Spatial.Representation.Finite.Sharpness
import LeanSolid.Constitutive.Hyperelasticity.Theorems
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Sharp uniform losses and a law with only two derivatives -/

@[expose] public section

noncomputable section
namespace LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial.Representation.Finite

open LeanSolid.Math LeanSolid.ContinuumMechanics
open LeanSolid.ContinuumMechanics.Hyperelasticity
open scoped ContDiff Matrix.Norms.Operator Topology
open Filter

theorem SpatialLaw.localRep {k : ℕ} {W : V → ℝ} {E : Mat → ℝ}
    (hw : SpatialLaw k W) (hr : Represents E W) {a : Mat} (ha : a.PosDef) :
    LocalRep k E (principalInvariants a) := by
  obtain ⟨O, ho, hx, hd⟩ := hw
  exact ⟨O, W, ho, hx a ha, hd, fun b hb _ => hr b hb⟩

theorem five_not_two :
    ∃ E : Mat → ℝ, IsIsotropic E ∧ ContDiff ℝ 5 E ∧
      ¬ ∃ W : V → ℝ, SpatialLaw 2 W ∧ Represents E W := by
  obtain ⟨E, hi, he, h⟩ := triple_sharp 2 (by decide)
  refine ⟨E, hi, by simpa using he, ?_⟩
  rintro ⟨W, hw, hr⟩
  exact h (hw.localRep hr Matrix.PosDef.one)

theorem two_not_one :
    ∃ E : Mat → ℝ, IsIsotropic E ∧ ContDiff ℝ 2 E ∧
      ¬ ∃ W : V → ℝ, SpatialLaw 1 W ∧ Represents E W := by
  obtain ⟨E, hi, he, h⟩ := triple_sharp 1 le_rfl
  refine ⟨E, hi, by simpa using he, ?_⟩
  rintro ⟨W, hw, hr⟩
  exact h (hw.localRep hr Matrix.PosDef.one)

theorem floor_sharp (r : ℕ) :
    ∃ E : Mat → ℝ, IsIsotropic E ∧ ContDiff ℝ r E ∧
      ¬ ∃ W : V → ℝ, SpatialLaw (r / 3 + 1) W ∧ Represents E W := by
  obtain ⟨E, hi, he, h⟩ := triple_sharp (r / 3 + 1) (by omega)
  refine ⟨E, hi, he.of_le (Nat.cast_le.mpr (by omega)), ?_⟩
  rintro ⟨W, hw, hr⟩
  exact h (hw.localRep hr Matrix.PosDef.one)

/-- The diagonal line through the identity eigenvalues, parameterized by the excess trace. -/
def traceLine (t : ℝ) : V := fun _ => 1 + t/3

theorem trace_line (t : ℝ) :
    onAxes (invariantEnergy (tracePower (5/2))) (traceLine t) = |t| ^ (5/2 : ℝ) := by
  have he : principalInvariants (Matrix.diagonal (traceLine t)) 0 - 3 = t := by
    change (Matrix.diagonal (traceLine t)).trace - 3 = _
    simp [Matrix.trace, traceLine]
    ring
  simp only [onAxes, invariantEnergy, tracePower, he]

theorem two_without_three :
    ∃ (E : Mat → ℝ) (W : V → ℝ), SpatialLaw 2 W ∧ Represents E W ∧
      ¬ ContDiffOn ℝ 3 E metrics := by
  let W := tracePower (5/2)
  refine ⟨invariantEnergy W, W, ⟨Set.univ, isOpen_univ, fun _ _ => trivial,
    (tracePower_regular (k := 2) (p := 5/2) (by norm_num)).contDiffOn⟩,
    fun _ _ => rfl, ?_⟩
  intro he
  have h0 : traceLine 0 ∈ positive := fun i => by norm_num [traceLine]
  have hl : ContDiff ℝ 3 traceLine := contDiff_pi.mpr fun _ => by unfold traceLine; fun_prop
  have hg := ((finite_axes (k := 3) he).contDiffAt (positive_open.mem_nhds h0)).comp
    0 hl.contDiffAt
  refine no_power (k := 3) (p := 5/2) hg (by norm_num) (by norm_num) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (trace_line t).trans (by rw [abs_of_pos (show 0 < t from ht)])

end LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial.Representation.Finite
