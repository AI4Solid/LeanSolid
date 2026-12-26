module

public import LeanSolid.Constitutive.Hyperelasticity.Ericksen.Spatial.Representation.Gluing
public import LeanSolid.Constitutive.Hyperelasticity.Ericksen.Spatial.Components
import LeanSolid.Constitutive.Hyperelasticity.Theorems
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Finite regularity of the energy on invariant neighborhoods -/

@[expose] public section

noncomputable section
namespace LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial.Representation.Finite

open LeanSolid.Math LeanSolid.ContinuumMechanics
open LeanSolid.ContinuumMechanics.Hyperelasticity
open scoped ContDiff Matrix.Norms.Operator Topology
open Filter

/-- Energy per reference volume that is `Cᵏ` in the invariants of `c = (F Fᵀ)⁻¹`, on an open set
containing all realizable invariants. -/
def SpatialLaw (k : ℕ) (W : V → ℝ) : Prop :=
  ∃ O : Set V, IsOpen O ∧
    (∀ a : Mat, a.PosDef → principalInvariants a ∈ O) ∧
    ContDiffOn ℝ k W O

/-- Energy per reference volume that is `Cᵏ` in the invariants of `C = Fᵀ F`, on an open set
containing all invariants with positive determinant of F. -/
def MaterialLaw (k : ℕ) (W : V → ℝ) : Prop :=
  ∃ U : Set V, IsOpen U ∧
    (∀ F : Mat, 0 < jacobian F → principalInvariants (rightCauchyGreen F) ∈ U) ∧
    ContDiffOn ℝ k W U

/-- Near the invariants s, the matrix energy E is a `Cᵏ` function of the principal invariants. -/
def LocalRep (k : ℕ) (E : Mat → ℝ) (s : V) : Prop :=
  ∃ (O : Set V) (W : V → ℝ), IsOpen O ∧ s ∈ O ∧ ContDiffOn ℝ k W O ∧
    ∀ a ∈ metrics, principalInvariants a ∈ O → E a = invariantEnergy W a

theorem SpatialLaw.lower {k n : ℕ} {W : V → ℝ} (hw : SpatialLaw k W) (hn : n ≤ k) :
    SpatialLaw n W := by
  obtain ⟨O, ho, hi, hd⟩ := hw
  exact ⟨O, ho, hi, hd.of_le (Nat.cast_le.mpr hn)⟩

theorem MaterialLaw.lower {k n : ℕ} {W : V → ℝ} (hw : MaterialLaw k W) (hn : n ≤ k) :
    MaterialLaw n W := by
  obtain ⟨O, ho, hi, hd⟩ := hw
  exact ⟨O, ho, hi, hd.of_le (Nat.cast_le.mpr hn)⟩

theorem spatial_finite {W : V → ℝ} (hw : IsSpatialEnergy W) (k : ℕ) :
    SpatialLaw k W := by
  obtain ⟨O, ho, hi, hd⟩ := hw
  exact ⟨O, ho, hi, hd.of_le (by simp)⟩

theorem material_finite {W : V → ℝ} (hw : IsSmoothEnergy W) (k : ℕ) :
    MaterialLaw k W := by
  obtain ⟨O, ho, hi, hd⟩ := hw
  exact ⟨O, ho, hi, hd.of_le (by simp)⟩

theorem SpatialLaw.at_metric {k : ℕ} {W : V → ℝ} (hw : SpatialLaw k W)
    {a : Mat} (ha : a.PosDef) : ContDiffAt ℝ k W (principalInvariants a) := by
  obtain ⟨O, ho, hi, hd⟩ := hw
  exact hd.contDiffAt (ho.mem_nhds (hi a ha))

theorem regular_of_rep {k : ℕ} {E : Mat → ℝ} {W : V → ℝ}
    (hw : SpatialLaw k W) (hr : Represents E W) :
    IsIsotropic E ∧ ContDiffOn ℝ k E metrics := by
  refine ⟨(isotropic_iff_representation E).mpr ⟨W, hr⟩, ?_⟩
  obtain ⟨O, _, hs, hd⟩ := hw
  exact (hd.comp (smooth_invariants.of_le (by simp)).contDiffOn
    (s := metrics) (fun _ ha => hs _ ha)).congr hr

theorem same_domain (k : ℕ) (W : V → ℝ) : SpatialLaw k W ↔ MaterialLaw k W := by
  constructor
  · rintro ⟨O, ho, hs, hw⟩
    exact ⟨O, ho, fun G hg => hs _ (rightCauchyGreen_posDef G hg.ne'), hw⟩
  · rintro ⟨O, ho, hs, hw⟩
    refine ⟨O, ho, ?_, hw⟩
    intro a ha
    obtain ⟨G, hg, rfl⟩ := gram_of_posDef ha
    exact hs G hg

theorem SpatialLaw.reciprocal {W : V → ℝ} {k : ℕ} (hw : SpatialLaw k W) :
    SpatialLaw k (W ∘ reciprocalTriple) := by
  obtain ⟨O, ho, hs, hd⟩ := hw
  have hp : IsOpen {q : V | 0 < q 2} := isOpen_lt continuous_const (continuous_apply _)
  refine ⟨_, reciprocal_smooth.continuousOn.isOpen_inter_preimage hp ho, ?_,
    hd.comp_inter (reciprocal_smooth.of_le (by simp))⟩
  intro a ha
  refine ⟨ha.det_pos, ?_⟩
  have ht : reciprocalTriple (principalInvariants a) = principalInvariants a⁻¹ :=
    (rivlin_reciprocal_invariants a ha.det_pos.ne').symm
  exact Set.mem_preimage.mpr (ht.symm ▸ hs _ ha.inv)

theorem reciprocal_iff (k : ℕ) (W : V → ℝ) :
    SpatialLaw k W ↔ MaterialLaw k (W ∘ reciprocalTriple) := by
  rw [← same_domain]
  refine ⟨SpatialLaw.reciprocal, fun hw => ?_⟩
  obtain ⟨O, ho, hs, hd⟩ := hw.reciprocal
  have hp : IsOpen {q : V | 0 < q 2} := isOpen_lt continuous_const (continuous_apply _)
  refine ⟨_, ho.inter hp, fun a h => ⟨hs a h, h.det_pos⟩, ?_⟩
  apply (hd.mono Set.inter_subset_left).congr
  intro q hq
  simp only [Function.comp_apply, reciprocal_involutive hq.2]

theorem finite_axes {k : ℕ} {E : Mat → ℝ} (he : ContDiffOn ℝ k E metrics) :
    ContDiffOn ℝ k (onAxes E) positive :=
  he.comp (smooth_diagonal.of_le (by simp)).contDiffOn fun _ hu => Matrix.PosDef.diagonal hu

theorem simple_local {k : ℕ} {E : Mat → ℝ}
    (hi : IsIsotropic E) (he : ContDiffOn ℝ k E metrics)
    {u : V} (hu : u ∈ positive) (hd : Function.Injective u) :
    LocalRep k E (elementary u) := by
  obtain ⟨O, g, ho, hs, hg, hpos, hr⟩ := elementary_local_section hu hd
  refine ⟨O, onAxes E ∘ g, ho, hs, (finite_axes he).comp (hg.of_le (by simp)) hpos, ?_⟩
  intro a ha hx
  have hD : Matrix.diagonal (g (principalInvariants a)) ∈ metrics :=
    Matrix.PosDef.diagonal (hpos hx)
  obtain ⟨Q, hQ, hQa⟩ := (invariants_eq_iff_rotation hD ha).mp (hr _ hx)
  exact (congrArg E hQa).trans (hi _ hD Q hQ)

end LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial.Representation.Finite
