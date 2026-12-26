module

public import LeanSolid.Constitutive.Hyperelasticity.Ericksen.Spatial.Definitions
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FinCases
import LeanSolid.Constitutive.Hyperelasticity.RivlinInverseStrain
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
namespace LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial

open LeanSolid.Math LeanSolid.ContinuumMechanics
open LeanSolid.ContinuumMechanics.Hyperelasticity
open scoped ContDiff

variable {Ω U D : Set V} {χ ψ : V → V} {X x : V}
variable {W : V → ℝ} {c : V → Mat} {F : Mat}
open Filter
open scoped Topology Matrix

theorem reciprocal_involutive {q : V} (hq : 0 < q 2) :
    reciprocalTriple (reciprocalTriple q) = q := by
  funext i
  fin_cases i <;> simp [reciprocalTriple, hq.ne']

open scoped MatrixOrder Matrix.Norms.L2Operator in
theorem gram_of_posDef {a : Mat} (ha : a.PosDef) :
    ∃ G : Mat, 0 < jacobian G ∧ rightCauchyGreen G = a := by
  let G := CFC.sqrt a
  have hG : G.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have he : G * G = a := CFC.sqrt_mul_sqrt_self a ha.posSemidef.nonneg
  have hpd : G.PosDef := by
    apply hG.posDef_iff_det_ne_zero.mpr
    intro hz
    apply ha.det_pos.ne'
    rw [← he, Matrix.det_mul, hz, zero_mul]
  have ht : G.transpose = G := by
    simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hG.isHermitian
  exact ⟨G, hpd.det_pos, by rw [rightCauchyGreen, ht, he]⟩

theorem spatial_iff_smooth (W : V → ℝ) : IsSpatialEnergy W ↔ IsSmoothEnergy W := by
  constructor
  · rintro ⟨O, ho, hs, hw⟩
    exact ⟨O, ho, fun G hg => hs _ (rightCauchyGreen_posDef G hg.ne'), hw⟩
  · rintro ⟨O, ho, hs, hw⟩
    refine ⟨O, ho, ?_, hw⟩
    intro a ha
    obtain ⟨G, hg, rfl⟩ := gram_of_posDef ha
    exact hs G hg

theorem reciprocal_smooth :
    ContDiffOn ℝ ∞ reciprocalTriple {q : V | 0 < q 2} := by
  have hc (i : Fin 3) := (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) (n := ∞) i).contDiffOn
    (s := {q : V | 0 < q 2})
  have hn : ∀ q ∈ {q : V | 0 < q 2}, q 2 ≠ 0 := fun _ h => ne_of_gt h
  apply contDiffOn_pi.mpr
  intro i
  fin_cases i
  · exact (hc 1).div (hc 2) hn
  · exact (hc 0).div (hc 2) hn
  · exact contDiffOn_const.div (hc 2) hn

theorem spatial_comp (hw : IsSpatialEnergy W) :
    IsSpatialEnergy (W ∘ reciprocalTriple) := by
  obtain ⟨O, ho, hs, hd⟩ := hw
  have hp : IsOpen {q : V | 0 < q 2} := isOpen_lt continuous_const (continuous_apply _)
  refine ⟨_, reciprocal_smooth.continuousOn.isOpen_inter_preimage hp ho, ?_,
    hd.comp_inter reciprocal_smooth⟩
  intro a ha
  refine ⟨ha.det_pos, ?_⟩
  have ht : reciprocalTriple (principalInvariants a) = principalInvariants a⁻¹ :=
    (rivlin_reciprocal_invariants a ha.det_pos.ne').symm
  exact Set.mem_preimage.mpr (ht.symm ▸ hs _ ha.inv)

theorem spatial_of_comp (hw : IsSpatialEnergy (W ∘ reciprocalTriple)) :
    IsSpatialEnergy W := by
  obtain ⟨O, ho, hs, hd⟩ := spatial_comp hw
  have hp : IsOpen {q : V | 0 < q 2} := isOpen_lt continuous_const (continuous_apply _)
  refine ⟨_, ho.inter hp, fun a h => ⟨hs a h, h.det_pos⟩, ?_⟩
  apply (hd.mono Set.inter_subset_left).congr
  intro q hq
  simp only [Function.comp_apply, reciprocal_involutive hq.2]

theorem spatial_energy_iff (W : V → ℝ) :
    IsSpatialEnergy W ↔ IsSmoothEnergy (W ∘ reciprocalTriple) := by
  rw [← spatial_iff_smooth]
  exact ⟨spatial_comp, spatial_of_comp⟩

theorem material_energy_iff (W : V → ℝ) :
    IsSmoothEnergy W ↔ IsSpatialEnergy (W ∘ reciprocalTriple) := by
  rw [← spatial_iff_smooth]
  exact ⟨spatial_comp, spatial_of_comp⟩

theorem energy_smooth_at (hw : IsSpatialEnergy W) {a : Mat} (ha : a.PosDef) :
    ContDiffAt ℝ ∞ W (principalInvariants a) := by
  obtain ⟨O, ho, hs, hd⟩ := hw
  exact hd.contDiffAt (ho.mem_nhds (hs a ha))

end LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial
