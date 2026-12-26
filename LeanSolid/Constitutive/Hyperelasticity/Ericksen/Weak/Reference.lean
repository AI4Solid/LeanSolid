module

public import LeanSolid.Constitutive.Hyperelasticity.Ericksen.Weak.Harmonic
import LeanSolid.Math.Calculus.Theorems
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.NormNum

/-! Two material law tests and the affine classification at C¹ regularity. -/

@[expose] public section

noncomputable section
namespace LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen

open LeanSolid.Math LeanSolid.ContinuumMechanics
open MeasureTheory TopologicalSpace Set Filter
open LeanSolid.ContinuumMechanics.Hyperelasticity
open Spatial.Representation.Finite
open scoped ContDiff Distributions Convolution Topology Matrix Matrix.Norms.Operator

/-- The derivative retains the expected regularity in Cartesian matrix coordinates. -/
theorem deformationGradient_contDiffOn_succ {D : Set V} {χ : V → V} {n : ℕ∞ω}
    (ho : IsOpen D) (hχ : ContDiffOn ℝ (n + 1) χ D) :
    ContDiffOn ℝ n (deformationGradient χ) D := by
  intro x hx
  refine (Spatial.Reconstruction.matrix_smooth fun i j => ?_).contDiffWithinAt
  have h := (contDiffAt_pi.mp (hχ.contDiffAt (ho.mem_nhds hx))) i
  exact (h.fderiv_right (m := n) le_rfl).clm_apply (contDiffAt_const (c := (Pi.single j 1 : V)))

theorem weak_stress_locallyIntegrable {D : Set V} {A : V → Mat}
    (ho : IsOpen D) (hA : ContinuousOn A D) :
    ∀ i j, LocallyIntegrableOn (fun x => A x i j) D volume :=
  fun i j => ((Spatial.Reconstruction.entry i j).continuous.comp_continuousOn hA).locallyIntegrableOn
    ho.measurableSet

/-- Weak equilibrium of the deformation gradient gives one weak harmonic equation per row. -/
theorem contDiffOn_two_of_weak_gradient_balance {Ω : Set V} {χ : V → V}
    (ho : IsOpen Ω) (hχ : ContDiffOn ℝ 1 χ Ω)
    (he : IsWeakBalanceOn Ω (deformationGradient χ)) :
    ContDiffOn ℝ 2 χ Ω := by
  obtain ⟨_, hi, ht⟩ := he
  have htest := (weak_balance_iff_c1_tests ho hi).mp ⟨ho, hi, ht⟩
  apply contDiffOn_pi.mpr
  intro i
  refine contDiffOn_two_of_weak_harmonic ho (contDiffOn_pi.mp hχ i) fun φ => ?_
  let v : V → V := fun y => Pi.single i (φ y)
  have hv : tsupport v ⊆ tsupport φ := tsupport_comp_subset (by simp) φ
  let ψ : 𝓓^{1}(⟨Ω, ho⟩, V) :=
    ⟨v, contDiff_pi.mpr fun j => by
      by_cases h : i = j
      · subst j
        simpa [v] using φ.contDiff
      · simpa [v, Pi.single_eq_of_ne (Ne.symm h)] using contDiff_const (c := (0 : ℝ)),
      φ.hasCompactSupport.isCompact.of_isClosed_subset isClosed_closure hv, hv.trans φ.tsupport_subset⟩
  have heq (y : V) : contract (deformationGradient χ y) (deformationGradient ψ y) =
      coordinateGradient (fun X => χ X i) y ⬝ᵥ coordinateGradient φ y := by
    have hzero (k : Fin 3) (hk : k ≠ i) (j : Fin 3) : deformationGradient ψ y k j = 0 := by
      have h : (fun z => ψ z k) = fun _ => 0 := funext fun z => Pi.single_eq_of_ne hk _
      simp [deformationGradient, h, partial_const]
    have hi' (j : Fin 3) : deformationGradient ψ y i j = partialDeriv φ j y := by
      have h : (fun z => ψ z i) = φ := funext fun z => Pi.single_eq_same i _
      simp only [deformationGradient, Matrix.of_apply, h]
    unfold contract dotProduct
    rw [Finset.sum_eq_single i]
    · simp only [hi']
      rfl
    · intro k _ hk
      simp [hzero k hk]
    · simp
  simpa only [heq] using htest ψ

private theorem weak_gradient_of_first_test {Ω : Set V} {χ : V → V}
    (ho : IsOpen Ω) (hχ : ContDiffOn ℝ 1 χ Ω)
    (h₁ : IsWeakBalanceOn Ω (piolaField (fun q => q 0) χ)) :
    IsWeakBalanceOn Ω (deformationGradient χ) := by
  obtain ⟨_, _, ht⟩ := h₁
  have hf : ContinuousOn (deformationGradient χ) Ω :=
    (deformationGradient_contDiffOn_succ (n := 0) ho (by simpa using hχ)).continuousOn
  refine ⟨ho, weak_stress_locallyIntegrable ho hf, fun v => ?_⟩
  have hp (x : V) : piolaField (fun q => q 0) χ x = (2 : ℝ) • deformationGradient χ x := by
    simpa only [id_eq, one_smul] using piola_first_law χ x (hasDerivAt_id _)
  have he (x : V) : contract (piolaField (fun q => q 0) χ x) (deformationGradient v x) =
      2 * contract (deformationGradient χ x) (deformationGradient v x) := by
    simp only [hp, contract, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
  have hz := ht v
  simp_rw [he, integral_const_mul] at hz
  exact (mul_eq_zero.mp hz).resolve_left (by norm_num)

namespace FiniteTests

/-- Two polynomial weak balances force a single orientation-preserving affine placement. -/
theorem affine_of_two_weak_tests {Ω : Set V} {χ : V → V}
    (hΩ : IsBody Ω) (hχ : IsDeformationC1On Ω χ)
    (h₁ : IsWeakBalanceOn Ω (piolaField (fun q => q 0) χ))
    (h₂ : IsWeakBalanceOn Ω (piolaField (fun q => (q 0)^2 / 2) χ)) : IsAffineOn Ω χ := by
  have hχ₂ := contDiffOn_two_of_weak_gradient_balance hΩ.1 hχ.1
    (weak_gradient_of_first_test hΩ.1 hχ.1 h₁)
  have hF := deformationGradient_contDiffOn_succ (n := 1) hΩ.1 hχ₂
  have hq : ContDiffOn ℝ 1 (stretchSq χ) Ω := by
    intro x hx
    rw [show stretchSq χ = _ from funext (stretchSq_eq_sum χ)]
    exact (ContDiffAt.sum (f := fun p Y => (entry χ p Y)^2)
      (fun p _ => (entry_c1_of_contDiffAt (hχ₂.contDiffAt (hΩ.1.mem_nhds hx)) p).pow 2)
      ).contDiffWithinAt
  have hp₁ : piolaField (fun q => q 0) χ = fun X => (2 : ℝ) • deformationGradient χ X := by
    funext X
    simpa only [id_eq, one_smul] using piola_first_law χ X (hasDerivAt_id _)
  have hp₂ : piolaField (fun q => (q 0)^2 / 2) χ =
      fun X => (2 : ℝ) • (stretchSq χ X • deformationGradient χ X) := by
    funext X
    apply piola_first_law (φ := fun t => t ^ 2 / 2)
    have h := ((hasDerivAt_id (stretchSq χ X)).fun_pow 2).div_const 2
    convert h using 1 <;> simp [id]
  apply affine_of_two_tests_c2 hΩ ⟨hχ₂, hχ.2⟩
  · exact (weak_balance_iff_reference_equilibrium hΩ.1 (hp₁.symm ▸ hF.const_smul _)).mp h₁
  · exact (weak_balance_iff_reference_equilibrium hΩ.1 (hp₂.symm ▸ (hq.smul hF).const_smul _)).mp h₂

end FiniteTests

private theorem affine_is_weak_universal {Ω : Set V} {χ : V → V}
    (ho : IsOpen Ω) (hχ : IsAffineOn Ω χ) : IsWeakUniversalC2On Ω χ := by
  obtain ⟨A, b, _, hab⟩ := hχ
  intro W _
  apply weak_balance_of_constant_on ho (B := Hyperelasticity.firstPiolaStress (storedEnergy W) A)
  intro x hx
  rw [piolaField, gradient_of_affine_on ho hab hx]

namespace FiniteTests

/-- For a given C¹ placement the full weak law class is equivalent to two tests. -/
theorem weak_universal_c2_iff_two_tests {Ω : Set V} {χ : V → V}
    (hΩ : IsBody Ω) (hχ : IsDeformationC1On Ω χ) : IsWeakUniversalC2On Ω χ ↔
      IsWeakBalanceOn Ω (piolaField (fun q => q 0) χ) ∧
      IsWeakBalanceOn Ω (piolaField (fun q => (q 0)^2 / 2) χ) := by
  constructor
  · intro hu
    exact ⟨hu _ (material_finite material_tests_smooth.1 2),
      hu _ (material_finite material_tests_smooth.2 2)⟩
  · rintro ⟨h₁, h₂⟩
    exact affine_is_weak_universal hΩ.1 (affine_of_two_weak_tests hΩ hχ h₁ h₂)

end FiniteTests

/-- Ericksen's affine classification for C¹ placements under distributional balance. -/
theorem weak_universal_c2_iff_affine {Ω : Set V} {χ : V → V}
    (hΩ : IsBody Ω) (hχ : IsDeformationC1On Ω χ) :
    IsWeakUniversalC2On Ω χ ↔ IsAffineOn Ω χ := by
  constructor
  · intro hu
    obtain ⟨h₁, h₂⟩ := (FiniteTests.weak_universal_c2_iff_two_tests hΩ hχ).mp hu
    exact FiniteTests.affine_of_two_weak_tests hΩ hχ h₁ h₂
  · exact affine_is_weak_universal hΩ.1

/-- Every weakly universal C¹ placement is smooth on the reference domain. -/
theorem contDiffOn_infty_of_weak_universal_c2 {Ω : Set V} {χ : V → V}
    (ho : IsOpen Ω) (hχ : IsDeformationC1On Ω χ) (hu : IsWeakUniversalC2On Ω χ) :
    ContDiffOn ℝ ∞ χ Ω := by
  intro X hx
  obtain ⟨r, hr, hs⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hx)
  have hB : IsBody (Metric.ball X r) := ⟨Metric.isOpen_ball, Metric.isConnected_ball hr⟩
  have hl : IsDeformationC1On (Metric.ball X r) χ := ⟨hχ.1.mono hs, fun Y hy => hχ.2 Y (hs hy)⟩
  have hU : IsWeakUniversalC2On (Metric.ball X r) χ :=
    fun W hw => weak_balance_mono (hu W hw) hB.1 hs
  obtain ⟨A, b, _, hAffine⟩ := (weak_universal_c2_iff_affine hB hl).mp hU
  let L : V →L[ℝ] V := A.toLin'.toContinuousLinearMap
  have hd : ContDiffAt ℝ ∞ (fun Y => L Y + b) X := L.contDiff.contDiffAt.add contDiffAt_const
  exact (hd.congr_of_eventuallyEq
    (eventually_of_mem (Metric.ball_mem_nhds X hr) (fun Y hY => hAffine Y hY))).contDiffWithinAt

end LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen
end
