module

public import LeanSolid.Constitutive.Hyperelasticity.Ericksen.Spatial.Balance
import LeanSolid.Constitutive.Hyperelasticity.Theorems
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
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

theorem piola_twice (W : V → ℝ) (hF : 0 < jacobian F) :
    firstPiolaStress (storedEnergy ((W ∘ reciprocalTriple) ∘ reciprocalTriple)) F =
      firstPiolaStress (storedEnergy W) F := by
  ext i j
  let p := fun t : ℝ => F + t • Matrix.single i j (1 : ℝ)
  have hd : HasTensorDerivative p (Matrix.single i j 1) := by
    intro k l
    change HasDerivAt (fun t : ℝ => F k l + t * Matrix.single i j 1 k l) _ _
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const
      (Matrix.single i j (1 : ℝ) k l)).const_add (F k l)
  change deriv (fun t => storedEnergy ((W ∘ reciprocalTriple) ∘ reciprocalTriple) (p t)) 0 =
    deriv (fun t => storedEnergy W (p t)) 0
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [path_positive hF (by simp [p]) hd] with t ht
  have hq : 0 < principalInvariants (rightCauchyGreen (p t)) 2 :=
    (rightCauchyGreen_posDef _ ht.ne').det_pos
  simp only [storedEnergy, invariantEnergy, Function.comp_apply, reciprocal_involutive hq]

theorem equilibrium_congr {P Q : V → Mat} (he : Set.EqOn P Q U)
    (hb : IsReferenceEquilibriumOn U P 0) : IsReferenceEquilibriumOn U Q 0 := by
  refine ⟨hb.1, fun i j => (hb.2.1 i j).congr (fun y hy =>
    congrArg (fun A : Mat => A i j) (he hy).symm), ?_⟩
  intro y hy
  have hd : tensorDivergence Q y = tensorDivergence P y := by
    funext i
    apply Finset.sum_congr rfl
    intro j _
    apply partial_congr_at
    filter_upwards [hb.1.mem_nhds hy] with z hz
    rw [he hz]
  rw [hd]
  exact hb.2.2 y hy

theorem universal_iff_admissible_chart (hχ : IsDeformationOn U χ) (hp : IsInverseChart U χ ψ) :
    IsUniversalOn U χ ↔ IsAdmissibleOn (χ '' U) (spatialMetric ψ) := by
  have hc := metric_regular_flat hχ hp
  constructor
  · intro hu
    refine ⟨hc.1, hc.2, ?_⟩
    intro W hw
    exact (spatial_equilibrium_iff_residual hc.1 hw).mp
      ((equilibrium_iff hχ hp hw).mp (hu _ ((spatial_energy_iff W).mp hw)))
  · intro ha W hw
    have ht := (material_energy_iff W).mp hw
    have he := (spatial_equilibrium_iff_residual hc.1 ht).mpr (ha.2.2 _ ht)
    apply equilibrium_congr _ ((equilibrium_iff hχ hp ht).mpr he)
    exact fun Y hy => piola_twice W (hχ.2 Y hy)

theorem restrict_deformation (hχ : IsDeformationOn Ω χ) (hs : U ⊆ Ω) :
    IsDeformationOn U χ :=
  ⟨hχ.1.mono hs, fun Y hy => hχ.2 Y (hs hy)⟩

theorem restrict_universal (hu : IsUniversalOn Ω χ) (hs : U ⊆ Ω) (ho : IsOpen U) :
    IsUniversalOn U χ := by
  intro W hw
  have he := hu W hw
  exact ⟨ho, fun i j => (he.2.1 i j).mono hs, fun Y hy => he.2.2 Y (hs hy)⟩

theorem universal_of_cover (ho : IsOpen Ω)
    (hl : ∀ X ∈ Ω, ∃ U : Set V, X ∈ U ∧ IsOpen U ∧ IsUniversalOn U χ) :
    IsUniversalOn Ω χ := by
  intro W hw
  refine ⟨ho, ?_, ?_⟩
  · intro i j Y hy
    obtain ⟨S, hs, hS, hu⟩ := hl Y hy
    exact (((hu W hw).2.1 i j).differentiableAt (hS.mem_nhds hs)).differentiableWithinAt
  · intro Y hy
    obtain ⟨S, hs, _, hu⟩ := hl Y hy
    exact (hu W hw).2.2 Y hs

theorem universal_iff_locally_admissible (hΩ : IsBody Ω) (hχ : IsDeformationOn Ω χ) :
    IsUniversalOn Ω χ ↔ IsLocallyAdmissible Ω χ := by
  constructor
  · intro hu
    refine ⟨inverse_cover hΩ.1 hχ, ?_⟩
    intro S hs f hf
    exact (universal_iff_admissible_chart (restrict_deformation hχ hs) hf).mp
      (restrict_universal hu hs hf.1)
  · intro ha
    apply universal_of_cover hΩ.1
    intro Y hy
    obtain ⟨S, hs, hY, f, hf⟩ := ha.1 Y hy
    exact ⟨S, hY, hf.1, (universal_iff_admissible_chart (restrict_deformation hχ hs) hf).mpr
      (ha.2 S hs f hf)⟩

theorem universal_iff_admissible_image (hΩ : IsBody Ω) (hχ : IsDeformationOn Ω χ)
    (hi : Set.InjOn χ Ω) :
    IsUniversalOn Ω χ ↔
      IsAdmissibleOn (χ '' Ω) (spatialMetric (Function.invFunOn χ Ω)) := universal_iff_admissible_chart hχ (inverse_chart_of_injOn hΩ.1 hχ hi)

theorem affine_injOn (ha : IsAffineOn Ω χ) : Set.InjOn χ Ω := by
  obtain ⟨A, b, hA, he⟩ := ha
  intro Y hy Z hz h
  rw [he Y hy, he Z hz] at h
  have hi := (Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr hA.ne')
  exact Matrix.mulVec_injective_of_isUnit hi (add_right_cancel h)

theorem universal_iff_exists_admissible_inverse (hΩ : IsBody Ω) (hχ : IsDeformationOn Ω χ) :
    IsUniversalOn Ω χ ↔
      ∃ ψ, IsInverseChart Ω χ ψ ∧ IsAdmissibleOn (χ '' Ω) (spatialMetric ψ) := by
  constructor
  · intro hu
    have hi := affine_injOn ((universal_iff_affine hΩ hχ).mp hu)
    exact ⟨Function.invFunOn χ Ω, inverse_chart_of_injOn hΩ.1 hχ hi,
      (universal_iff_admissible_image hΩ hχ hi).mp hu⟩
  · rintro ⟨f, hf, ha⟩
    exact (universal_iff_admissible_chart hχ hf).mpr ha

end LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial
