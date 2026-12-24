module

public import LeanSolid.Constitutive.Hyperelasticity.Ericksen.SurfaceTraction
public import LeanSolid.Constitutive.Hyperelasticity.Ericksen.Spatial.Classification.SquareRoot
public import LeanSolid.Constitutive.Hyperelasticity.Ericksen.Spatial.Homogeneity
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.NormNum

/-! The spatial necessity argument from surface work through Ericksen’s square root. -/

@[expose] public section

noncomputable section

open LeanSolid.Math LeanSolid.ContinuumMechanics
open LeanSolid.ContinuumMechanics.Hyperelasticity
open MeasureTheory Filter
open scoped ContDiff Matrix Matrix.Norms.Operator Topology

namespace LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial.Classification

/-- Ericksen's square-root argument makes an admissible metric constant on a connected domain. -/
theorem admissible_constant_via_inverseMetricSqrt {D : Set V} {c : V → Mat}
    (hd : IsConnected D) (h : IsAdmissibleOn D c) :
    ∃ a : Mat, a.PosDef ∧ ∀ x ∈ D, c x = a := by
  have hz (x : V) (hx : x ∈ D) (i : Fin 3) :
      Reconstruction.matrixPartial c i x = 0 := by
    rw [Reconstruction.compatibility h.1 hx]
    ext j k
    simp only [Matrix.add_apply, Matrix.transpose_apply, Reconstruction.lower,
      Matrix.of_apply, firstKind_zero_via_inverseMetricSqrt h hx, add_zero, Matrix.zero_apply]
  obtain ⟨a, ha⟩ := Reconstruction.matrix_constant h.1.1 hd
    (fun x hx => (Reconstruction.metric_c2 h.1 hx).differentiableAt (by norm_num)) hz
  obtain ⟨x, hx⟩ := hd.nonempty
  exact ⟨a, (ha x hx) ▸ h.1.2.1 x hx, ha⟩

end LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial.Classification

namespace LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial

open Representation.Finite

private theorem spatialStress_contDiffOn_of_spatialLaw_two {D : Set V} {c : V → Mat} {W : V → ℝ}
    (hc : IsMetricOn D c) (hw : SpatialLaw 2 W) :
    ContDiffOn ℝ 1 (spatialStress W c) D := by
  intro x hx
  apply ContDiffAt.contDiffWithinAt
  have hc1 : ContDiffAt ℝ 1 c x := (Reconstruction.metric_c2 hc hx).of_le (by simp)
  have hinvariants : ContDiffAt ℝ 1 (fun y => principalInvariants (c y)) x :=
    (Representation.smooth_invariants.of_le (by simp)).contDiffAt.comp x hc1
  have htrace : ContDiffAt ℝ 1 (fun y => (c y).trace) x :=
    (contDiffAt_apply ℝ (fun _ : Fin 3 => ℝ) 0 _).comp x hinvariants
  have hdet : ContDiffAt ℝ 1 (fun y => invariant₃ (c y)) x :=
    (contDiffAt_apply ℝ (fun _ : Fin 3 => ℝ) 2 _).comp x hinvariants
  have hdensity : ContDiffAt ℝ 1 (fun y => densityRatio (c y)) x :=
    hdet.sqrt (hc.2.1 x hx).det_pos.ne'
  have hentry (i j : Fin 3) : ContDiffAt ℝ 1 (fun y => c y i j) x :=
    (Reconstruction.entry i j).contDiff.contDiffAt.comp x hc1
  have htranspose : ContDiffAt ℝ 1 (fun y => (c y).transpose) x :=
    Reconstruction.matrix_smooth fun i j => hentry j i
  have hadjugate : ContDiffAt ℝ 1 (fun y => (c y).adjugate.transpose) x := by
    apply Reconstruction.matrix_smooth
    intro i j
    simp only [Matrix.transpose_apply, Matrix.adjugate_fin_succ_eq_det_submatrix,
      Matrix.det_fin_two, Matrix.submatrix_apply]
    exact contDiffAt_const.mul
      (((hentry _ _).mul (hentry _ _)).sub ((hentry _ _).mul (hentry _ _)))
  have hflux (n : Fin 3) : ContDiffAt ℝ 1 (fun y => fluxCoeff (c y) n) x := by
    have hgradient : ContDiffAt ℝ 1 (fun y => invariantGradient (c y) (Pi.single n 1)) x := by
      unfold invariantGradient
      exact (contDiffAt_const.add
        (((htrace.smul (contDiffAt_const (c := (1 : Mat)))).sub htranspose).const_smul _)).add
        (hadjugate.const_smul _)
    exact hdensity.smul (hgradient.mul hc1)
  have hpartial (n : Fin 3) :
      ContDiffAt ℝ 1 (fun y => partialDeriv W n (principalInvariants (c y))) x := by
    have hp : ContDiffAt ℝ 1 (partialDeriv W n) (principalInvariants (c x)) :=
      ((hw.at_metric (hc.2.1 x hx)).fderiv_right (m := 1) (by norm_num)).clm_apply
        (contDiffAt_const (c := (Pi.single n 1 : V)))
    exact hp.comp x hinvariants
  have hsum : ContDiffAt ℝ 1 (fun y => ∑ n : Fin 3,
      partialDeriv W n (principalInvariants (c y)) • fluxCoeff (c y) n) x :=
    ContDiffAt.sum fun n _ => (hpartial n).smul (hflux n)
  apply (hsum.const_smul (-2 : ℝ)).congr_of_eventuallyEq
  filter_upwards [hc.1.mem_nhds hx] with y hy
  exact stress_c1 (hc.2.1 y hy) (hw.lower (by decide : 1 ≤ 2))

end LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial

namespace LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial.Homogeneity

open Representation.Finite

/-- Current surface work implies an affine deformation by the spatial square-root argument. -/
theorem affine_of_spatial_surface_tractions_via_inverseMetricSqrt
    {Ω : Set V} {s : Measure V} {χ ψ : V → V}
    (hΩ : IsBody Ω) (hχ : IsDeformationOn Ω χ) (hp : IsInverseChart Ω χ ψ)
    (h : ∀ W : V → ℝ, SpatialLaw 2 W →
      ∃ t : V → V, IsSurfaceTractionBalanceOn (χ '' Ω) s
        (spatialStress W (spatialMetric ψ)) t) :
    IsAffineOn Ω χ := by
  obtain ⟨hc, hf⟩ := metric_regular_flat hχ hp
  have hadm : IsAdmissibleOn (χ '' Ω) (spatialMetric ψ) := by
    refine ⟨hc, hf, fun W hw => ?_⟩
    have hw2 := spatial_finite hw 2
    obtain ⟨t, ht⟩ := h W hw2
    exact (spatial_equilibrium_iff_residual hc hw).mp
      (zero_divergence_of_surface_traction_balance hc.1
        (spatialStress_contDiffOn_of_spatialLaw_two hc hw2) ht)
  exact (chart_constant_iff_affine hΩ.2 hχ hp).mp
    (Classification.admissible_constant_via_inverseMetricSqrt
      (hΩ.2.image χ hχ.1.continuousOn) hadm)

end LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial.Homogeneity

end
