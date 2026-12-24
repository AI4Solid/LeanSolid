module

public import LeanSolid.Constitutive.Hyperelasticity.Ericksen.Spatial.Classification
import LeanSolid.Constitutive.Hyperelasticity.Ericksen.Spatial.Reconstruction.Development
import LeanSolid.Math.Calculus.Theorems
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Constant spatial metrics and admissibility

The field is prescribed only on the open spatial domain. All derivative
comparisons use neighborhoods inside that domain. The scalar conclusion
for I₃ uses the first-order equations independently of matrix constancy.
-/

@[expose] public section

noncomputable section
namespace LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial.Classification

open LeanSolid.Math LeanSolid.ContinuumMechanics Filter
open scoped Topology

variable {D : Set V} {c : V → Mat} {a : Mat} {x : V}

/-- A field agreeing with a positive definite constant on D has the required regularity. -/
theorem metric_of_constant (ho : IsOpen D) (ha : a.PosDef) (he : ∀ y ∈ D, c y = a) :
    IsMetricOn D c := by
  refine ⟨ho, fun y hy => (he y hy).symm ▸ ha, ?_⟩
  intro i j
  apply (contDiffOn_const (c := a i j)).congr
  intro y hy
  rw [he y hy]

/-- Constancy on D alone suffices for all the curvature equations (2.4). -/
theorem flat_of_constant (ho : IsOpen D) (he : ∀ y ∈ D, c y = a) :
    IsFlatOn D c := by
  intro y hy i j k m
  have hnear : c =ᶠ[𝓝 y] fun _ => a := eventually_of_mem (ho.mem_nhds hy) he
  rw [Reconstruction.curvature_congr hnear]
  simp [paperCurvature, firstKind, partial_const]

/-- In (2.8) every flux divergence and every invariant gradient vanishes on D.
No differentiation of the energy is needed to cancel the two sums. -/
theorem residual_of_constant (ho : IsOpen D) (he : ∀ y ∈ D, c y = a)
    (hx : x ∈ D) (W : V → ℝ) : paperResidual W c x = 0 := by
  have hconst : c =ᶠ[𝓝 x] fun _ => a := eventually_of_mem (ho.mem_nhds hx) he
  have hflux (n : Fin 3) : tensorDivergence (fun y => fluxCoeff (c y) n) x = 0 := by
    have hnear : (fun y => fluxCoeff (c y) n) =ᶠ[𝓝 x] fun _ => fluxCoeff a n :=
      hconst.mono fun _ e => congrArg (fun b : Mat => fluxCoeff b n) e
    rw [divergence_congr hnear]
    funext i
    simp [tensorDivergence, partial_const]
  have hs (n : Fin 3) : coordinateGradient (fun y => principalInvariants (c y) n) x = 0 := by
    have hnear : (fun y => principalInvariants (c y) n) =ᶠ[𝓝 x]
        fun _ => principalInvariants a n :=
      hconst.mono fun _ e => congrArg (fun b : Mat => principalInvariants b n) e
    funext i
    rw [coordinateGradient_apply, partial_congr_at hnear, partial_const, Pi.zero_apply]
  simp only [paperResidual, hflux, hs, Matrix.mulVec_zero, smul_zero,
    Finset.sum_const_zero, add_zero]

/-- A positive definite constant metric is admissible on any open domain. -/
theorem admissible_of_constant (ho : IsOpen D) (ha : a.PosDef) (he : ∀ y ∈ D, c y = a) :
    IsAdmissibleOn D c :=
  ⟨metric_of_constant ho ha he, flat_of_constant ho he,
    fun W _ _ hy => residual_of_constant ho he hy W⟩

/-- Classification of independent spatial fields on a connected open domain. -/
theorem admissible_iff_constant (ho : IsOpen D) (hd : IsConnected D) :
    IsAdmissibleOn D c ↔ ∃ a : Mat, a.PosDef ∧ ∀ y ∈ D, c y = a := by
  refine ⟨admissible_constant hd, ?_⟩
  rintro ⟨a, ha, he⟩
  exact admissible_of_constant ho ha he

/-- The scalar conclusion after (3.3), directly from the determinant gradient.
It does not depend on the subsequent curvature contraction or matrix classification. -/
theorem invariant₃_constant (hd : IsConnected D) (h : IsAdmissibleOn D c) :
    ∃ d : ℝ, 0 < d ∧ ∀ y ∈ D, invariant₃ (c y) = d := by
  obtain ⟨d, he⟩ := constant_of_partials (f := fun y => invariant₃ (c y))
    ⟨h.1.1, hd⟩ (fun _ hy => det_diff h.1 hy)
    (fun _ hy k => congrFun (det_gradient_zero h hy) k)
  obtain ⟨y, hy⟩ := hd.nonempty
  refine ⟨d, ?_, he⟩
  rw [← he y hy]
  exact (h.1.2.1 y hy).det_pos

end LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial.Classification
