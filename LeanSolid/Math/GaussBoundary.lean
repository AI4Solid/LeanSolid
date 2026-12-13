module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.Calculus.ContDiff.Operations
public import LeanSolid.Math.Calculus.Theorems

/-! Directional boundary flux data shared by geometric constructions. -/
@[expose] public section
open MeasureTheory Set
noncomputable section
namespace LeanSolid.Math

variable {n : ℕ} {Ω : Set (Vector n)} {s : Measure (Vector n)}

/-- A common output of proofs of the directional divergence formula. -/
structure GaussBoundary (Ω : Set (Vector n)) (s : Measure (Vector n)) where
  normal : Vector n → Vector n
  gauss : ∀ (j : Fin n) (f : Vector n → ℝ), ContDiff ℝ 1 f →
    (∫ x in Ω, partialDeriv f j x) = ∫ x in frontier Ω, f x * normal x j ∂s
  finite : IsFiniteMeasure (s.restrict (frontier Ω))
  boundedNormal : ∀ j, ∀ᵐ x ∂s.restrict (frontier Ω), ‖normal x j‖ ≤ 1
  measurableNormal : ∀ j, AEStronglyMeasurable (fun x => normal x j) (s.restrict (frontier Ω))

variable (L : GaussBoundary Ω s)

private theorem continuousPartial {f : Vector n → ℝ} (hf : ContDiff ℝ 1 f) (j : Fin n) :
    Continuous (partialDeriv f j) :=
  (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const

private theorem bulkInt {f : Vector n → ℝ} (hf : Continuous f) (hb : Bornology.IsBounded Ω) :
    IntegrableOn f Ω :=
  (hf.continuousOn.integrableOn_compact hb.isCompact_closure).mono_set subset_closure

theorem GaussBoundary.green (hb : Bornology.IsBounded Ω) (j : Fin n)
    {f g : Vector n → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) :
    (∫ x in Ω, partialDeriv f j x * g x) + (∫ x in Ω, f x * partialDeriv g j x) =
      ∫ x in frontier Ω, f x * g x * L.normal x j ∂s := by
  have h := L.gauss j (fun x => f x * g x) (hf.mul hg)
  rw [partial_mul (hf.differentiable one_ne_zero) (hg.differentiable one_ne_zero),
    integral_add (f := fun x => partialDeriv f j x * g x) (g := fun x => f x * partialDeriv g j x)
      (bulkInt ((continuousPartial hf j).mul hg.continuous) hb)
      (bulkInt (hf.continuous.mul (continuousPartial hg j)) hb)] at h
  exact h

end LeanSolid.Math
