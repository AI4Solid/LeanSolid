module

public import LeanSolid.Elastostatics.Eshelby.BackgroundWork
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

/-! # Surface flux by oriented Cartesian sections of a bounded region -/

@[expose] public section
namespace LeanSolid.Elastostatics.Eshelby
open LeanSolid.Math LeanSolid.ContinuumMechanics MeasureTheory
open scoped Function

/-- Each coordinate line cuts the region into finitely many disjoint
intervals, except for a null set of transverse coordinates. No convexity
or common bound on the number of intervals is required. -/
structure AxialSections (s : Set (Vector 3)) where
  cuts : Fin 3 → Vector 2 → Finset (ℝ × ℝ)
  valid : ∀ i : Fin 3, ∀ᵐ y : Vector 2,
    {t : ℝ | i.insertNth t y ∈ s} = ⋃ p ∈ cuts i y, Set.Ioo p.1 p.2 ∧
    (∀ p ∈ cuts i y, p.1 ≤ p.2) ∧
    Set.Pairwise (↑(cuts i y)) (Disjoint on fun p : ℝ × ℝ => Set.Ioo p.1 p.2)

variable {s : Set (Vector 3)}

/-- Sum of upper minus lower endpoint values, integrated over projected area. -/
noncomputable def AxialSections.flux (S : AxialSections s) (w : Vector 3 → Vector 3) : ℝ :=
  ∑ i : Fin 3, ∫ y : Vector 2, ∑ p ∈ S.cuts i y,
    (w (i.insertNth p.2 y) i - w (i.insertNth p.1 y) i)

private theorem axial_integral (ms : MeasurableSet s) (i : Fin 3)
    (f : Vector 3 → ℝ) (hf : IntegrableOn f s) :
    (∫ x in s, f x) =
      ∫ y : Vector 2, ∫ t in {t : ℝ | i.insertNth t y ∈ s}, f (i.insertNth t y) := by
  let E := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) i).symm
  let F := s.indicator f
  have he : MeasurePreserving E := (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) i).symm _
  have hi : Integrable (fun p => F (E p)) :=
    (he.integrable_comp_emb E.measurableEmbedding).mpr (hf.integrable_indicator ms)
  rw [← integral_indicator ms, ← he.integral_comp' F, Measure.volume_eq_prod, integral_prod_symm _ hi]
  apply integral_congr_ae
  filter_upwards with y
  have hm : Measurable (fun t : ℝ => E (t, y)) :=
    E.measurable.comp (measurable_id.prodMk measurable_const)
  have ha : MeasurableSet {t : ℝ | i.insertNth t y ∈ s} := hm ms
  rw [← integral_indicator ha]
  rfl

private theorem axial_derivative (i : Fin 3) (y : Vector 2) (t : ℝ) :
    HasDerivAt (fun r : ℝ => (i.insertNth r y : Vector 3)) (Pi.single i (1 : ℝ)) t := by
  have he : (fun r : ℝ => (i.insertNth r y : Vector 3)) =
      fun r : ℝ => i.insertNth 0 y + r • (Pi.single i (1 : ℝ) : Vector 3) := by
    funext r j
    refine i.succAboveCases ?_ (fun k => ?_) j
    · simp
    · simp
  rw [he]
  simpa only [id_eq, one_smul] using
    ((hasDerivAt_id t).smul_const (Pi.single i (1 : ℝ) : Vector 3)).const_add (i.insertNth 0 y)

theorem AxialSections.integral_partial (S : AxialSections s) (ms : MeasurableSet s)
    (i : Fin 3) (f : Vector 3 → ℝ) (hf : ContDiff ℝ 1 f)
    (hi : IntegrableOn (partialDeriv f i) s) :
    (∫ x in s, partialDeriv f i x) =
      ∫ y : Vector 2, ∑ p ∈ S.cuts i y, (f (i.insertNth p.2 y) - f (i.insertNth p.1 y)) := by
  rw [axial_integral ms i _ hi]
  apply integral_congr_ae
  filter_upwards [S.valid i] with y hy
  let g := fun t : ℝ => partialDeriv f i (i.insertNth t y)
  have hc : Continuous g := ((hf.continuous_fderiv one_ne_zero).comp
    (continuous_iff_continuousAt.mpr fun t => (axial_derivative i y t).continuousAt)).clm_apply
      continuous_const
  rw [hy.1, integral_biUnion_finset _ (fun _ _ => measurableSet_Ioo) hy.2.2
    (fun _ _ => hc.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (hy.2.1 p hp)]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t => f (i.insertNth t y))
    (fun t _ => (hf.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t
      (axial_derivative i y t)) (hc.intervalIntegrable _ _)

theorem AxialSections.integral_divergence (S : AxialSections s) (ms : MeasurableSet s)
    (hs : Bornology.IsBounded s) (w : Vector 3 → Vector 3)
    (hw : ∀ i, ContDiff ℝ 1 (fun x => w x i)) :
    (∫ x in s, spatialDivergence w x) = S.flux w := by
  let f (i : Fin 3) := partialDeriv (fun x => w x i) i
  have hi (i : Fin 3) : IntegrableOn (f i) s := by
    have hc : Continuous (f i) :=
      ((hw i).continuous_fderiv one_ne_zero).clm_apply continuous_const
    exact (hc.continuousOn.integrableOn_compact hs.isCompact_closure).mono_set subset_closure
  change (∫ x in s, ∑ i, f i x) = _
  rw [integral_finsetSum _ (fun i _ => hi i)]
  exact Finset.sum_congr rfl fun i _ => S.integral_partial ms i _ (hw i) (hi i)

end LeanSolid.Elastostatics.Eshelby
