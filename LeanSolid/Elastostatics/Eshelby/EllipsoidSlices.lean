module

public import LeanSolid.Elastostatics.Eshelby.Ellipsoid
public import LeanSolid.Math.Calculus.Definitions
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.Linarith

/-! # Main-axis sections of an ellipsoid -/

@[expose] public section

namespace LeanSolid.Elastostatics.Eshelby

open LeanSolid.Math MeasureTheory

/-- The remaining squared normalized radius after fixing the transverse
coordinates of a line parallel to the principal axis `i`. -/
noncomputable def Ellipsoid.sliceBudget (e : Ellipsoid) (i : Fin 3) (y : Vector 3) : ℝ :=
  1 - ∑ j ∈ Finset.univ.erase i, e.normalized y j ^ 2

theorem Ellipsoid.normalized_sq_sum_update (e : Ellipsoid) (i : Fin 3)
    (y : Vector 3) (t : ℝ) :
    (∑ j, e.normalized (Function.update y i (e.center i + t)) j ^ 2) =
      (t / e.semiaxis i) ^ 2 + (1 - e.sliceBudget i y) := by
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  have h : (∑ j ∈ Finset.univ.erase i,
      e.normalized (Function.update y i (e.center i + t)) j ^ 2) =
      ∑ j ∈ Finset.univ.erase i, e.normalized y j ^ 2 := by
    apply Finset.sum_congr rfl
    intro j hj
    simp only [Ellipsoid.normalized, Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [h]
  simp only [Ellipsoid.normalized, Function.update_self, add_sub_cancel_left,
    Ellipsoid.sliceBudget, sub_sub_cancel]
  exact add_comm _ _

/-- Both projected graph endpoints lie on the unit level of the squared
normalized radius. -/
theorem Ellipsoid.normalized_sq_sum_sliceEndpoints (e : Ellipsoid) (i : Fin 3)
    (y : Vector 3) (h : 0 ≤ e.sliceBudget i y) :
    let r := e.semiaxis i * Real.sqrt (e.sliceBudget i y)
    (∑ j, e.normalized (Function.update y i (e.center i + r)) j ^ 2) = 1 ∧
    (∑ j, e.normalized (Function.update y i (e.center i - r)) j ^ 2) = 1 := by
  intro r
  have hr : r / e.semiaxis i = Real.sqrt (e.sliceBudget i y) := by
    dsimp only [r]
    field_simp [(e.semiaxis_pos i).ne']
  constructor
  · rw [e.normalized_sq_sum_update, hr, Real.sq_sqrt h]
    ring
  · rw [sub_eq_add_neg, e.normalized_sq_sum_update, neg_div, neg_sq, hr, Real.sq_sqrt h]
    ring

/-- The axial component of the outward gradient of the squared normalized
radius, evaluated along a centered axial slice. -/
theorem Ellipsoid.hasDerivAt_normalized_sq_sum_slice (e : Ellipsoid) (i : Fin 3)
    (y : Vector 3) (t : ℝ) :
    HasDerivAt (fun s : ℝ => ∑ j, e.normalized (Function.update y i (e.center i + s)) j ^ 2)
      (2 * t / (e.semiaxis i) ^ 2) t := by
  simp_rw [e.normalized_sq_sum_update]
  have hlin : HasDerivAt (fun s : ℝ => s / e.semiaxis i) (1 / e.semiaxis i) t :=
    (hasDerivAt_id t).div_const _
  have hd := (hlin.pow 2).add_const (1 - e.sliceBudget i y)
  have he : (2 : ℝ) * (t / e.semiaxis i) * (1 / e.semiaxis i) =
      2 * t / e.semiaxis i ^ 2 := by
    field_simp [(e.semiaxis_pos i).ne']
  simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one, he] at hd
  with_unfolding_all exact hd

/-- The outward defining gradient points toward increasing axial coordinate
on the upper graph and decreasing axial coordinate on the lower graph. -/
theorem Ellipsoid.sliceEndpoint_deriv_signs (e : Ellipsoid) (i : Fin 3)
    (y : Vector 3) (h : 0 < e.sliceBudget i y) :
    let r := e.semiaxis i * Real.sqrt (e.sliceBudget i y)
    let q := fun t : ℝ => ∑ j, e.normalized (Function.update y i (e.center i + t)) j ^ 2
    0 < deriv q r ∧ deriv q (-r) < 0 := by
  intro r q
  have hr : 0 < r := mul_pos (e.semiaxis_pos i) (Real.sqrt_pos.2 h)
  have hd (t : ℝ) : deriv q t = 2 * t / (e.semiaxis i) ^ 2 :=
    (e.hasDerivAt_normalized_sq_sum_slice i y t).deriv
  have hden : 0 < (e.semiaxis i) ^ 2 := pow_pos (e.semiaxis_pos i) _
  rw [hd, hd]
  exact ⟨div_pos (mul_pos (by norm_num) hr) hden,
    div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) (neg_neg_of_pos hr)) hden⟩

/-- An axial slice with positive remaining radius is exactly the interval
between its two surface endpoints. -/
theorem Ellipsoid.mem_interior_update_iff (e : Ellipsoid) (i : Fin 3)
    (y : Vector 3) (t : ℝ) (h : 0 < e.sliceBudget i y) :
    Function.update y i (e.center i + t) ∈ e.interior ↔
      |t| < e.semiaxis i * Real.sqrt (e.sliceBudget i y) := by
  change (∑ j, e.normalized (Function.update y i (e.center i + t)) j ^ 2) < 1 ↔ _
  rw [e.normalized_sq_sum_update]
  have hsq : (t / e.semiaxis i) ^ 2 + (1 - e.sliceBudget i y) < 1 ↔
      (t / e.semiaxis i) ^ 2 < (Real.sqrt (e.sliceBudget i y)) ^ 2 := by
    rw [Real.sq_sqrt h.le]
    constructor <;> intro ht <;> linarith
  rw [hsq, sq_lt_sq, abs_of_nonneg (Real.sqrt_nonneg _), abs_div,
    abs_of_pos (e.semiaxis_pos i), div_lt_iff₀ (e.semiaxis_pos i), mul_comm]

/-- Lines with nonpositive remaining radius have empty open slices. -/
theorem Ellipsoid.not_mem_interior_update_of_sliceBudget_nonpos (e : Ellipsoid)
    (i : Fin 3) (y : Vector 3) (t : ℝ) (h : e.sliceBudget i y ≤ 0) :
    Function.update y i (e.center i + t) ∉ e.interior := by
  change ¬ (∑ j, e.normalized (Function.update y i (e.center i + t)) j ^ 2) < 1
  rw [e.normalized_sq_sum_update]
  linarith [sq_nonneg (t / e.semiaxis i)]

/-- The Cartesian partial derivative integrated along an axial slice is the
upper endpoint value minus the lower endpoint value. -/
theorem Ellipsoid.integral_partialDeriv_slice (e : Ellipsoid) (i : Fin 3)
    (y : Vector 3) (f : Vector 3 → ℝ) (hf : ContDiff ℝ 1 f)
    (h : 0 < e.sliceBudget i y) :
    let r := e.semiaxis i * Real.sqrt (e.sliceBudget i y)
    let p := fun t : ℝ => Function.update y i (e.center i + t)
    (∫ t in {t | p t ∈ e.interior}, partialDeriv f i (p t)) = f (p r) - f (p (-r)) := by
  intro r p
  have hr : 0 ≤ r := mul_nonneg (e.semiaxis_pos i).le (Real.sqrt_nonneg _)
  have hs : {t | p t ∈ e.interior} = Set.Ioo (-r) r := by
    ext t
    exact (e.mem_interior_update_iff i y t h).trans abs_lt
  have hp (t : ℝ) : HasDerivAt p (Pi.single i (1 : ℝ) : Vector 3) t := by
    have he : p = fun t : ℝ => Function.update y i (e.center i) +
        t • (Pi.single i (1 : ℝ) : Vector 3) := by
      funext t j
      by_cases hj : j = i
      · subst j
        simp [p]
      · simp [p, Function.update_of_ne hj, Pi.single_eq_of_ne hj]
    rw [he]
    simpa only [id_eq, one_smul] using
      ((hasDerivAt_id t).smul_const (Pi.single i (1 : ℝ) : Vector 3)).const_add
        (Function.update y i (e.center i))
  have hd (t : ℝ) : HasDerivAt (fun t => f (p t)) (partialDeriv f i (p t)) t :=
    (hf.differentiable one_ne_zero (p t)).hasFDerivAt.comp_hasDerivAt t (hp t)
  have hc : Continuous (fun t => partialDeriv f i (p t)) := by
    have hp' : Continuous p := continuous_iff_continuousAt.mpr fun t => (hp t).continuousAt
    exact ((hf.continuous_fderiv one_ne_zero).comp hp').clm_apply continuous_const
  rw [hs, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith : -r ≤ r)]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (hc.intervalIntegrable _ _)

/-- Disintegrate the volume integral into centered axial slices, integrating
over the transverse coordinates last. -/
theorem Ellipsoid.integral_axialSlices (e : Ellipsoid) (i : Fin 3)
    (f : Vector 3 → ℝ) (hf : IntegrableOn f e.interior) :
    (∫ x in e.interior, f x) =
      ∫ y : Vector 2, ∫ t in {t : ℝ | i.insertNth (e.center i + t) y ∈ e.interior},
        f (i.insertNth (e.center i + t) y) := by
  let E := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) i).symm
  let F := e.interior.indicator f
  have he : MeasurePreserving E := (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) i).symm _
  have hF : Integrable F := hf.integrable_indicator e.isOpen_interior.measurableSet
  have hi : Integrable (fun p => F (E p)) :=
    (he.integrable_comp_emb E.measurableEmbedding).mpr hF
  rw [← integral_indicator e.isOpen_interior.measurableSet]
  change (∫ x, F x) = _
  rw [← he.integral_comp' F, Measure.volume_eq_prod, integral_prod_symm _ hi]
  apply integral_congr_ae
  filter_upwards with y
  have ha : (∫ t : ℝ, F (E (t, y))) = ∫ t : ℝ, F (E (e.center i + t, y)) :=
    (integral_add_left_eq_self (fun t : ℝ => F (E (t, y))) (e.center i)).symm
  rw [ha]
  have hs : MeasurableSet {t : ℝ | i.insertNth (e.center i + t) y ∈ e.interior} := by
    have hm : Measurable (fun t : ℝ => E (e.center i + t, y)) :=
      E.measurable.comp ((measurable_const.add measurable_id).prodMk measurable_const)
    exact hm e.isOpen_interior.measurableSet
  rw [← integral_indicator hs]
  apply integral_congr_ae
  filter_upwards with t
  change e.interior.indicator f (i.insertNth (e.center i + t) y) = _
  by_cases ht : i.insertNth (e.center i + t) y ∈ e.interior
  · rw [Set.indicator_of_mem ht, Set.indicator_of_mem (show t ∈ _ from ht)]
  · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem (show t ∉ _ from ht)]

/-- The integrated Cartesian derivative is the difference of the two
coordinate-graph fluxes over the transverse projection of the ellipsoid. -/
theorem Ellipsoid.integral_partialDeriv_eq_graphDifference (e : Ellipsoid) (i : Fin 3)
    (f : Vector 3 → ℝ) (hf : ContDiff ℝ 1 f)
    (hi : IntegrableOn (partialDeriv f i) e.interior) :
    let b := fun y : Vector 2 => e.sliceBudget i (i.insertNth (e.center i) y)
    let r := fun y => e.semiaxis i * Real.sqrt (b y)
    (∫ x in e.interior, partialDeriv f i x) =
      ∫ y in {y | 0 < b y},
        f (i.insertNth (e.center i + r y) y) - f (i.insertNth (e.center i - r y) y) := by
  intro b r
  have hc : Continuous (fun y : Vector 2 => (i.insertNth (e.center i) y : Vector 3)) := by
    apply continuous_pi
    intro j
    refine i.succAboveCases ?_ (fun k => ?_) j
    · simp only [Fin.insertNth_apply_same]
      exact continuous_const
    · simp only [Fin.insertNth_apply_succAbove]
      exact continuous_apply k
  have hb : Continuous b := by
    change Continuous (fun y : Vector 2 => 1 - ∑ j ∈ Finset.univ.erase i,
      e.normalized (i.insertNth (e.center i) y) j ^ 2)
    apply continuous_const.sub
    apply continuous_finsetSum _
    intro j _
    change Continuous (fun y : Vector 2 =>
      (((i.insertNth (e.center i) y : Vector 3) j - e.center j) / e.semiaxis j) ^ 2)
    exact ((((continuous_apply j).comp hc).sub continuous_const).div_const _).pow 2
  rw [e.integral_axialSlices i _ hi, ← integral_indicator (isOpen_lt continuous_const hb).measurableSet]
  apply integral_congr_ae
  filter_upwards with y
  by_cases hy : 0 < b y
  · rw [Set.indicator_of_mem (show y ∈ {y | 0 < b y} from hy)]
    have h := e.integral_partialDeriv_slice i (i.insertNth (e.center i) y) f hf hy
    simpa only [Fin.update_insertNth, ← sub_eq_add_neg] using h
  · rw [Set.indicator_of_notMem (show y ∉ {y | 0 < b y} from hy)]
    have he : {t : ℝ | i.insertNth (e.center i + t) y ∈ e.interior} = ∅ := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      simpa only [Fin.update_insertNth] using
        e.not_mem_interior_update_of_sliceBudget_nonpos i (i.insertNth (e.center i) y) t
          (le_of_not_gt hy)
    rw [he, setIntegral_empty]

end LeanSolid.Elastostatics.Eshelby
