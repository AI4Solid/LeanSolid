module

public import LeanSolid.Elastostatics.Eshelby.MomentIdentities
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Semiaxis recurrences for the principal Eshelby coefficients -/

@[expose] public section
namespace LeanSolid.Elastostatics.Eshelby
open MeasureTheory

noncomputable def axisDensity (e : Ellipsoid) (i : Fin 3) (s : ℝ) : ℝ :=
  ((∏ a, e.semiaxis a) / semiaxisDelta e s) * (1 / (2 * (e.semiaxis i ^ 2 + s)))

theorem axisDensity_integral (e : Ellipsoid) (i : Fin 3) :
    (∫ s in Set.Ioi (0 : ℝ), axisDensity e i s) = axisWeight e i :=
  (axisWeight_integral e i).symm

theorem axisDensity_integrable (e : Ellipsoid) (i : Fin 3) :
    IntegrableOn (axisDensity e i) (Set.Ioi 0) := by
  obtain ⟨j, hj⟩ : ∃ j, axisWeight e j ≠ 0 := by
    by_contra! h
    simpa [h] using sum_axisWeight e
  have hint : IntegrableOn (axisDensity e j) (Set.Ioi 0) := by
    by_contra h
    exact hj ((axisDensity_integral e j).symm.trans (integral_undef h))
  have hi := e.semiaxis_pos i
  refine (hint.norm.mul_const (1 + e.semiaxis j ^ 2 / e.semiaxis i ^ 2)).mono' ?_ ?_
  · apply Measurable.aestronglyMeasurable
    unfold axisDensity semiaxisDelta
    fun_prop
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  change 0 < s at hs
  have heq : axisDensity e i s = axisDensity e j s *
      ((e.semiaxis j ^ 2 + s) / (e.semiaxis i ^ 2 + s)) := by
    unfold axisDensity
    field_simp
  rw [heq, norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤
    (e.semiaxis j ^ 2 + s) / (e.semiaxis i ^ 2 + s))]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [add_div, add_comm (1 : ℝ)]
  exact add_le_add (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith))
    ((div_le_one (by positivity)).mpr (by nlinarith [sq_nonneg (e.semiaxis i)]))

/-- Two-denominator integral normalized by the solid angle.
The diagonal multiplicity is included separately in the contraction formulas. -/
noncomputable def axisIntegral₂ (e : Ellipsoid) (i j : Fin 3) : ℝ :=
  ∫ s in Set.Ioi (0 : ℝ), axisDensity e i s / (e.semiaxis j ^ 2 + s)

private theorem pair_integrable (e : Ellipsoid) (i j : Fin 3) :
    IntegrableOn (fun s => axisDensity e i s / (e.semiaxis j ^ 2 + s)) (Set.Ioi 0) := by
  have hj := e.semiaxis_pos j
  refine ((axisDensity_integrable e i).norm.div_const (e.semiaxis j ^ 2)).mono' ?_ ?_
  · apply Measurable.aestronglyMeasurable
    unfold axisDensity semiaxisDelta
    fun_prop
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  change 0 < s at hs
  rw [norm_div, Real.norm_of_nonneg (by positivity : 0 ≤ e.semiaxis j ^ 2 + s)]
  exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) (by linarith)

theorem axisIntegral₂_comm (e : Ellipsoid) (i j : Fin 3) :
    axisIntegral₂ e i j = axisIntegral₂ e j i := by
  unfold axisIntegral₂
  apply setIntegral_congr_fun measurableSet_Ioi
  intro s _
  simp only [axisDensity, div_eq_mul_inv, mul_inv_rev]
  ring

/-- Partial fractions before division, valid even at repeated semiaxes. -/
theorem axisIntegral₂_difference (e : Ellipsoid) (i j : Fin 3) :
    (e.semiaxis j ^ 2 - e.semiaxis i ^ 2) * axisIntegral₂ e i j =
      axisWeight e i - axisWeight e j := by
  rw [axisIntegral₂, ← integral_const_mul, ← axisDensity_integral, ← axisDensity_integral,
    ← integral_sub (axisDensity_integrable e i) (axisDensity_integrable e j)]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro s hs
  change 0 < s at hs
  simp only [axisDensity]
  field_simp
  ring

/-- Normalized form of (3.13), for unequal positive semiaxes. -/
theorem axisIntegral₂_quotient (e : Ellipsoid) (i j : Fin 3)
    (h : e.semiaxis i ≠ e.semiaxis j) :
    axisIntegral₂ e i j = (axisWeight e i - axisWeight e j) /
      (e.semiaxis j ^ 2 - e.semiaxis i ^ 2) := by
  have hn : e.semiaxis j ^ 2 - e.semiaxis i ^ 2 ≠ 0 := by
    rw [sq_sub_sq]
    exact mul_ne_zero (add_pos (e.semiaxis_pos j) (e.semiaxis_pos i)).ne' (sub_ne_zero.mpr h.symm)
  rw [eq_div_iff hn, mul_comm, axisIntegral₂_difference]

/-- Conversion between the fourth angular moment and two-denominator integrals. -/
theorem axisPairWeight_reduction (e : Ellipsoid) (i j : Fin 3) :
    2 * axisPairWeight e i j = (if j = i then 3 else 1 : ℝ) *
      (axisWeight e i - e.semiaxis j ^ 2 * axisIntegral₂ e i j) := by
  rw [axisIntegral₂, ← axisDensity_integral, ← integral_const_mul,
    ← integral_sub (axisDensity_integrable e i)
      ((pair_integrable e i j).const_mul (e.semiaxis j ^ 2)), ← integral_const_mul]
  by_cases h : j = i
  · subst j
    rw [axisPairWeight_self_integral, ← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro s hs
    change 0 < s at hs
    simp only [axisDensity, ↓reduceIte]
    field_simp
    ring
  · rw [axisPairWeight_integral e i j (Ne.symm h), ← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro s hs
    change 0 < s at hs
    simp only [axisDensity, ite_eq_right h]
    field_simp
    ring


/-- Eshelby's second family divided by 4π/3. The diagonal term counts three
pairings of four identical indices. -/
noncomputable def principalIntegral₂ (e : Ellipsoid) (i j : Fin 3) : ℝ :=
  (if j = i then 3 else 1 : ℝ) * axisIntegral₂ e i j

private theorem sum_multiplicity (i : Fin 3) (f : Fin 3 → ℝ) :
    (∑ j, (if j = i then 3 else 1 : ℝ) * f j) = 2 * f i + ∑ j, f j := by
  have he (j : Fin 3) : (if j = i then 3 else 1 : ℝ) * f j =
      (if j = i then 2 * f j else 0) + f j := by
    split <;> ring
  simp [he, Finset.sum_add_distrib]

/-- Weighted contraction (3.12) in normalized units. -/
theorem sum_sq_mul_principalIntegral₂ (e : Ellipsoid) (i : Fin 3) :
    ∑ j, e.semiaxis j ^ 2 * principalIntegral₂ e i j = 3 * axisWeight e i := by
  have h (j : Fin 3) : e.semiaxis j ^ 2 * principalIntegral₂ e i j =
      (if j = i then 3 else 1 : ℝ) * axisWeight e i - 2 * axisPairWeight e i j := by
    rw [axisPairWeight_reduction, principalIntegral₂]
    ring
  simp only [h, Finset.sum_sub_distrib, sum_multiplicity i (fun _ => axisWeight e i),
    ← Finset.mul_sum, sum_axisPairWeight]
  simp


/-- Contraction (3.11) in normalized units. -/
theorem sum_principalIntegral₂ (e : Ellipsoid) (i : Fin 3) :
    ∑ j, principalIntegral₂ e i j = 1 / e.semiaxis i ^ 2 := by
  have h (j : Fin 3) : e.semiaxis i ^ 2 * principalIntegral₂ e i j =
      e.semiaxis j ^ 2 * principalIntegral₂ e i j - (axisWeight e i - axisWeight e j) := by
    by_cases hj : j = i
    · subst j
      ring
    simp only [principalIntegral₂, ite_eq_right hj, one_mul]
    linarith [axisIntegral₂_difference e i j]
  rw [eq_div_iff (pow_ne_zero 2 (e.semiaxis_pos i).ne'), mul_comm, Finset.mul_sum]
  simp only [h, Finset.sum_sub_distrib, sum_sq_mul_principalIntegral₂, sum_axisWeight]
  simp



/-- Recover the diagonal coefficient from the other two entries, as in (3.14). -/
theorem principalIntegral₂_diagonal (e : Ellipsoid) (i : Fin 3) :
    principalIntegral₂ e i i = 1 / e.semiaxis i ^ 2 -
      ∑ j ∈ Finset.univ.erase i, principalIntegral₂ e i j := by
  rw [← sum_principalIntegral₂, eq_sub_iff_add_eq]
  exact Finset.add_sum_erase Finset.univ (principalIntegral₂ e i) (Finset.mem_univ i)

/-- Repeated axes require no limiting division. -/
theorem principalIntegral₂_repeated (e : Ellipsoid) (i j : Fin 3) (h : i ≠ j)
    (he : e.semiaxis i = e.semiaxis j) :
    principalIntegral₂ e i i = 3 * principalIntegral₂ e i j := by
  simp only [principalIntegral₂, ↓reduceIte, ite_eq_right (Ne.symm h), one_mul,
    axisIntegral₂, he]


end LeanSolid.Elastostatics.Eshelby
