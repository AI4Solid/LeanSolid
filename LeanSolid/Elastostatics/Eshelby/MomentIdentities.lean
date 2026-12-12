module

public import LeanSolid.Elastostatics.Eshelby.PrincipalCoefficients
import LeanSolid.Elastostatics.Eshelby.AngularDisplacement
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # Contraction and repeated-axis identities for Eshelby's integrals -/

@[expose] public section
namespace LeanSolid.Elastostatics.Eshelby
open LeanSolid.Math MeasureTheory

/-- Equation (3.10), with the solid angle divided by 4π. -/
theorem sum_axisWeight (e : Ellipsoid) : ∑ i, axisWeight e i = 1 := by
  have h (θ φ : ℝ) : ∑ i, directionMoment₂ e i i θ φ = 1 := by
    simp only [directionMoment₂, ← Finset.sum_div]
    exact div_self (scaledDirection_dot_self_ne_zero e θ φ)
  have ha := angularAverage_finsetSum Finset.univ (fun i => directionMoment₂ e i i)
    (fun i _ => continuous_directionMoment₂ e i i)
  simp only [h, angularAverage_directionMoment₂] at ha
  change (∑ i, axisWeight e i) = 1
  rw [show (∑ i, axisWeight e i) = angularAverage (fun _ _ => 1) from ha.symm,
    angularAverage_polarProjection 1 one_ne_zero (fun _ => 1) continuous_const]
  simp


/-- Tracing over the last two indices recovers the second direction moment. -/
theorem sum_axisPairWeight (e : Ellipsoid) (i : Fin 3) :
    ∑ j, axisPairWeight e i j = axisWeight e i := by
  have h (θ φ : ℝ) : ∑ j, directionMoment₄ e i i j j θ φ = directionMoment₂ e i i θ φ := by
    simp only [directionMoment₄, directionMoment₂, ← Finset.sum_div,
      mul_assoc, ← Finset.mul_sum]
    have hn := scaledDirection_dot_self_ne_zero e θ φ
    unfold dotProduct at *
    field_simp
  have ha := angularAverage_finsetSum Finset.univ (fun j => directionMoment₄ e i i j j)
    (fun j _ => continuous_directionMoment₄ e i i j j)
  simp only [h, angularAverage_directionMoment₂, angularAverage_directionMoment₄] at ha
  exact ha.symm

theorem axisWeight_integral (e : Ellipsoid) (i : Fin 3) :
    axisWeight e i = ∫ s in Set.Ioi (0 : ℝ), ((∏ a, e.semiaxis a) / semiaxisDelta e s) *
      (1 / (2 * (e.semiaxis i ^ 2 + s))) := by
  unfold axisWeight semiaxisMoment
  apply setIntegral_congr_fun measurableSet_Ioi
  intro s _
  simp only [pow_zero, one_mul]
  congr 1
  rw [Finset.prod_eq_single i]
  · simp [axisMultiplicity, gaussianMomentFactor]
  · intro a _ ha
    simp [axisMultiplicity, ha, gaussianMomentFactor]
  · simp

theorem axisPairWeight_integral (e : Ellipsoid) (i j : Fin 3) (h : i ≠ j) :
    axisPairWeight e i j = ∫ s in Set.Ioi (0 : ℝ), s *
      ((∏ a, e.semiaxis a) / semiaxisDelta e s) *
        (1 / (4 * (e.semiaxis i ^ 2 + s) * (e.semiaxis j ^ 2 + s))) := by
  unfold axisPairWeight semiaxisMoment
  apply setIntegral_congr_fun measurableSet_Ioi
  intro s _
  simp only [pow_one]
  congr 1
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j), Finset.prod_eq_single i]
  · simp [axisMultiplicity, h, h.symm, gaussianMomentFactor]
    ring
  · intro a ha hai
    simp [axisMultiplicity, hai, (Finset.mem_erase.mp ha).1, gaussianMomentFactor]
  · simp [h]

theorem axisPairWeight_self_integral (e : Ellipsoid) (i : Fin 3) :
    axisPairWeight e i i = ∫ s in Set.Ioi (0 : ℝ), s *
      ((∏ a, e.semiaxis a) / semiaxisDelta e s) *
        (3 / (4 * (e.semiaxis i ^ 2 + s) ^ 2)) := by
  unfold axisPairWeight semiaxisMoment
  apply setIntegral_congr_fun measurableSet_Ioi
  intro s _
  simp only [pow_one]
  congr 1
  rw [Finset.prod_eq_single i]
  · simp [axisMultiplicity, gaussianMomentFactor]
  · intro a _ ha
    simp [axisMultiplicity, ha, gaussianMomentFactor]
  · simp

/-- Equal semiaxes give the factor three between axial and mixed fourth moments. -/
theorem axisPairWeight_repeated (e : Ellipsoid) (i j : Fin 3) (h : i ≠ j)
    (he : e.semiaxis i = e.semiaxis j) :
    axisPairWeight e i i = 3 * axisPairWeight e i j := by
  rw [axisPairWeight_self_integral, axisPairWeight_integral e i j h, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro s _
  simp only [he, pow_two, mul_assoc]
  ring


theorem axisWeight_sphere (e : Ellipsoid) (he : ∀ i j, e.semiaxis i = e.semiaxis j)
    (i : Fin 3) : axisWeight e i = 1 / 3 := by
  have hw (j : Fin 3) : axisWeight e j = axisWeight e i := by
    rw [axisWeight_integral, axisWeight_integral, he j i]
  have hs := sum_axisWeight e
  simp only [hw, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  norm_num at hs
  linarith

theorem axisPairWeight_sphere (e : Ellipsoid) (he : ∀ i j, e.semiaxis i = e.semiaxis j)
    (i j : Fin 3) : axisPairWeight e i j = if j = i then 1 / 5 else 1 / 15 := by
  have hw (k : Fin 3) : axisPairWeight e i k =
      (if k = i then 2 * axisPairWeight e i i / 3 else 0) + axisPairWeight e i i / 3 := by
    split
    · subst k
      ring
    · rename_i hk
      linarith [axisPairWeight_repeated e i k (Ne.symm hk) (he i k)]
  have hs := sum_axisPairWeight e i
  rw [axisWeight_sphere e he i] at hs
  rw [Finset.sum_congr rfl (fun k _ => hw k), Finset.sum_add_distrib] at hs
  simp at hs
  rw [hw]
  split <;> linarith

/-- Shear eigenvalue of the spherical Eshelby tensor in Lamé parameters. -/
theorem angularEshelby_sphere_shear (e : Ellipsoid) (he : ∀ i j, e.semiaxis i = e.semiaxis j)
    (lam mu : ℝ) (hm : mu ≠ 0) (hl : lam + 2 * mu ≠ 0) (E : Tensor 3) (i j : Fin 3)
    (h : i ≠ j) (hs : E j i = E i j) :
    angularEshelby e lam mu E i j =
      (6 * lam + 16 * mu) / (15 * (lam + 2 * mu)) * E i j := by
  rw [angularEshelby_shear e lam mu hm hl E i j h hs, axisWeight_sphere e he,
    axisWeight_sphere e he, axisPairWeight_sphere e he, ite_eq_right h.symm]
  generalize hd : lam + 2 * mu = d at hl ⊢
  field_simp
  subst d
  ring


private theorem sphereWeightedTrace (e : Ellipsoid) (he : ∀ i j, e.semiaxis i = e.semiaxis j)
    (T : Tensor 3) (i : Fin 3) :
    ∑ k, axisPairWeight e i k * T k k = 2 / 15 * T i i + 1 / 15 * T.trace := by
  have hw (k : Fin 3) : axisPairWeight e i k = (if k = i then 2 / 15 else 0) + 1 / 15 := by
    rw [axisPairWeight_sphere e he]
    split <;> norm_num
  simp [hw, add_mul, ite_mul, Finset.sum_add_distrib, ← Finset.mul_sum, Matrix.trace]

theorem angularEshelby_sphere_normal (e : Ellipsoid) (he : ∀ i j, e.semiaxis i = e.semiaxis j)
    (lam mu : ℝ) (hm : mu ≠ 0) (hl : lam + 2 * mu ≠ 0) (E : Tensor 3) (i : Fin 3) :
    angularEshelby e lam mu E i i =
      (6 * lam + 16 * mu) / (15 * (lam + 2 * mu)) * E i i +
      (3 * lam - 2 * mu) / (15 * (lam + 2 * mu)) * E.trace := by
  rw [angularEshelby_normal e lam mu hm hl, axisWeight_sphere e he, sphereWeightedTrace e he]
  simp [LinearElasticity.stress, Matrix.trace_add, Matrix.trace_smul]
  generalize hd : lam + 2 * mu = d at hl ⊢
  field_simp
  subst d
  ring


/-- Closed tensor formula for any symmetric uniform eigenstrain in a sphere. -/
theorem angularEshelby_sphere (e : Ellipsoid) (he : ∀ i j, e.semiaxis i = e.semiaxis j)
    (lam mu : ℝ) (hm : mu ≠ 0) (hl : lam + 2 * mu ≠ 0) (E : Tensor 3)
    (hs : E.transpose = E) :
    angularEshelby e lam mu E =
      ((6 * lam + 16 * mu) / (15 * (lam + 2 * mu))) • E +
      ((3 * lam - 2 * mu) / (15 * (lam + 2 * mu)) * E.trace) • (1 : Tensor 3) := by
  ext i j
  by_cases h : i = j
  · subst j
    simpa using angularEshelby_sphere_normal e he lam mu hm hl E i
  · have hij : E j i = E i j := congrArg (fun A : Tensor 3 => A i j) hs
    simpa [h] using angularEshelby_sphere_shear e he lam mu hm hl E i j h hij


end LeanSolid.Elastostatics.Eshelby
