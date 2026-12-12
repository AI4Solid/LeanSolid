module

public import LeanSolid.Elastostatics.Eshelby.AngularMoments
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Principal-axis coefficients of the ellipsoidal inclusion -/

@[expose] public section
namespace LeanSolid.Elastostatics.Eshelby
open LeanSolid.Math MeasureTheory

noncomputable def axisWeight (e : Ellipsoid) (i : Fin 3) : ℝ :=
  semiaxisMoment e (fun a => axisMultiplicity i a + axisMultiplicity i a) 0

noncomputable def axisPairWeight (e : Ellipsoid) (i j : Fin 3) : ℝ :=
  semiaxisMoment e (fun a => axisMultiplicity i a + axisMultiplicity i a +
    axisMultiplicity j a + axisMultiplicity j a) 1

private theorem oddMoment (e : Ellipsoid) (n : Fin 3 → ℕ) (m : ℕ) (i : Fin 3)
    (h : n i = 1 ∨ n i = 3) : semiaxisMoment e n m = 0 := by
  unfold semiaxisMoment
  have hz (s : ℝ) : (∏ a, gaussianMomentFactor (e.semiaxis a ^ 2 + s) (n a)) = 0 := by
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rcases h with h | h <;> rw [h] <;> rfl
  simp [hz]

private theorem secondWeight (e : Ellipsoid) (i l : Fin 3) :
    semiaxisMoment e (fun a => axisMultiplicity i a + axisMultiplicity l a) 0 =
      if l = i then axisWeight e i else 0 := by
  split
  · subst l
    rfl
  · apply oddMoment _ _ _ i
    simp_all [axisMultiplicity, eq_comm]

private theorem normalWeight (e : Ellipsoid) (i k l : Fin 3) :
    semiaxisMoment e (fun a => axisMultiplicity i a + axisMultiplicity i a +
      axisMultiplicity k a + axisMultiplicity l a) 1 =
      if l = k then axisPairWeight e i k else 0 := by
  split
  · subst l
    rfl
  · apply oddMoment _ _ _ k
    by_cases h : k = i <;> simp_all [axisMultiplicity, eq_comm]

private theorem shearWeight (e : Ellipsoid) (i j k l : Fin 3) (h : i ≠ j) :
    semiaxisMoment e (fun a => axisMultiplicity i a + axisMultiplicity j a +
      axisMultiplicity k a + axisMultiplicity l a) 1 =
      (if k = i ∧ l = j then axisPairWeight e i j else 0) +
      (if k = j ∧ l = i then axisPairWeight e i j else 0) := by
  by_cases hi : k = i ∧ l = j
  · obtain ⟨rfl, rfl⟩ := hi
    simp [h, axisPairWeight, add_assoc, add_comm, add_left_comm]
  by_cases hj : k = j ∧ l = i
  · obtain ⟨rfl, rfl⟩ := hj
    simp [h, h.symm, axisPairWeight, add_comm, add_left_comm]
  rw [ite_eq_right hi, ite_eq_right hj, add_zero]
  by_cases hk : i = k ∨ i = l
  · apply oddMoment _ _ _ j
    rcases hk with rfl | rfl <;> simp_all [axisMultiplicity, eq_comm]
  · apply oddMoment _ _ _ i
    simp_all [axisMultiplicity]
/-- Normal strains in the principal basis only involve normal eigenstresses. -/
theorem angularEshelby_normal (e : Ellipsoid) (lam mu : ℝ)
    (hm : mu ≠ 0) (hl : lam + 2 * mu ≠ 0) (E : Tensor 3) (i : Fin 3) :
    angularEshelby e lam mu E i i =
      axisWeight e i / mu * LinearElasticity.stress lam mu E i i -
      (lam + mu) / (mu * (lam + 2 * mu)) *
        ∑ k, axisPairWeight e i k * LinearElasticity.stress lam mu E k k := by
  rw [angularEshelby_apply_eq_semiaxis e lam mu hm hl]
  have hd (x : ℝ) : (x + x) / 2 = x := by ring
  simp only [hd, semiaxisGradientComponent, secondWeight, normalWeight,
    LinearElasticity.stiffness_apply, sub_mul, Finset.sum_sub_distrib]
  simp [Matrix.one_apply, ite_mul, mul_ite, ite_div, ← Finset.mul_sum, mul_assoc]
  ring

private theorem shearGradient (e : Ellipsoid) (lam mu : ℝ) (T : Tensor 3)
    (i j : Fin 3) (h : i ≠ j) :
    (∑ k, ∑ l, semiaxisGradientComponent e lam mu i j k l * T k l) =
      axisWeight e j / mu * T i j -
      (lam + mu) / (mu * (lam + 2 * mu)) * axisPairWeight e j i * (T j i + T i j) := by
  simp only [semiaxisGradientComponent, secondWeight, shearWeight e j i _ _ h.symm,
    sub_mul, Finset.sum_sub_distrib, mul_add, add_mul, Finset.sum_add_distrib]
  simp [Matrix.one_apply, ite_mul, mul_ite, ite_div, ite_and]
  ring_nf
  simp

theorem axisPairWeight_comm (e : Ellipsoid) (i j : Fin 3) :
    axisPairWeight e i j = axisPairWeight e j i := by
  simp [axisPairWeight, add_assoc, add_comm, add_left_comm]

/-- Each principal shear is independent of the other five symmetric modes. -/
theorem angularEshelby_shear (e : Ellipsoid) (lam mu : ℝ)
    (hm : mu ≠ 0) (hl : lam + 2 * mu ≠ 0) (E : Tensor 3) (i j : Fin 3)
    (h : i ≠ j) (hs : E j i = E i j) :
    angularEshelby e lam mu E i j =
      (axisWeight e i + axisWeight e j -
        4 * (lam + mu) / (lam + 2 * mu) * axisPairWeight e i j) * E i j := by
  rw [angularEshelby_apply_eq_semiaxis e lam mu hm hl]
  simp only [div_mul_eq_mul_div, add_mul, ← Finset.sum_div, Finset.sum_add_distrib,
    shearGradient e lam mu _ i j h, shearGradient e lam mu _ j i h.symm,
    axisPairWeight_comm e j i]
  simp [LinearElasticity.stiffness_apply, LinearElasticity.stress, h, h.symm, hs]
  field_simp
  ring

end LeanSolid.Elastostatics.Eshelby
