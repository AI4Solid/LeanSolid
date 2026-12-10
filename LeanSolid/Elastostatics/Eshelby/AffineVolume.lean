module

public import LeanSolid.Elastostatics.Eshelby.Ellipsoid
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Cartesian volume under ellipsoidal dilation -/

@[expose] public section

namespace LeanSolid.Elastostatics.Eshelby

open LeanSolid.Math MeasureTheory

/-- The Jacobian of the affine map from ball coordinates to physical principal
coordinates is the product of the three positive semiaxes. -/
theorem Ellipsoid.map_denormalized_volume (e : Ellipsoid) :
    Measure.map e.denormalized volume =
      ENNReal.ofReal ((∏ i, e.semiaxis i)⁻¹) • volume := by
  let M := Matrix.diagonal e.semiaxis
  have hprod : 0 < ∏ i, e.semiaxis i := Finset.prod_pos fun i _ => e.semiaxis_pos i
  have hdet : M.det ≠ 0 := by simpa [M, Matrix.det_diagonal] using hprod.ne'
  have hpos : 0 < M.det := by simpa [M, Matrix.det_diagonal] using hprod
  have hM : Measurable (Matrix.toLin' M) := (Matrix.toLin' M).continuous_of_finiteDimensional.measurable
  have hadd : Measurable (fun y : Vector 3 => e.center + y) := measurable_const.add measurable_id
  have hcomp : e.denormalized = (fun y : Vector 3 => e.center + y) ∘ Matrix.toLin' M := by
    funext y i
    simp [Ellipsoid.denormalized, Function.comp_apply, M, Matrix.diagonal_toLin', LinearMap.smul_apply]
  rw [hcomp, ← Measure.map_map hadd hM, Real.map_matrix_volume_pi_eq_smul_volume_pi hdet,
    Measure.map_smul _ hadd.aemeasurable, map_add_left_eq_self, abs_of_pos (inv_pos.mpr hpos)]
  simp [M, Matrix.det_diagonal]

/-- Integrals on the ellipsoid can be pulled back to the unit ball with the
constant positive volume factor given by the semiaxes. -/
theorem Ellipsoid.integral_denormalized {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (e : Ellipsoid) (f : Vector 3 → F) (hf : Continuous f) :
    (∫ x in e.interior, f x) = (∏ i, e.semiaxis i) •
      ∫ y in {y : Vector 3 | ∑ i, (y i) ^ 2 < 1}, f (e.denormalized y) := by
  let a := ∏ i, e.semiaxis i
  have ha : 0 < a := Finset.prod_pos fun i _ => e.semiaxis_pos i
  have hdenorm : Measurable e.denormalized := by
    apply Measurable.of_eval
    intro i
    exact measurable_const.add (measurable_const.mul (measurable_pi_apply i))
  have hp : MeasurePreserving e.denormalized volume (ENNReal.ofReal a⁻¹ • volume) :=
    ⟨hdenorm, e.map_denormalized_volume⟩
  have hp' := hp.restrict_preimage e.isOpen_interior.measurableSet
  have hpre : e.denormalized ⁻¹' e.interior = {y | ∑ i, (y i) ^ 2 < 1} := by
    ext y
    change (∑ i, (e.normalized (e.denormalized y) i) ^ 2 < 1) ↔ (∑ i, (y i) ^ 2 < 1)
    rw [e.normalized_denormalized]
  rw [hpre, Measure.restrict_smul] at hp'
  rw [← integral_map hp'.measurable.aemeasurable hf.aestronglyMeasurable, hp'.map_eq,
    integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr ha.le), smul_smul,
    mul_inv_cancel₀ ha.ne', one_smul]

/-- The full-space change of variables, including the integrability needed
to apply Fubini after a coordinate change. -/
theorem Ellipsoid.integrable_integral_denormalized {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] (e : Ellipsoid) {f : Vector 3 → F}
    (hf : Integrable f) :
    Integrable (fun y => f (e.denormalized y)) ∧
      (∫ x, f x) = (∏ i, e.semiaxis i) • ∫ y, f (e.denormalized y) := by
  let a := ∏ i, e.semiaxis i
  have ha : 0 < a := Finset.prod_pos fun i _ => e.semiaxis_pos i
  have hdenorm : Measurable e.denormalized := by
    apply Measurable.of_eval
    intro i
    exact measurable_const.add (measurable_const.mul (measurable_pi_apply i))
  have hp : MeasurePreserving e.denormalized volume (ENNReal.ofReal a⁻¹ • volume) :=
    ⟨hdenorm, e.map_denormalized_volume⟩
  have hm : Integrable f (ENNReal.ofReal a⁻¹ • volume) := hf.smul_measure ENNReal.ofReal_ne_top
  refine ⟨hp.integrable_comp_of_integrable hm, ?_⟩
  rw [← integral_map hp.measurable.aemeasurable (hp.map_eq.symm ▸ hm.aestronglyMeasurable),
    hp.map_eq, integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr ha.le),
    smul_smul, mul_inv_cancel₀ ha.ne', one_smul]

end LeanSolid.Elastostatics.Eshelby
