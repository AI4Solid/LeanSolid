module

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import LeanSolid.Math.LipschitzGraph
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-! Oriented graph flux in physical Euclidean coordinates. The value of fderiv
off the differentiability set gives a measurable representative only. -/
@[expose] public section
noncomputable section
open Set InnerProductSpace
open scoped RealInnerProductSpace
namespace LeanSolid.Math.LipschitzPatch

variable {n : ℕ}
variable {Ω : Set (EuclideanSpace ℝ (Fin n))} (p : LipschitzPatch Ω)

def conormal (y : (EuclideanSpace ℝ (Fin (n - 1)))) : (EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ :=
  ((fderiv ℝ p.height y).comp ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin (n - 1))) ℝ).comp
    p.coord.toContinuousLinearMap)) -
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin (n - 1))) ℝ).comp p.coord.toContinuousLinearMap

theorem conormal_apply (y : (EuclideanSpace ℝ (Fin (n - 1)))) (v : (EuclideanSpace ℝ (Fin n))) :
    p.conormal y v = fderiv ℝ p.height y (p.coord v).1 - (p.coord v).2 := rfl

theorem conormal_ne_zero (y : (EuclideanSpace ℝ (Fin (n - 1)))) : p.conormal y ≠ 0 := by
  intro h
  have hv := p.conormal_apply y (p.coord.symm (0, -1))
  simp [h] at hv

def fluxVector (y : (EuclideanSpace ℝ (Fin (n - 1)))) : (EuclideanSpace ℝ (Fin n)) := (toDual ℝ (EuclideanSpace ℝ (Fin n))).symm (p.conormal y)

def unitNormal (y : (EuclideanSpace ℝ (Fin (n - 1)))) : (EuclideanSpace ℝ (Fin n)) := NormedSpace.normalize (p.fluxVector y)

theorem fluxVector_ne_zero (y : (EuclideanSpace ℝ (Fin (n - 1)))) : p.fluxVector y ≠ 0 := by
  simpa [fluxVector] using p.conormal_ne_zero y

theorem unitNormal_norm (y : (EuclideanSpace ℝ (Fin (n - 1)))) : ‖p.unitNormal y‖ = 1 :=
  NormedSpace.norm_normalize_eq_one_iff.mpr (p.fluxVector_ne_zero y)

theorem flux_factor (y : (EuclideanSpace ℝ (Fin (n - 1)))) (v : (EuclideanSpace ℝ (Fin n))) :
    ‖p.fluxVector y‖ * ⟪p.unitNormal y, v⟫_ℝ = p.conormal y v := by
  rw [← real_inner_smul_left, unitNormal, NormedSpace.norm_smul_normalize]
  exact toDual_symm_apply

theorem measurable_fluxVector : Measurable p.fluxVector := by
  have hc : Continuous (fun A : (EuclideanSpace ℝ (Fin (n - 1))) →L[ℝ] ℝ =>
      (toDual ℝ (EuclideanSpace ℝ (Fin n))).symm (A.comp ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin (n - 1))) ℝ).comp
        p.coord.toContinuousLinearMap) -
        (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin (n - 1))) ℝ).comp p.coord.toContinuousLinearMap)) := by
    fun_prop
  exact hc.measurable.comp (measurable_fderiv ℝ p.height)

theorem measurable_unitNormal : Measurable p.unitNormal :=
  p.measurable_fluxVector.norm.inv.smul p.measurable_fluxVector

theorem fluxVector_bound (y : EuclideanSpace ℝ (Fin (n - 1))) :
    ‖p.fluxVector y‖ ≤ ((p.bound : ℝ) + 1) * ‖p.coord.toContinuousLinearMap‖ := by
  rw [fluxVector, LinearIsometryEquiv.norm_map]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  rw [p.conormal_apply, mul_assoc, add_mul, one_mul]
  apply (norm_sub_le _ _).trans
  have hv : ‖p.coord v‖ ≤ ‖p.coord.toContinuousLinearMap‖ * ‖v‖ :=
    p.coord.toContinuousLinearMap.le_opNorm v
  exact add_le_add (((fderiv ℝ p.height y).le_opNorm _).trans
    (mul_le_mul (norm_fderiv_le_of_lipschitz ℝ p.lip)
      ((norm_fst_le _).trans hv) (norm_nonneg _) p.bound.coe_nonneg))
    ((norm_snd_le _).trans hv)

/-- At differentiability points these are exactly the physical graph tangents. -/
theorem unitNormal_orthogonal (y w : EuclideanSpace ℝ (Fin (n - 1))) :
    ⟪p.unitNormal y, p.coord.symm (w, fderiv ℝ p.height y w)⟫_ℝ = 0 := by
  have h := p.flux_factor y (p.coord.symm (w, fderiv ℝ p.height y w))
  rw [p.conormal_apply, p.coord.apply_symm_apply, sub_self] at h
  exact (mul_eq_zero.mp h).resolve_left (norm_ne_zero_iff.mpr (p.fluxVector_ne_zero y))

/-- The epigraph occupies the positive vertical side of the graph. -/
theorem unitNormal_outward (y : EuclideanSpace ℝ (Fin (n - 1))) :
    0 < ⟪p.unitNormal y, p.coord.symm (0, -1)⟫_ℝ := by
  have h := p.flux_factor y (p.coord.symm (0, -1))
  rw [p.conormal_apply, p.coord.apply_symm_apply, map_zero, zero_sub, neg_neg] at h
  exact pos_of_mul_pos_right (h.symm ▸ zero_lt_one : 0 < ‖p.fluxVector y‖ *
    ⟪p.unitNormal y, p.coord.symm (0, -1)⟫_ℝ) (norm_nonneg _)

end LeanSolid.Math.LipschitzPatch
