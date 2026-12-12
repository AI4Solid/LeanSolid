module

public import LeanSolid.Elastostatics.Eshelby.KelvinFarField
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-! # Kelvin volume integral for a general inclusion -/

@[expose] public section

namespace LeanSolid.Elastostatics.Eshelby

open LeanSolid.Math MeasureTheory

local notation "E" => EuclideanSpace ℝ (Fin 3)

/-- Kelvin's displacement derivative is continuous off its pole. -/
theorem continuousOn_kelvinPartial (lam mu : ℝ) (j k l : Fin 3) :
    ContinuousOn (fun x : E => kelvinPartial lam mu x j k l) {x | x ≠ 0} := by
  let O : Set E := {x | x ≠ 0}
  have hc (i : Fin 3) : ContinuousOn (fun x : E => x i) O :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.continuousOn
  have hn (p : ℕ) : ContinuousOn (fun x : E => ‖x‖ ^ p) O :=
    (continuous_norm.pow p).continuousOn
  have hne (p : ℕ) (x : E) (hx : x ∈ O) : ‖x‖ ^ p ≠ 0 :=
    pow_ne_zero _ (norm_ne_zero_iff.mpr hx)
  have h₁ := ((hc l).neg.div (hn 3) (hne 3)).const_mul ((lam + 3 * mu) * (if j = k then 1 else 0))
  have h₂ := (((hc k).const_mul (if l = j then 1 else 0)).add
    ((hc j).mul_const (if l = k then 1 else 0))).div (hn 3) (hne 3)
  have h₃ := ((((hc j).const_mul 3).mul (hc k)).mul (hc l)).div (hn 5) (hne 5)
  refine (h₁.add ((h₂.sub h₃).const_mul (lam + mu))).div_const
    (8 * Real.pi * mu * (lam + 2 * mu)) |>.congr ?_
  intro x hx
  exact kelvinPartial_eq lam mu hx j k l

/-- The Kelvin derivative scales with inverse distance squared. -/
theorem kelvinPartial_smul (lam mu r : ℝ) (hr : 0 < r) (x : E) (hx : x ≠ 0)
    (j k l : Fin 3) :
    kelvinPartial lam mu (r • x) j k l = r⁻¹ ^ 2 * kelvinPartial lam mu x j k l := by
  have hrx : r • x ≠ 0 := smul_ne_zero hr.ne' hx
  rw [kelvinPartial_eq lam mu hrx, kelvinPartial_eq lam mu hx, norm_smul, Real.norm_of_nonneg hr.le]
  simp only [PiLp.smul_apply, smul_eq_mul]
  rw [← mul_div_assoc]
  field_simp [hr.ne', norm_ne_zero_iff.mpr hx]

/-- The Kelvin volume formula for a uniform polarization stress uses
the derivative with respect to the source, hence the minus sign with
the argument written as observation minus source. -/
noncomputable def kelvinVolumeDisplacement (s : Set E) (lam mu : ℝ) (τ : Tensor 3)
    (x : E) (j : Fin 3) : ℝ :=
  -∫ y in s, ∑ k, ∑ l, τ k l * kelvinPartial lam mu (x - y) j k l

/-- At every point outside the closure of a bounded inclusion, the
Kelvin displacement integrand is integrable over the inclusion. -/
theorem integrableOn_kelvinVolumeDisplacement (s : Set E) (hs : Bornology.IsBounded s)
    (lam mu : ℝ) (τ : Tensor 3) (x : E) (hx : x ∉ closure s) (j : Fin 3) :
    IntegrableOn (fun y => ∑ k, ∑ l, τ k l * kelvinPartial lam mu (x - y) j k l) s := by
  have hk : IsCompact (closure s) := Metric.isCompact_of_isClosed_isBounded isClosed_closure hs.closure
  have hc (k l : Fin 3) : ContinuousOn (fun y => kelvinPartial lam mu (x - y) j k l) (closure s) := by
    apply (continuousOn_kelvinPartial lam mu j k l).comp (continuous_const.sub continuous_id).continuousOn
    intro y hy
    change x - y ≠ 0
    intro h
    apply hx
    rw [sub_eq_zero.mp h]
    exact hy
  exact ((continuousOn_finsetSum _ fun k _ =>
    continuousOn_finsetSum _ fun l _ => (hc k l).const_mul _).integrableOn_compact hk).mono_set
      subset_closure

/-- The degree minus two singularity is locally integrable in three dimensions. -/
theorem locallyIntegrable_kelvinPartial (lam mu : ℝ) (j k l : Fin 3) :
    LocallyIntegrable (fun x : E => kelvinPartial lam mu x j k l) volume := by
  have hc := continuousOn_kelvinPartial lam mu j k l
  have hm : Measurable (fun x : E => kelvinPartial lam mu x j k l) :=
    measurable_of_measurable_on_compl_singleton 0 (continuousOn_iff_continuous_domRestrict.mp hc).measurable
  have hs : Metric.sphere (0 : E) 1 ⊆ {x | x ≠ 0} := by
    intro x hx
    exact norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp hx]; norm_num)
  obtain ⟨C, hC⟩ := (isCompact_sphere (0 : E) 1).exists_bound_of_continuousOn (hc.mono hs)
  refine locallyIntegrable_of_norm_le_rpow (C := C) (α := 2) (by simp)
    (by norm_num) ?_ hm.aestronglyMeasurable
  filter_upwards [(volume : Measure E).ae_ne 0] with x hx
  have hp := norm_pos_iff.mpr hx
  have hu : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : E) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ hp.ne']
  have hb := hC _ hu
  have he := kelvinPartial_smul lam mu ‖x‖ hp _ (hs hu) j k l
  rw [smul_inv_smul₀ hp.ne'] at he
  rw [he, norm_mul, Real.norm_of_nonneg (sq_nonneg _), Real.rpow_neg hp.le,
    Real.rpow_two, inv_pow, mul_comm]
  exact mul_le_mul_of_nonneg_right hb (by positivity)


/-- The source integral exists even at observation points in the inclusion
or on its boundary. No boundary regularity is needed. -/
theorem integrableOn_kelvinVolume_all (s : Set E) (hs : Bornology.IsBounded s)
    (lam mu : ℝ) (τ : Tensor 3) (x : E) (j : Fin 3) :
    IntegrableOn (fun y => ∑ k, ∑ l, τ k l * kelvinPartial lam mu (x - y) j k l) s := by
  have hk := Metric.isCompact_of_isClosed_isBounded isClosed_closure hs.closure
  let K := (fun y => x - y) '' closure s
  have hK : IsCompact K := hk.image (continuous_const.sub continuous_id)
  refine integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => ?_
  have hi := (locallyIntegrable_kelvinPartial lam mu j k l).integrableOn_isCompact hK
  have ht := ((integrable_indicator_iff hK.measurableSet).mpr hi).comp_sub_left x
  apply (ht.integrableOn.const_mul (τ k l)).congr
  filter_upwards [ae_restrict_mem (μ := volume) (s := closure s) isClosed_closure.measurableSet
    |>.filter_mono (ae_mono (Measure.restrict_mono subset_closure le_rfl))] with y hy
  rw [Set.indicator_of_mem (show x - y ∈ K from ⟨y, hy, rfl⟩)]


end LeanSolid.Elastostatics.Eshelby
