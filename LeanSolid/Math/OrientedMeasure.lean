module

public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

/-! Uniqueness of a finite oriented surface measure from local smooth tests. -/
public section
open MeasureTheory Measure Set Filter
open scoped ContDiff RealInnerProductSpace
namespace LeanSolid.Math

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

theorem oriented_measure_unique {U : Set E} (ho : IsOpen U)
    {μ ν : Measure E} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hu : ∀ᵐ x ∂μ, x ∈ U) (hv : ∀ᵐ x ∂ν, x ∈ U)
    {N M : E → E} (hn : Measurable N) (hm : Measurable M)
    (hN : ∀ x, ‖N x‖ = 1) (hM : ∀ x, ‖M x‖ = 1)
    (ht : ∀ f : E → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ U →
      ∀ v : E, (∫ x, ⟪N x, v⟫ * f x ∂μ) = ∫ x, ⟪M x, v⟫ * f x ∂ν) :
    μ = ν ∧ N =ᵐ[μ] M := by
  let ρ := μ + ν
  have ha : μ ≪ ρ := Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl)
  have hb : ν ≪ ρ := Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)
  let A := fun x => (μ.rnDeriv ρ x).toReal • N x
  let B := fun x => (ν.rnDeriv ρ x).toReal • M x
  have hi : Integrable N μ := (integrable_const (1 : ℝ)).mono' hn.aestronglyMeasurable
    (Eventually.of_forall fun x => (hN x).le)
  have hj : Integrable M ν := (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable
    (Eventually.of_forall fun x => (hM x).le)
  have ia : Integrable A ρ := (integrable_rnDeriv_smul_iff ha).mpr hi
  have ib : Integrable B ρ := (integrable_rnDeriv_smul_iff hb).mpr hj
  have he : A =ᵐ[ρ] B := by
    have hz : ∀ᵐ x ∂ρ, x ∈ U → (A - B) x = 0 := by
      apply ho.ae_eq_zero_of_integral_contDiff_smul_eq_zero
        (ia.sub ib).integrableOn.locallyIntegrableOn
      intro f hf hc hs
      have ifa := ia.locallyIntegrable.integrable_smul_left_of_hasCompactSupport hf.continuous hc
      have ifb := ib.locallyIntegrable.integrable_smul_left_of_hasCompactSupport hf.continuous hc
      simp only [Pi.sub_apply, smul_sub]
      rw [integral_sub ifa ifb, sub_eq_zero]
      have eq (v : E) : ⟪v, ∫ x, f x • A x ∂ρ⟫ = ⟪v, ∫ x, f x • B x ∂ρ⟫ := by
        rw [← integral_inner ifa, ← integral_inner ifb]
        simp only [A, B, real_inner_smul_right]
        have rearrange (a b : ℝ) (w : E) :
            a * (b * ⟪v, w⟫) = b * (⟪w, v⟫ * a) := by
          rw [real_inner_comm w]
          ring
        simp only [rearrange]
        rw [integral_toReal_rnDeriv_mul ha, integral_toReal_rnDeriv_mul hb]
        exact ht f hf hc hs v
      exact ext_inner_left ℝ eq
    filter_upwards [hz, ae_add_measure_iff.mpr ⟨hu, hv⟩] with x h hx
    exact sub_eq_zero.mp (h hx)
  have hd : μ.rnDeriv ρ =ᵐ[ρ] ν.rnDeriv ρ := by
    filter_upwards [he, rnDeriv_lt_top μ ρ, rnDeriv_lt_top ν ρ] with x hx hx₁ hx₂
    have h := congrArg norm hx
    simp only [A, B, norm_smul, hN, hM, mul_one, Real.norm_of_nonneg ENNReal.toReal_nonneg] at h
    exact (ENNReal.toReal_eq_toReal_iff' hx₁.ne hx₂.ne).mp h
  refine ⟨?_, ?_⟩
  · exact (withDensity_rnDeriv_eq μ ρ ha).symm.trans
      ((withDensity_congr_ae hd).trans (withDensity_rnDeriv_eq ν ρ hb))
  · filter_upwards [ha.ae_le he, ha.ae_le hd, rnDeriv_pos ha,
      ha.ae_le (rnDeriv_lt_top μ ρ)] with x hx hd' hp ht'
    dsimp only [A, B] at hx
    rw [← hd'] at hx
    exact smul_right_injective _ (ENNReal.toReal_pos hp.ne' ht'.ne).ne' hx

end LeanSolid.Math
