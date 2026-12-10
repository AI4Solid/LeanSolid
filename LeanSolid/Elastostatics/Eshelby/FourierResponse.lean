module

public import LeanSolid.Elastostatics.Eshelby.AngularTensor
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Tactic.FieldSimp

/-! # Elastic displacement polarization at a general Fourier frequency -/

@[expose] public section

namespace LeanSolid.Elastostatics.Eshelby

open LeanSolid.Math

/-- Displacement amplitude obtained by solving the real acoustic equation
with polarization traction `τ ξ`. The Fourier derivative factor and the
transform of the inclusion indicator multiply this amplitude separately. -/
noncomputable def displacementPolarization (lam mu : ℝ) (τ : Tensor 3) (ξ : Vector 3) : Vector 3 :=
  (inverseAcoustic lam mu ξ).mulVec (τ.mulVec ξ)

theorem acoustic_mulVec_displacementPolarization (lam mu : ℝ) (τ : Tensor 3) (ξ : Vector 3)
    (hμ : mu ≠ 0) (hLong : lam + 2 * mu ≠ 0) (hξ : ξ ⬝ᵥ ξ ≠ 0) :
    (acoustic lam mu ξ).mulVec (displacementPolarization lam mu τ ξ) = τ.mulVec ξ := by
  rw [displacementPolarization, Matrix.mulVec_mulVec,
    acoustic_mul_inverseAcoustic lam mu ξ hμ hLong hξ, Matrix.one_mulVec]

/-- The displacement polarization is a Fourier multiplier of order minus
one. The signed scaling also gives the oddness under frequency reversal. -/
theorem displacementPolarization_smul (lam mu : ℝ) (τ : Tensor 3) (c : ℝ) (ξ : Vector 3)
    (hc : c ≠ 0) (hμ : mu ≠ 0) (hLong : lam + 2 * mu ≠ 0) (hξ : ξ ⬝ᵥ ξ ≠ 0) :
    displacementPolarization lam mu τ (c • ξ) = c⁻¹ • displacementPolarization lam mu τ ξ := by
  unfold displacementPolarization
  rw [inverseAcoustic_smul lam mu c ξ hc hμ hLong hξ, Matrix.mulVec_smul,
    Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul]
  have h : (c ^ 2)⁻¹ * c = c⁻¹ := by field_simp [hc]
  rw [h]

/-- The acoustic equation is exactly the constitutive plane-wave equation
for the polarized displacement. -/
theorem stress_displacementPolarization_mulVec (lam mu : ℝ) (τ : Tensor 3) (ξ : Vector 3)
    (hμ : mu ≠ 0) (hLong : lam + 2 * mu ≠ 0) (hξ : ξ ⬝ᵥ ξ ≠ 0) :
    (LinearElasticity.stress lam mu
      (symPart (Matrix.vecMulVec (displacementPolarization lam mu τ ξ) ξ))).mulVec ξ =
        τ.mulVec ξ := by
  rw [stress_symPart_mulVec_eq_acoustic,
    acoustic_mulVec_displacementPolarization lam mu τ ξ hμ hLong hξ]

/-- Continuity of one component of the response off the zero frequency. -/
theorem continuousOn_displacementPolarization (lam mu : ℝ) (τ : Tensor 3) (j : Fin 3)
    (hμ : mu ≠ 0) (hLong : lam + 2 * mu ≠ 0) :
    ContinuousOn (fun ξ : Vector 3 => displacementPolarization lam mu τ ξ j)
      {ξ | ξ ≠ 0} := by
  let D : Set (Vector 3) := {ξ | ξ ≠ 0}
  let q (ξ : Vector 3) := ξ ⬝ᵥ ξ
  have hq : Continuous q := continuous_finsetSum _ fun i _ =>
    (continuous_apply i).mul (continuous_apply i)
  have hd (ξ : Vector 3) (hξ : ξ ∈ D) : q ξ ≠ 0 := fun h => hξ (dotProduct_self_eq_zero.mp h)
  have hN (k : Fin 3) : ContinuousOn (fun ξ : Vector 3 => inverseAcoustic lam mu ξ j k) D := by
    change ContinuousOn (fun ξ => (mu * q ξ)⁻¹ * (1 : Tensor 3) j k -
      ((lam + mu) / (mu * (lam + 2 * mu) * q ξ ^ 2)) * (ξ j * ξ k)) D
    exact (((continuous_const.mul hq).continuousOn.inv₀ fun ξ hx =>
      mul_ne_zero hμ (hd ξ hx)).mul continuousOn_const).sub
      ((continuousOn_const.div (continuousOn_const.mul (hq.continuousOn.pow 2))
        fun ξ hx => mul_ne_zero (mul_ne_zero hμ hLong) (pow_ne_zero _ (hd ξ hx))).mul
          (((continuous_apply j).mul (continuous_apply k)).continuousOn))
  have hτ (k : Fin 3) : Continuous (fun ξ : Vector 3 => τ.mulVec ξ k) := by
    change Continuous (fun ξ : Vector 3 => ∑ l, τ k l * ξ l)
    exact continuous_finsetSum _ fun l _ => continuous_const.mul (continuous_apply l)
  change ContinuousOn (fun ξ => ∑ k, inverseAcoustic lam mu ξ j k * τ.mulVec ξ k) D
  exact continuousOn_finsetSum _ fun k _ => (hN k).mul (hτ k).continuousOn

theorem measurable_displacementPolarization (lam mu : ℝ) (τ : Tensor 3) (j : Fin 3)
    (hμ : mu ≠ 0) (hLong : lam + 2 * mu ≠ 0) :
    Measurable (fun ξ : Vector 3 => displacementPolarization lam mu τ ξ j) :=
  measurable_of_continuousOn_compl_singleton 0
    (continuousOn_displacementPolarization lam mu τ j hμ hLong)

/-- Each displacement-polarization component is bounded by a constant times
the reciprocal of the Euclidean frequency norm. The constant comes from
continuity on the compact unit sphere and the exact homogeneity. -/
theorem norm_displacementPolarization_le_inv_norm (lam mu : ℝ) (τ : Tensor 3) (j : Fin 3)
    (hμ : mu ≠ 0) (hLong : lam + 2 * mu ≠ 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : EuclideanSpace ℝ (Fin 3),
      ‖displacementPolarization lam mu τ x.ofLp j‖ ≤ K * ‖x‖⁻¹ := by
  have hcont : ContinuousOn (fun x : EuclideanSpace ℝ (Fin 3) =>
      displacementPolarization lam mu τ x.ofLp j) (Metric.sphere 0 1) := by
    apply (continuousOn_displacementPolarization lam mu τ j hμ hLong).comp
      (PiLp.continuous_ofLp 2 _).continuousOn
    intro x hx
    have hunit : ‖x‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hx
    intro hz
    have : x = 0 := by
      simpa only [WithLp.toLp_ofLp, WithLp.toLp_zero] using congrArg (WithLp.toLp 2) hz
    simp [this] at hunit
  obtain ⟨C, hC⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ (Fin 3)) 1).exists_bound_of_continuousOn hcont
  refine ⟨max C 0, le_max_right _ _, fun x => ?_⟩
  by_cases hx : x = 0
  · subst x
    simp [displacementPolarization]
  let r := ‖x‖
  have hr : 0 < r := norm_pos_iff.mpr hx
  let n : EuclideanSpace ℝ (Fin 3) := r⁻¹ • x
  have hn : n ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    rw [Metric.mem_sphere, dist_zero_right]
    change ‖r⁻¹ • x‖ = 1
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_cancel₀ hr.ne']
  have hn' : n.ofLp ⬝ᵥ n.ofLp ≠ 0 := by
    have hu : ‖n‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hn
    change (∑ i, n i * n i) ≠ 0
    simp_rw [← pow_two, ← EuclideanSpace.real_norm_sq_eq, hu]
    norm_num
  have hnx : r • n = x := by
    change r • (r⁻¹ • x) = x
    rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  have hscale : displacementPolarization lam mu τ x.ofLp =
      r⁻¹ • displacementPolarization lam mu τ n.ofLp := by
    calc
      _ = displacementPolarization lam mu τ (r • n.ofLp) := by
        rw [← hnx]
        rfl
      _ = _ := displacementPolarization_smul lam mu τ r n.ofLp hr.ne' hμ hLong hn'
  rw [hscale, Pi.smul_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), mul_comm]
  exact mul_le_mul_of_nonneg_right ((hC n hn).trans (le_max_left _ _)) (inv_nonneg.mpr hr.le)

end LeanSolid.Elastostatics.Eshelby
