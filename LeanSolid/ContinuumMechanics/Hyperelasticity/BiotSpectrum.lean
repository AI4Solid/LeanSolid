module

public import LeanSolid.ContinuumMechanics.Hyperelasticity.BiotResponse
public import LeanSolid.ContinuumMechanics.Hyperelasticity.BiotFourier
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace LeanSolid.ContinuumMechanics.Hyperelasticity
open LeanSolid.Math

open MeasureTheory
open scoped FourierTransform

/-- Spectral normal response on the real surface in the compressed state,
with zero tangential load. V is the displacement spectrum and q the physical
normal traction per initial area. The two real phase amplitudes are solved
separately at every nonzero frequency. No point mass at zero is represented. -/
def BiotNormalSpectrum (m k : ℝ) (q V : ℝ → ℂ) : Prop :=
  Integrable V ∧ ∀ ξ : ℝ, ξ ≠ 0 →
    (∃ A B, biotLoaded m (biotWavenumber ξ) k A B (V ξ).re (𝓕 q ξ).re) ∧
    (∃ A B, biotLoaded m (biotWavenumber ξ) k A B (V ξ).im (𝓕 q ξ).im)

/-- Spectrum of normal deflection for an unstressed half-space of
shear modulus m under normal traction q. Use m positive and require this
spectrum to be integrable for pointwise superposition. -/
def biotNaturalSpectrum (m : ℝ) (q : ℝ → ℂ) (ξ : ℝ) : ℂ :=
  (2*m*biotWavenumber ξ)⁻¹ • 𝓕 q ξ

private theorem spectrum_iff {m k : ℝ} (hm : 0 < m) (hk : 0 < k)
    (hr : biotRigidity k ≠ 0) (q V : ℝ → ℂ) :
    BiotNormalSpectrum m k q V ↔ Integrable V ∧ ∀ ξ : ℝ, ξ ≠ 0 →
      V ξ = (biotRigidity k)⁻¹ • biotNaturalSpectrum m q ξ := by
  unfold BiotNormalSpectrum
  apply and_congr_right
  intro _
  apply forall_congr'
  intro ξ
  apply forall_congr'
  intro hξ
  have hl : 0 < biotWavenumber ξ :=
    abs_pos.mpr (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hξ)
  rw [biot_loaded_displacement hm hl hk hr, biot_loaded_displacement hm hl hk hr,
    Complex.ext_iff]
  have re (r : ℝ) (z : ℂ) : (r • z).re = r*z.re := by simp
  have im (r : ℝ) (z : ℂ) : (r • z).im = r*z.im := by simp
  simp only [biotNaturalSpectrum, re, im,
    div_eq_mul_inv, mul_inv_rev]
  constructor <;> rintro ⟨ha,hb⟩ <;> constructor <;> first | rw [ha]; ring1 | rw [hb]; ring1

/-- Biot pp. 179–180. For any invertible Fourier load with integrable
natural displacement spectrum, the prestrained displacement exists and is
uniquely determined pointwise by the effective modulus. This concerns
normal surface response only, without reconstructing tangential motion. -/
theorem biot_distributed_load {m k : ℝ} (hm : 0 < m) (hk : 0 < k)
    (hr : biotRigidity k ≠ 0) {q : ℝ → ℂ}
    (hc : Continuous q) (hq : Integrable q) (hf : Integrable (𝓕 q))
    (hi : Integrable (biotNaturalSpectrum m q)) :
    𝓕⁻ (𝓕 q) = q ∧
    (∃ V, BiotNormalSpectrum m k q V) ∧
    ∀ V, BiotNormalSpectrum m k q V →
      𝓕⁻ V = (biotRigidity k)⁻¹ • 𝓕⁻ (biotNaturalSpectrum m q) := by
  refine ⟨hc.fourierInv_fourier_eq hq hf, ?_, ?_⟩
  · refine ⟨(biotRigidity k)⁻¹ • biotNaturalSpectrum m q, ?_⟩
    rw [spectrum_iff hm hk hr]
    exact ⟨hi.smul _, fun _ _ => rfl⟩
  · intro V hv
    rw [spectrum_iff hm hk hr] at hv
    have hae : V =ᵐ[volume] (biotRigidity k)⁻¹ • biotNaturalSpectrum m q := by
      filter_upwards [(volume : Measure ℝ).ae_ne 0] with ξ hξ
      exact hv.2 ξ hξ
    funext x
    rw [Real.fourierInv_congr_ae hae]
    simp [Real.fourierInv_eq, Circle.smul_def, ← MeasureTheory.integral_const_mul,
      mul_left_comm]

end LeanSolid.ContinuumMechanics.Hyperelasticity
