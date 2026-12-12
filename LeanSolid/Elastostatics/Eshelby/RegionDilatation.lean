module

public import LeanSolid.Elastostatics.Eshelby.RegionEnergy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-! # Shape independence of dilatational energy for finite-volume sources -/

@[expose] public section
namespace LeanSolid.Elastostatics.Eshelby
open LeanSolid.Math MeasureTheory Sobolev
open scoped FourierTransform
local notation "E" => EuclideanSpace ℝ (Fin 3)

private theorem hydrostatic_multiplier (lam mu b : ℝ) (hm : mu ≠ 0)
    (hl : lam + 2 * mu ≠ 0) (ξ : Vector 3) (hx : ξ ⬝ᵥ ξ ≠ 0) :
    ξ ⬝ᵥ displacementPolarization lam mu (LinearElasticity.stress lam mu (b • 1)) ξ =
      (3 * lam + 2 * mu) / (lam + 2 * mu) * b := by
  let τ := LinearElasticity.stress lam mu (b • (1 : Tensor 3))
  have ht : τ = ((3 * lam + 2 * mu) * b) • (1 : Tensor 3) := by
    unfold τ LinearElasticity.stress
    rw [Matrix.trace_smul]
    simp
    module
  have h := congrArg (fun w => ξ ⬝ᵥ w)
    (acoustic_mulVec_displacementPolarization lam mu τ ξ hm hl hx)
  rw [acoustic, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, dotProduct_add, dotProduct_smul,
    dotProduct_smul, dotProduct_smul] at h
  have he : τ.mulVec ξ = ((3 * lam + 2 * mu) * b) • ξ := by
    rw [ht, Matrix.smul_mulVec, Matrix.one_mulVec]
  rw [he, dotProduct_smul] at h
  simp only [smul_eq_mul, op_smul_eq_mul] at h
  change ξ ⬝ᵥ displacementPolarization lam mu τ ξ = _
  field_simp
  apply mul_left_cancel₀ hx
  linear_combination h

private theorem trace_spectrum_dilatation (lam mu b : ℝ) (hm : mu ≠ 0)
    (hl : lam + 2 * mu ≠ 0) {f : E → ℂ} (h₁ : Integrable f) (h₂ : MemLp f 2 volume) :
    let τ := LinearElasticity.stress lam mu (b • (1 : Tensor 3))
    let c := (3 * lam + 2 * mu) / (lam + 2 * mu) * b
    let v := fun l => (memLp_gradientSpectrum lam mu τ hm hl l l h₁ h₂).toLp
      (gradientSpectrum lam mu τ f l l)
    ∑ l, v l = (c : ℂ) • 𝓕 (h₂.toLp f) := by
  intro τ c v
  have hdiag (l : Fin 3) : (fun x => v l x) =ᵐ[volume] gradientSpectrum lam mu τ f l l :=
    MemLp.coeFn_toLp _
  apply Lp.ext
  filter_upwards [Lp.coeFn_finsetSum Finset.univ v, ae_all_iff.mpr hdiag,
    Lp.coeFn_smul (c : ℂ) (𝓕 (h₂.toLp f) : Lp ℂ 2 volume),
    (fourierIntegral_ae_eq_plancherel h₁ h₂).symm, (volume : Measure E).ae_ne 0]
    with x hx hd hs hf hn
  rw [hx, Finset.sum_apply, hs, Pi.smul_apply, hf, smul_eq_mul]
  have hξ : x.ofLp ⬝ᵥ x.ofLp ≠ 0 := fun h => hn (WithLp.ofLp_injective 2 (dotProduct_self_eq_zero.mp h))
  have he : x.ofLp ⬝ᵥ displacementPolarization lam mu τ x.ofLp = c :=
    hydrostatic_multiplier lam mu b hm hl _ hξ
  rw [← he]
  simp only [hd, gradientSpectrum, dotProduct, Complex.ofReal_sum, Complex.ofReal_mul,
    Finset.sum_mul, mul_assoc]

/-- The weak divergence is a constant times the indicator, including
zero dilatation in the exterior. No regularity of the boundary is needed. -/
theorem div_fourierRegion_dilatation {s : Set (Vector 3)} (hs : MeasurableSet s)
    (hf : volume s ≠ ⊤) (lam mu b : ℝ) (hm : mu ≠ 0) (hl : lam + 2 * mu ≠ 0) :
    let U := fourierRegionEigenstrainDisplacement hs hf lam mu (b • 1) hm hl
    div (U : G 3) = indicatorConstLp 2 hs hf
      ((3 * lam + 2 * mu) / (lam + 2 * mu) * b) := by
  intro U
  let τ := LinearElasticity.stress lam mu (b • (1 : Tensor 3))
  let c := (3 * lam + 2 * mu) / (lam + 2 * mu) * b
  let f := regionFourierIndicator s
  have h₁ := integrable_regionFourierIndicator hs hf
  have h₂ := memLp_regionFourierIndicator hs hf
  let v := fun l => (memLp_gradientSpectrum lam mu τ hm hl l l h₁ h₂).toLp
      (gradientSpectrum lam mu τ f l l)
  have he : ∑ l, v l = (c : ℂ) • 𝓕 (h₂.toLp f) :=
    trace_spectrum_dilatation lam mu b hm hl h₁ h₂
  rw [← realCartesianL2_regionFourierIndicator, div_apply]
  change ∑ l, realCartesianL2 (𝓕⁻ (v l)) = c • realCartesianL2 (h₂.toLp f)
  rw [← map_sum, ← FourierTransform.fourierInv_sum, he, FourierTransform.fourierInv_smul,
    FourierTransform.fourierInv_fourier_eq, show (c : ℂ) • h₂.toLp f = c • h₂.toLp f from
      algebraMap_smul ℂ c _, map_smul]

/-- Crum's shape-independent energy formula following (2.21), for any
measurable region of finite volume. -/
theorem regionStoredEnergy_dilatation {s : Set (Vector 3)} (hs : MeasurableSet s)
    (hf : volume s ≠ ⊤) (lam mu b : ℝ) (hm : 0 < mu) (hb : 0 < 3 * lam + 2 * mu) :
    let hl : lam + 2 * mu ≠ 0 := by linarith
    let ε := b • (1 : Tensor 3)
    regionStoredEnergy s lam mu ε
      (fourierRegionEigenstrainDisplacement hs hf lam mu ε hm.ne' hl) =
      volume.real s * (2 * mu * (3 * lam + 2 * mu) / (lam + 2 * mu) * b ^ 2) := by
  intro hl ε
  clear_value hl
  let U := fourierRegionEigenstrainDisplacement hs hf lam mu ε hm.ne' hl
  let c := (3 * lam + 2 * mu) / (lam + 2 * mu) * b
  have ht := trace_weakStrainTensor_ae (U : G 3)
  have hd : div (U : G 3) = indicatorConstLp 2 hs hf c :=
    div_fourierRegion_dilatation hs hf lam mu b hm.ne' hl
  rw [hd] at ht
  have he : (fun x => contract (LinearElasticity.stress lam mu (weakStrainTensor U x - ε)) ε)
      =ᵐ[volume.restrict s] fun _ => b * ((3 * lam + 2 * mu) * (c - b * 3)) := by
    filter_upwards [ae_restrict_of_ae ht, ae_restrict_mem hs, ae_restrict_of_ae
      (indicatorConstLp_coeFn (p := 2) (μ := volume) (hs := hs) (hμs := hf) (c := c))]
      with x hx hxs hi
    rw [hi, Set.indicator_of_mem hxs] at hx
    rw [show ε = b • (1 : Tensor 3) from rfl, contract_smul_right, contract_comm,
      contract_one_left, LinearElasticity.trace_stress, Matrix.trace_sub, hx]
    simp [Matrix.trace_smul]
  rw [regionStoredEnergy_fourier hs hf lam mu ε (by simp [ε]) hm.ne' hl,
    integral_congr_ae he, setIntegral_const, smul_eq_mul]
  unfold c
  clear he ht hd U
  generalize hd' : lam + 2 * mu = d at hl ⊢
  field_simp
  subst d
  ring

end LeanSolid.Elastostatics.Eshelby
