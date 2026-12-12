module

public import LeanSolid.Elastostatics.Eshelby.FourierEquilibrium
import Mathlib.Tactic.Ring

/-! # Antisymmetry of the displacement response under source interchange -/

@[expose] public section
namespace LeanSolid.Elastostatics.Eshelby
open LeanSolid.Math MeasureTheory
open scoped FourierTransform ComplexConjugate

local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "H" => Lp ℂ 2 (volume : Measure E)

/-- Complex Plancherel representative before taking the real Cartesian part. -/
noncomputable def spectralDisplacement (lam mu : ℝ) (τ : Tensor 3)
    (hm : mu ≠ 0) (hl : lam + 2 * mu ≠ 0) (j : Fin 3)
    {f : E → ℂ} (hf : Integrable f) (hf₂ : MemLp f 2 volume) : H :=
  𝓕⁻ ((memLp_displacementSpectrum lam mu τ hm hl j hf hf₂).toLp
    (displacementSpectrum lam mu τ f j))

private theorem imaginary_multiplier (p : ℝ) (z w : ℂ) :
    inner ℂ w ((-Complex.I / (2 * Real.pi)) * ((p : ℂ) * z)) =
      -inner ℂ ((-Complex.I / (2 * Real.pi)) * ((p : ℂ) * w)) z := by
  simp [map_div₀, map_ofNat]
  ring

/-- The purely imaginary multiplier is skew-adjoint on integrable L² inputs. -/
theorem spectralDisplacement_skew (lam mu : ℝ) (τ : Tensor 3)
    (hm : mu ≠ 0) (hl : lam + 2 * mu ≠ 0) (j : Fin 3)
    {f g : E → ℂ} (hf : Integrable f) (hf₂ : MemLp f 2 volume)
    (hg : Integrable g) (hg₂ : MemLp g 2 volume) :
    inner ℂ (hg₂.toLp g) (spectralDisplacement lam mu τ hm hl j hf hf₂) =
      -inner ℂ (spectralDisplacement lam mu τ hm hl j hg hg₂) (hf₂.toLp f) := by
  rw [← Lp.inner_fourier_eq, ← Lp.inner_fourier_eq (spectralDisplacement _ _ _ _ _ _ hg hg₂)]
  simp only [spectralDisplacement, FourierTransform.fourier_fourierInv_eq, L2.inner_def]
  rw [← integral_neg]
  apply integral_congr_ae
  filter_upwards [fourierIntegral_ae_eq_plancherel hf hf₂,
    fourierIntegral_ae_eq_plancherel hg hg₂,
    (memLp_displacementSpectrum lam mu τ hm hl j hf hf₂).coeFn_toLp,
    (memLp_displacementSpectrum lam mu τ hm hl j hg hg₂).coeFn_toLp] with x h₁ h₂ h₃ h₄
  rw [← h₁, ← h₂, h₃, h₄]
  exact imaginary_multiplier _ _ _

theorem region_inner_real {s : Set (Vector 3)} (hs : MeasurableSet s) (hf : volume s ≠ ⊤)
    (u : H) :
    (inner ℂ ((memLp_regionFourierIndicator hs hf).toLp (regionFourierIndicator s)) u).re =
      ∫ x in s, realCartesianL2 u x := by
  let A := Sobolev.Domain.coordinates ⁻¹' s
  have hA : MeasurableSet A := hs.preimage Sobolev.Domain.coordinates.continuous.measurable
  have hv : volume A ≠ ⊤ := by
    unfold A
    rw [Sobolev.Domain.coordinates_measurePreserving.measure_preimage hs.nullMeasurableSet]
    exact hf
  have he : inner ℂ ((memLp_regionFourierIndicator hs hf).toLp (regionFourierIndicator s)) u =
      ∫ x in A, u x := by
    rw [L2.inner_def, ← integral_indicator hA]
    apply integral_congr_ae
    filter_upwards [(memLp_regionFourierIndicator hs hf).coeFn_toLp] with x hx
    rw [hx]
    change inner ℂ (A.indicator (fun _ => (1 : ℂ)) x) (u x) = A.indicator u x
    by_cases h : x ∈ A <;> simp [h]
  have hi : IntegrableOn u A := integrableOn_Lp_of_measure_ne_top u fact_one_le_two_ennreal.elim hv
  rw [he]
  change Complex.reCLM (∫ x in A, u x) = _
  rw [← Complex.reCLM.integral_comp_comm hi]
  have hp := Sobolev.Domain.coordinates_symm_measurePreservingOn A
  unfold A at hp
  rw [Set.image_preimage_eq _ Sobolev.Domain.coordinates.surjective] at hp
  rw [← hp.integral_comp' (fun x => Complex.reCLM (u x))]
  exact integral_congr_ae (ae_restrict_of_ae (realCartesianL2_ae u).symm)


/-- Interchanging the source and observation regions reverses the integrated
displacement for the same uniform eigenstrain. -/
theorem fourierRegion_integral_skew {s t : Set (Vector 3)}
    (hs : MeasurableSet s) (hf : volume s ≠ ⊤) (ht : MeasurableSet t) (hg : volume t ≠ ⊤)
    (lam mu : ℝ) (ε : Tensor 3) (hm : mu ≠ 0) (hl : lam + 2 * mu ≠ 0) (j : Fin 3) :
    (∫ x in t, ((fourierRegionEigenstrainDisplacement hs hf lam mu ε hm hl :
      Sobolev.G 3).ofLp.1 j) x) =
    -(∫ x in s, ((fourierRegionEigenstrainDisplacement ht hg lam mu ε hm hl :
      Sobolev.G 3).ofLp.1 j) x) := by
  let τ := LinearElasticity.stress lam mu ε
  let U := spectralDisplacement lam mu τ hm hl j (integrable_regionFourierIndicator hs hf)
    (memLp_regionFourierIndicator hs hf)
  let V := spectralDisplacement lam mu τ hm hl j (integrable_regionFourierIndicator ht hg)
    (memLp_regionFourierIndicator ht hg)
  change (∫ x in t, realCartesianL2 U x) = -(∫ x in s, realCartesianL2 V x)
  rw [← region_inner_real ht hg, ← region_inner_real hs hf]
  have he := spectralDisplacement_skew lam mu τ hm hl j (integrable_regionFourierIndicator hs hf)
    (memLp_regionFourierIndicator hs hf) (integrable_regionFourierIndicator ht hg)
    (memLp_regionFourierIndicator ht hg)
  rw [he, Complex.neg_re]
  exact congrArg Neg.neg (inner_re_symm (𝕜 := ℂ) V ((memLp_regionFourierIndicator hs hf).toLp _))


end LeanSolid.Elastostatics.Eshelby
