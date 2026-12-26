module

public import LeanSolid.Constitutive.Hyperelasticity.Ericksen.Spatial.Representation.Orbit
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! # Fourier inversion averaged over the six labeled axes -/

@[expose] public section

noncomputable section
namespace LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial.Representation

open MeasureTheory Real
open scoped ContDiff FourierTransform RealInnerProductSpace

/-- Euclidean frequency space dual to eigenvalue triples. -/
abbrev Frequency := EuclideanSpace ℝ (Fin 3)

/-- Coordinates of the Euclidean frequency space in the Cartesian vector type. -/
def coordinates : Frequency ≃L[ℝ] V :=
  PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)

/-- Plane wave with frequency ξ evaluated at the eigenvalue triple u. -/
def wave (u : V) (ξ : Frequency) : ℂ :=
  Complex.exp (↑(2 * π * ⟪ξ, coordinates.symm u⟫) * Complex.I)

theorem fourier_data {f : V → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ∃ g : SchwartzMap Frequency ℂ, ∀ u : V, (∫ ξ, wave u ξ * g ξ) = (f u : ℂ) := by
  let F : SchwartzMap Frequency ℂ :=
    ((hc.comp_homeomorph coordinates.toHomeomorph).comp_left (g := Complex.ofRealCLM)
      (map_zero _)).toSchwartzMap (Complex.ofRealCLM.contDiff.comp (hf.comp coordinates.contDiff))
  refine ⟨𝓕 F, fun u => ?_⟩
  have hi : Integrable (𝓕 (⇑F)) := by
    rw [← SchwartzMap.fourier_coe]
    exact (𝓕 F).integrable
  have he := F.integrable.fourierInv_fourier_eq hi (F.continuous.continuousAt
    (x := coordinates.symm u))
  rw [Real.fourierInv_eq', ← SchwartzMap.fourier_coe] at he
  exact he

theorem wave_integrable (u : V) (g : SchwartzMap Frequency ℂ) :
    Integrable (fun ξ => wave u ξ * g ξ) := by
  have hw : Continuous (wave u) := by unfold wave; fun_prop
  apply g.integrable.bdd_mul (c := 1) hw.aestronglyMeasurable
  exact Filter.Eventually.of_forall fun ξ => (Complex.norm_exp_ofReal_mul_I _).le

/-- The labels run through the permutations, even when some entries agree. -/
def labels : Fin 6 → Equiv.Perm (Fin 3) :=
  ![1, Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2,
    Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.swap 1 2 * Equiv.swap 0 1]

/-- Average of a plane wave over the six permutations of the eigenvalues. -/
def averagedWave (u : V) (ξ : Frequency) : ℂ :=
  6⁻¹ * ∑ i, wave (u ∘ labels i) ξ

theorem symmetric_fourier_data {f : V → ℝ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (hs : PermInvariantOn Set.univ f) :
    ∃ g : SchwartzMap Frequency ℂ, ∀ u : V,
      (∫ ξ, averagedWave u ξ * g ξ) = (f u : ℂ) := by
  obtain ⟨g, hg⟩ := fourier_data hf hc
  refine ⟨g, fun u => ?_⟩
  simp only [averagedWave, mul_assoc, Finset.sum_mul]
  rw [integral_const_mul, integral_finsetSum _ (fun i _ => wave_integrable (u ∘ labels i) g)]
  simp [hg, hs u (Set.mem_univ u)]

/-- The complex exponent `2πit`. -/
def phase (t : ℝ) : ℂ := ↑(2 * π * t) * Complex.I

theorem wave_product (u : V) (ξ : Frequency) :
    wave u ξ = Complex.exp (phase (ξ 0) * u 0) * Complex.exp (phase (ξ 1) * u 1) *
      Complex.exp (phase (ξ 2) * u 2) := by
  rw [← Complex.exp_add, ← Complex.exp_add, wave, EuclideanSpace.inner_eq_star_dotProduct]
  congr 1
  change ↑(2 * π * (u ⬝ᵥ star ξ.ofLp)) * Complex.I = _
  simp [dotProduct, Fin.sum_univ_three, phase]
  ring

end LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial.Representation
