module

public import LeanSolid.Constitutive.Hyperelasticity.Ericksen.Spatial.Homogeneity
import LeanSolid.Math.Calculus.Theorems
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Finite tests for necessity

For a given deformation we test two laws in the material invariants.
For an independent spatial metric we test the three coordinates and the
six quadratic monomials in the spatial invariants. Only in the second
problem is flatness a separate hypothesis.
-/

@[expose] public section

noncomputable section
namespace LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.FiniteTests

open LeanSolid.Math LeanSolid.ContinuumMechanics
open Spatial Spatial.Classification
open scoped ContDiff Matrix

variable {Ω D : Set V} {χ : V → V} {c : V → Mat} {X x : V}

/-- Both reference tests are smooth on the entire space of invariant triples. -/
theorem material_tests_smooth :
    IsSmoothEnergy (fun q => q 0) ∧ IsSmoothEnergy (fun q => (q 0) ^ 2 / 2) := by
  refine ⟨isSmoothEnergy_coordinate 0, isSmoothEnergy_of_contDiff ?_⟩
  exact ((contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 0).pow 2).div_const 2

/-- Strong equilibrium for just one law φ(q₁) gives Div (φ'(q₁) F) = 0. -/
theorem div_of_test {φ d : ℝ → ℝ} (hd : ∀ t, HasDerivAt φ (d t) t)
    (he : IsReferenceEquilibriumOn Ω (piolaField (fun q => φ (q 0)) χ) 0) (hx : X ∈ Ω) :
    tensorDivergence (fun Y => d (stretchSq χ Y) • deformationGradient χ Y) X = 0 := by
  let A := fun Y => d (stretchSq χ Y) • deformationGradient χ Y
  have hp : piolaField (fun q => φ (q 0)) χ = fun Y => (2 : ℝ) • A Y :=
    funext fun Y => piola_first_law χ Y (hd _)
  have hb := he.2.2 X hx
  rw [hp, Pi.zero_apply, add_zero] at hb
  funext i
  have hi := congrFun hb i
  have hs (j : Fin 3) : partialDeriv (fun Y => ((2 : ℝ) • A Y) i j) j X =
      2 * partialDeriv (fun Y => A Y i j) j X := by
    change fderiv ℝ ((2 : ℝ) • fun Y => A Y i j) X _ = _
    rw [fderiv_const_smul_field]
    rfl
  simp only [tensorDivergence, hs, ← Finset.mul_sum, Pi.zero_apply] at hi
  exact (mul_eq_zero.mp hi).resolve_left (by norm_num)

/-- The two balances yield precisely the unweighted and weighted equations. -/
theorem div_of_two_tests
    (h₁ : IsReferenceEquilibriumOn Ω (piolaField (fun q => q 0) χ) 0)
    (h₂ : IsReferenceEquilibriumOn Ω (piolaField (fun q => (q 0) ^ 2 / 2) χ) 0) :
    (∀ Y ∈ Ω, tensorDivergence (deformationGradient χ) Y = 0) ∧
    (∀ Y ∈ Ω, tensorDivergence (fun Z => stretchSq χ Z • deformationGradient χ Z) Y = 0) := by
  constructor
  · intro Y hy
    simpa only [one_smul] using div_of_test (φ := id) (d := fun _ => 1) hasDerivAt_id h₁ hy
  · intro Y hy
    refine div_of_test (φ := fun t => t ^ 2 / 2) (d := id) ?_ h₂ hy
    intro t
    have h := ((hasDerivAt_id t).fun_pow 2).div_const 2
    have hd : ((2 : ℕ) : ℝ) * id t ^ (2 - 1 : ℕ) * 1 / 2 = id t := by ring
    rwa [hd] at h

/-- Invertibility of F forces q₁ to be constant once the two divergences vanish. -/
theorem stretch_constant_of_divergences (hΩ : IsBody Ω) (hχ : IsDeformationOn Ω χ)
    (hF : ∀ Y ∈ Ω, tensorDivergence (deformationGradient χ) Y = 0)
    (hQ : ∀ Y ∈ Ω, tensorDivergence (fun Z => stretchSq χ Z • deformationGradient χ Z) Y = 0) :
    ∃ a, ∀ Y ∈ Ω, stretchSq χ Y = a := by
  apply constant_of_partials hΩ (fun _ hy => hχ.stretch_diff hΩ hy)
  intro Y hy k
  have hz := hQ Y hy
  rw [div_scaled_gradient hΩ hχ hy (hχ.stretch_diff hΩ hy), hF Y hy,
    smul_zero, zero_add] at hz
  have hi : IsUnit (deformationGradient χ Y) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (hχ.2 Y hy).ne')
  have hg : coordinateGradient (stretchSq χ) Y = 0 :=
    Matrix.mulVec_injective_of_isUnit hi (hz.trans (Matrix.mulVec_zero _).symm)
  exact congrFun hg k

/-- Harmonicity of each gradient entry and constancy of the sum of their squares
give a single deformation gradient on the body. -/
theorem gradient_constant_of_harmonic_map (hΩ : IsBody Ω) (hχ : IsDeformationOn Ω χ)
    (hF : ∀ Y ∈ Ω, tensorDivergence (deformationGradient χ) Y = 0)
    {a : ℝ} (ha : ∀ Y ∈ Ω, stretchSq χ Y = a) (hx : X ∈ Ω) :
    ∀ Y ∈ Ω, deformationGradient χ Y = deformationGradient χ X := by
  have harmonic (p : Fin 3 × Fin 3) (Y : V) (hy : Y ∈ Ω) : laplacian (entry χ p) Y = 0 :=
    harmonic_partial hΩ.1 (hχ.component_c3 hΩ p.1)
      (fun _ hz => congrFun (hF _ hz) p.1) hy p.2
  have hsum (Z : V) (hZ : Z ∈ Ω) : ∑ p, (entry χ p Z) ^ 2 = a :=
    (stretchSq_eq_sum χ Z).symm.trans (ha Z hZ)
  intro Y hy
  ext i j
  obtain ⟨b, hb⟩ := constant_of_partials (f := entry χ (i, j)) hΩ
    (fun Z hZ => (hχ.entry_c2 hΩ (i, j) Z hZ).differentiableAt (by norm_num))
    (fun _ hZ => flat_harmonic_family hΩ.1 (hχ.entry_c2 hΩ) harmonic hsum hZ (i, j))
  exact (hb Y hy).trans (hb X hx).symm

/-- Necessity for a prescribed deformation requires just q₁ and q₁²/2. -/
theorem affine_of_two_tests (hΩ : IsBody Ω) (hχ : IsDeformationOn Ω χ)
    (h₁ : IsReferenceEquilibriumOn Ω (piolaField (fun q => q 0) χ) 0)
    (h₂ : IsReferenceEquilibriumOn Ω (piolaField (fun q => (q 0) ^ 2 / 2) χ) 0) :
    IsAffineOn Ω χ := by
  obtain ⟨hF, hQ⟩ := div_of_two_tests h₁ h₂
  obtain ⟨a, ha⟩ := stretch_constant_of_divergences hΩ hχ hF hQ
  obtain ⟨Y, hy⟩ := hΩ.2.nonempty
  have hg := gradient_constant_of_harmonic_map hΩ hχ hF ha hy
  apply (Homogeneity.constant_inverse_left_iff_affine hΩ hχ).mp
  refine ⟨_, (leftCauchyGreen_posDef _ (hχ.2 Y hy).ne').inv, ?_⟩
  intro Z hz
  rw [hg Z hz]

/-- The three coordinate laws and the six products with n ≤ m, including squares.
The hypotheses are strong spatial balances with zero body force. -/
def SpatialTestsOn (D : Set V) (c : V → Mat) : Prop :=
  (∀ n : Fin 3, IsSpatialEquilibriumOn D (spatialStress (fun s => s n) c) 0) ∧
  (∀ n m : Fin 3, n ≤ m →
    IsSpatialEquilibriumOn D (spatialStress (fun s => s n * s m) c) 0)

/-- The coordinate tests isolate the three first-order coefficients (3.1). -/
theorem flux_of_tests (hc : IsMetricOn D c) (ht : SpatialTestsOn D c)
    (hx : x ∈ D) (n : Fin 3) :
    tensorDivergence (fun y => fluxCoeff (c y) n) x = 0 := by
  rw [← residual_coordinate]
  exact (spatial_equilibrium_iff_residual hc (coordinate_energy n)).mp (ht.1 n) x hx

/-- Symmetry of the paired coefficient in (3.2) lets one use only the upper triangle. -/
theorem mixed_of_tests (hc : IsMetricOn D c) (ht : SpatialTestsOn D c)
    (hx : x ∈ D) (n m : Fin 3) :
    mixedTerm c x n m + mixedTerm c x m n = 0 := by
  have ordered (i j : Fin 3) (hij : i ≤ j) :
      mixedTerm c x i j + mixedTerm c x j i = 0 := by
    have h := (spatial_equilibrium_iff_residual hc (product_energy i j)).mp
      (ht.2 i j hij) x hx
    rw [residual_product (flux_of_tests hc ht hx)] at h
    exact (smul_eq_zero.mp h).resolve_left (density_pos (hc.2.1 x hx)).ne'
  rcases le_total n m with h | h
  · exact ordered n m h
  · rw [add_comm]
    exact ordered m n h

/-- A C² germ at the current invariant triple suffices for the algebraic residual.
The mixed partials enter only through their symmetric Hessian. -/
theorem residual_of_tests (hc : IsMetricOn D c) (ht : SpatialTestsOn D c) (hx : x ∈ D)
    {W : V → ℝ} (hw : ContDiffAt ℝ 2 W (principalInvariants (c x))) :
    paperResidual W c x = 0 := by
  rw [residual_second (flux_of_tests hc ht hx),
    hessian_contraction_zero (partial_partial_comm_at hw) (mixed_of_tests hc ht hx),
    smul_zero]

/-- For a flat spatial metric, the nine tested balances imply admissibility. -/
theorem admissible_of_tests (hc : IsMetricOn D c) (hf : IsFlatOn D c)
    (ht : SpatialTestsOn D c) : IsAdmissibleOn D c := by
  refine ⟨hc, hf, ?_⟩
  intro W hw y hy
  exact residual_of_tests hc ht hy ((energy_smooth_at hw (hc.2.1 y hy)).of_le (by simp))

/-- Necessity for an independent metric, with only the nine spatial balance tests. -/
theorem constant_of_spatial_tests (hd : IsConnected D) (hc : IsMetricOn D c)
    (hf : IsFlatOn D c) (ht : SpatialTestsOn D c) :
    ∃ a : Mat, a.PosDef ∧ ∀ y ∈ D, c y = a :=
  admissible_constant hd (admissible_of_tests hc hf ht)

end LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.FiniteTests
