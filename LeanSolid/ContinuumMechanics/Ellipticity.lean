/- Adapted from raphos-com/lean-mechanics, ContinuumMechanics/Constitutive/Ellipticity.lean at 7e41dfe (Apache-2.0). -/
module

public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import LeanSolid.LinearElasticity.Waves
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Isotropic acoustic response

The normal and polarization belong to the same real inner product space.
For a unit normal in Cartesian coordinates we recover the matrix action of
LeanSolid.LinearElasticity.Waves. For arbitrary normals we split the quadratic
form into transverse and longitudinal contributions before estimating it.
The original theorem statements follow the credited development above.
-/

open scoped InnerProductSpace
open Module

noncomputable section

namespace LeanSolid.ContinuumMechanics.Ellipticity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The **acoustic tensor** `A(n) = μ |n|² I + (λ + μ) n ⊗ n` of an isotropic material. -/
def acoustic (lam μ : ℝ) (n : E) : (E →L[ℝ] E) := (μ * ‖n‖ ^ 2) • (1 : (E →L[ℝ] E)) + (lam + μ) • (InnerProductSpace.rankOne ℝ n n)

variable {lam μ : ℝ}

theorem acoustic_apply (n m : E) :
    acoustic lam μ n m = (μ * ‖n‖ ^ 2) • m + ((lam + μ) * ⟪n, m⟫_ℝ) • n := by
  simp [acoustic, smul_smul]

/-- In a fixed orthonormal Cartesian frame, the unit-normal operator agrees
componentwise with the acoustic matrix used by the linear wave model. -/
theorem acoustic_cartesian {d : ℕ} (n a : EuclideanSpace ℝ (Fin d)) (hn : ‖n‖ = 1) :
    ⇑(acoustic lam μ n a) =
      (LinearElasticity.Waves.acoustic lam μ (⇑n)).mulVec (⇑a) := by
  have h : ⟪n, a⟫_ℝ = dotProduct (⇑n) (⇑a) := by
    simp [PiLp.inner_apply, dotProduct, mul_comm]
  rw [acoustic_apply, hn, one_pow, mul_one, h, LinearElasticity.Waves.acoustic_mulVec]
  rfl

/-- Work of the acoustic response on a polarization, with no normalization. -/
theorem inner_acoustic (n m : E) :
    ⟪acoustic lam μ n m, m⟫_ℝ = μ * ‖n‖ ^ 2 * ‖m‖ ^ 2 + (lam + μ) * ⟪n, m⟫_ℝ ^ 2 := by
  simp only [acoustic_apply, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    sq, mul_assoc]

/-- Resolve a polarization along a unit normal and its orthogonal complement.
The two stiffnesses act on the corresponding components independently. -/
theorem acoustic_split {n : E} (hn : ‖n‖ = 1) (m : E) :
    acoustic lam μ n m = μ • (m - ⟪n, m⟫_ℝ • n) +
      (lam + 2 * μ) • (⟪n, m⟫_ℝ • n) := by
  rw [acoustic_apply, hn, one_pow, mul_one, mul_smul,
    show lam + 2 * μ = μ + (lam + μ) by ring, add_smul μ (lam + μ), smul_sub,
    ← add_assoc, sub_add_cancel]

theorem acoustic_apply_self {n : E} (hn : ‖n‖ = 1) : acoustic lam μ n n = (lam + 2 * μ) • n := by
  simp [acoustic_split hn, hn]

theorem acoustic_apply_of_inner_eq_zero {n m : E} (hn : ‖n‖ = 1) (h : ⟪n, m⟫_ℝ = 0) :
    acoustic lam μ n m = μ • m := by
  simp [acoustic_split hn, h]

/-- Strict positivity on nonzero normal and polarization pairs. -/
def StronglyElliptic (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (lam μ : ℝ) : Prop :=
  ∀ n m : E, n ≠ 0 → m ≠ 0 → 0 < ⟪acoustic lam μ n m, m⟫_ℝ

/-- In dimension `≥ 2` there are nonzero orthogonal vectors. -/
theorem exists_orthogonal [FiniteDimensional ℝ E] (hE : 2 ≤ finrank ℝ E) :
    ∃ a b : E, a ≠ 0 ∧ b ≠ 0 ∧ ⟪a, b⟫_ℝ = 0 := by
  let frame := stdOrthonormalBasis ℝ E
  let i : Fin (finrank ℝ E) := ⟨0, by omega⟩
  let j : Fin (finrank ℝ E) := ⟨1, by omega⟩
  exact ⟨frame i, frame j, frame.orthonormal.ne_zero i, frame.orthonormal.ne_zero j,
    frame.orthonormal.inner_eq_zero (by simp [i, j])⟩

/-- The smaller modal stiffness controls the acoustic work, even for
non-unit normals and without a sign assumption on the Lamé parameters. -/
theorem acoustic_lower_bound (n m : E) :
    min μ (lam + 2 * μ) * (‖n‖ ^ 2 * ‖m‖ ^ 2) ≤ ⟪acoustic lam μ n m, m⟫_ℝ := by
  have cross : 0 ≤ ‖n‖ ^ 2 * ‖m‖ ^ 2 - ⟪n, m⟫_ℝ ^ 2 := by
    apply sub_nonneg.mpr
    rw [← mul_pow, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm n m) 2
  have ht := mul_le_mul_of_nonneg_right (min_le_left μ (lam + 2 * μ)) cross
  have hl := mul_le_mul_of_nonneg_right (min_le_right μ (lam + 2 * μ))
    (sq_nonneg ⟪n, m⟫_ℝ)
  rw [inner_acoustic]
  linarith only [ht, hl]

/-- Testing the two polarizations is sufficient in dimension at least two. -/
theorem stronglyElliptic_iff [FiniteDimensional ℝ E] (hE : 2 ≤ finrank ℝ E) :
    StronglyElliptic E lam μ ↔ 0 < μ ∧ 0 < lam + 2 * μ := by
  constructor
  · intro pos
    obtain ⟨n, m, hn, hm, orth⟩ := exists_orthogonal hE
    have shear := pos n m hn hm
    have axial := pos n n hn hn
    rw [inner_acoustic, orth, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero,
      mul_assoc] at shear
    rw [inner_acoustic, real_inner_self_eq_norm_sq] at axial
    have along : 0 < (lam + 2 * μ) * (‖n‖ ^ 2) ^ 2 := by linarith only [axial]
    exact ⟨pos_of_mul_pos_left shear (by positivity), pos_of_mul_pos_left along (sq_nonneg _)⟩
  · rintro ⟨ht, hl⟩ n m hn hm
    exact lt_of_lt_of_le (mul_pos (lt_min ht hl)
      (mul_pos (sq_pos_of_pos (norm_pos_iff.mpr hn)) (sq_pos_of_pos (norm_pos_iff.mpr hm))))
      (acoustic_lower_bound n m)

/-- A nonzero amplitude for a unit normal is axial or transverse when
the modal stiffnesses are distinct. Here `s` is density times squared speed. -/
theorem acoustic_eigen_iff {n a : E} (hn : ‖n‖ = 1) (ha : a ≠ 0) (hlm : lam + μ ≠ 0) (s : ℝ) :
    acoustic lam μ n a = s • a ↔
      ((∃ t : ℝ, a = t • n) ∧ s = lam + 2 * μ) ∨ (⟪n, a⟫_ℝ = 0 ∧ s = μ) := by
  constructor
  · intro mode
    by_cases orth : ⟪n, a⟫_ℝ = 0
    · rw [acoustic_apply_of_inner_eq_zero hn orth] at mode
      exact Or.inr ⟨orth, (smul_left_injective ℝ ha mode).symm⟩
    have proj := congrArg (fun v : E => ⟪n, v⟫_ℝ) mode
    rw [acoustic_apply, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq, hn] at proj
    have speed : s = lam + 2 * μ := by
      apply mul_right_cancel₀ orth
      linarith only [proj]
    refine Or.inl ⟨⟨⟪n, a⟫_ℝ, ?_⟩, speed⟩
    rw [acoustic_apply, hn, one_pow, mul_one, speed,
      show lam + 2 * μ = μ + (lam + μ) by ring, add_smul] at mode
    rw [mul_smul] at mode
    exact smul_right_injective E hlm (add_left_cancel mode).symm
  · rintro (⟨⟨t, rfl⟩, rfl⟩ | ⟨orth, rfl⟩)
    · simp only [map_smul, acoustic_apply_self hn, smul_comm t (lam + 2 * μ)]
    · exact acoustic_apply_of_inner_eq_zero hn orth

end LeanSolid.ContinuumMechanics.Ellipticity
