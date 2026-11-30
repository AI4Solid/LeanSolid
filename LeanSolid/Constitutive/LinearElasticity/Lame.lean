module

public import LeanSolid.Constitutive.LinearElasticity.Lame.Definitions
public import LeanSolid.Math.Theorems
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-! # Properties of the isotropic Lamé law -/

public section

namespace LeanSolid.LinearElasticity

open LeanSolid.Math

variable {n : ℕ}

theorem stress_add (lam mu : ℝ) (A B : Tensor n) :
    stress lam mu (A + B) = stress lam mu A + stress lam mu B := by
  ext i j
  simp [stress, Matrix.trace_add, smul_eq_mul]
  ring

theorem stress_smul (lam mu c : ℝ) (A : Tensor n) :
    stress lam mu (c • A) = c • stress lam mu A := by
  ext i j
  simp [stress, Matrix.trace_smul, smul_eq_mul]
  ring

theorem trace_stress (lam mu : ℝ) (A : Tensor n) :
    (stress lam mu A).trace = ((n : ℝ) * lam + 2 * mu) * A.trace := by
  simp [stress, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul]
  ring

theorem energyDensity_nonneg (lam mu : ℝ) (A : Tensor n) (hlam : 0 ≤ lam)
    (hmu : 0 ≤ mu) : 0 ≤ energyDensity lam mu A := by
  exact add_nonneg (div_nonneg (mul_nonneg hlam (sq_nonneg _)) (by norm_num))
    (mul_nonneg hmu (contract_self_nonneg A))

theorem stress_transpose (lam mu : ℝ) (A : Tensor n) (hA : A.transpose = A) :
    (stress lam mu A).transpose = stress lam mu A := by
  simp [stress, Matrix.transpose_add, Matrix.transpose_smul, hA]

theorem energyDensity_eq_half_stress_contract (lam mu : ℝ) (A : Tensor n) :
    energyDensity lam mu A = contract (stress lam mu A) A / 2 := by
  rw [energyDensity, stress, contract_add_left, contract_smul_left, contract_smul_left,
    contract_one_left]
  ring

/-- Major symmetry of the isotropic stiffness as a bilinear form on strains. -/
theorem stress_contract_comm (lam mu : ℝ) (A B : Tensor n) :
    contract (stress lam mu A) B = contract (stress lam mu B) A := by
  simp only [stress, contract_add_left, contract_smul_left, contract_one_left]
  rw [contract_comm B A]
  ring

/-- Exact energy increment along a strain perturbation. -/
theorem energyDensity_add_smul (lam mu t : ℝ) (A B : Tensor n) :
    energyDensity lam mu (A + t • B) =
      energyDensity lam mu A + t * contract (stress lam mu A) B +
        t ^ 2 * energyDensity lam mu B := by
  simp only [energyDensity_eq_half_stress_contract, stress_add, stress_smul,
    contract_add_left, contract_add_right, contract_smul_left, contract_smul_right]
  rw [stress_contract_comm lam mu B A]
  ring

/-- The directional derivative of elastic energy is stress paired with the strain increment. -/
theorem hasDerivAt_energyDensity (lam mu : ℝ) (A B : Tensor n) :
    HasDerivAt (fun t : ℝ => energyDensity lam mu (A + t • B))
      (contract (stress lam mu A) B) 0 := by
  let c := contract (stress lam mu A) B
  let W := energyDensity lam mu B
  have hlin := (hasDerivAt_id' (0 : ℝ)).mul_const c
  have hsq := ((hasDerivAt_id' (0 : ℝ)).pow 2).mul_const W
  have h := (HasDerivAt.add (hasDerivAt_const (0 : ℝ) (energyDensity lam mu A)) hlin).add hsq
  have hf : (fun t : ℝ => energyDensity lam mu (A + t • B)) =
      (fun _ : ℝ => energyDensity lam mu A) + (fun t => t * c) + (fun t => t ^ 2 * W) := by
    funext t
    simp only [Pi.add_apply, energyDensity_add_smul, c, W]
  rw [hf]
  simpa [c, W] using h

/-- The isotropic material law commutes with orthogonal changes of basis. -/
theorem stress_conjugate (lam mu : ℝ) (Q A : Tensor n)
    (hleft : Q.transpose * Q = 1) (hright : Q * Q.transpose = 1) :
    stress lam mu (conjugate Q A) = conjugate Q (stress lam mu A) := by
  rw [stress, trace_conjugate Q A hleft]
  simp only [conjugate, stress, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
    Matrix.smul_mul, mul_one, hright]

theorem energyDensity_volumetric_deviatoric (lam mu : ℝ) (A : Tensor 3) :
    energyDensity lam mu A =
      (3 * lam + 2 * mu) / 6 * A.trace ^ 2 + mu * contract (deviator A) (deviator A) := by
  rw [energyDensity, contract_self_split A (by decide)]
  norm_num
  ring

theorem energyPosDef3_iff (lam mu : ℝ) :
    EnergyPosDef3 lam mu ↔ 0 < mu ∧ 0 < 3 * lam + 2 * mu := by
  constructor
  · intro h
    let D : Tensor 3 := Matrix.diagonal ![1, -1, 0]
    have hDsym : D.transpose = D := Matrix.diagonal_transpose _
    have hDne : D ≠ 0 := by
      intro he
      have h00 := congrArg (fun A : Tensor 3 => A 0 0) he
      norm_num [D] at h00
    have hDtrace : D.trace = 0 := by
      norm_num [D, Matrix.trace, Fin.sum_univ_succ]
    have hDpos := h D hDsym hDne
    rw [energyDensity, hDtrace] at hDpos
    simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, zero_div, zero_add] at hDpos
    have hI : (1 : Tensor 3) ≠ 0 := by
      intro he
      have h00 := congrArg (fun A : Tensor 3 => A 0 0) he
      norm_num at h00
    have hIpos := h 1 Matrix.transpose_one hI
    rw [energyDensity, contract_one_left, Matrix.trace_one] at hIpos
    norm_num at hIpos
    exact ⟨pos_of_mul_pos_left hDpos (contract_self_nonneg D), by linarith⟩
  · rintro ⟨hmu, hbulk⟩ A _ hA
    rw [energyDensity_volumetric_deviatoric]
    have hc : 0 < (3 * lam + 2 * mu) / 6 := div_pos hbulk (by norm_num)
    by_cases ht : A.trace = 0
    · have hdev : deviator A = A := by simp [deviator, spherical, ht]
      rw [hdev, ht]
      simpa using mul_pos hmu (contract_self_pos A hA)
    · exact add_pos_of_pos_of_nonneg
        (mul_pos hc (sq_pos_of_ne_zero ht)) (mul_nonneg hmu.le (contract_self_nonneg _))

/-- Isotropic Lamé stiffness as a linear map on Cartesian second-order tensors.
It packages `stress`; the calling model assigns the input strain and output
stress measures. -/
@[expose] noncomputable def stiffness (n : ℕ) (lam mu : ℝ) : Tensor n →ₗ[ℝ] Tensor n where
  toFun := stress lam mu
  map_add' := stress_add lam mu
  map_smul' := stress_smul lam mu

theorem stiffness_apply (n : ℕ) (lam mu : ℝ) (A : Tensor n) :
    stiffness n lam mu A = stress lam mu A := rfl

/-- The strictly positive Lamé range gives the physical Young–Poisson range. -/
theorem young_poisson_admissible_of_lame (lam mu : ℝ)
    (hm : 0 < mu) (hb : 0 < 3 * lam + 2 * mu) :
    0 < youngFromLame lam mu ∧
      -1 < poissonFromLame lam mu ∧ poissonFromLame lam mu < 1 / 2 := by
  have hd : 0 < lam + mu := by linarith
  have hden : 0 < 2 * (lam + mu) := by positivity
  refine ⟨div_pos (mul_pos hm hb) hd, ?_, ?_⟩
  · apply (lt_div_iff₀ hden).2
    linarith
  · apply (div_lt_iff₀ hden).2
    linarith

theorem stress_of_trace_zero (lam mu : ℝ) (A : Tensor n) (hA : A.trace = 0) :
    stress lam mu A = (2 * mu) • A := by
  simp [stress, hA]

theorem energyPosDef3_iff_bulk_shear (lam mu : ℝ) :
    EnergyPosDef3 lam mu ↔ 0 < bulkModulus lam mu ∧ 0 < mu := by
  rw [energyPosDef3_iff]
  unfold bulkModulus
  constructor
  · rintro ⟨hm, hb⟩
    exact ⟨by linarith, hm⟩
  · rintro ⟨hb, hm⟩
    exact ⟨hm, by linarith⟩

theorem bulkModulus_fromYoungPoisson (young poisson : ℝ)
    (h₁ : 1 + poisson ≠ 0) (h₂ : 1 - 2 * poisson ≠ 0) :
    bulkModulus (lameFromYoungPoisson young poisson) (shearFromYoungPoisson young poisson) =
      young / (3 * (1 - 2 * poisson)) := by
  unfold bulkModulus lameFromYoungPoisson shearFromYoungPoisson
  set d : ℝ := 1 - 2 * poisson with hd
  field_simp [h₁, h₂]
  rw [hd]
  ring

theorem energyPosDef3_of_young_poisson (young poisson : ℝ)
    (hY : 0 < young) (hlo : -1 < poisson) (hhi : poisson < 1 / 2) :
    EnergyPosDef3 (lameFromYoungPoisson young poisson)
      (shearFromYoungPoisson young poisson) := by
  have h₁ : 0 < 1 + poisson := by linarith
  have h₂ : 0 < 1 - 2 * poisson := by linarith
  rw [energyPosDef3_iff_bulk_shear, bulkModulus_fromYoungPoisson _ _ h₁.ne' h₂.ne']
  exact ⟨div_pos hY (mul_pos (by norm_num : (0 : ℝ) < 3) h₂),
    div_pos hY (mul_pos (by norm_num : (0 : ℝ) < 2) h₁)⟩

/-- This is pointwise recovery of strain, with no domain or boundary conditions. -/
theorem strain_eq_of_stress_eq (lam mu : ℝ) (A B : Tensor n)
    (hmu : mu ≠ 0) (hbulk : (n : ℝ) * lam + 2 * mu ≠ 0)
    (hσ : stress lam mu A = stress lam mu B) : A = B := by
  have htrace := congrArg Matrix.trace hσ
  rw [trace_stress, trace_stress] at htrace
  have hab : A.trace = B.trace := mul_left_cancel₀ hbulk htrace
  unfold stress at hσ
  rw [hab] at hσ
  have hscaled : (2 * mu) • A = (2 * mu) • B := add_left_cancel hσ
  ext i j
  have hij := congrArg (fun T : Tensor n => T i j) hscaled
  exact mul_left_cancel₀ (mul_ne_zero (by norm_num) hmu) hij

theorem compliance_stress (lam mu : ℝ) (A : Tensor n)
    (hmu : mu ≠ 0) (hbulk : (n : ℝ) * lam + 2 * mu ≠ 0) :
    compliance lam mu (stress lam mu A) = A := by
  let d : ℝ := (n : ℝ) * lam + 2 * mu
  have hd : d ≠ 0 := hbulk
  have hcancel : lam * (d * A.trace) / d = lam * A.trace := by
    rw [show lam * (d * A.trace) = (lam * A.trace) * d by ring]
    exact mul_div_cancel_right₀ _ hd
  unfold compliance
  rw [trace_stress]
  change (1 / (2 * mu)) • (stress lam mu A -
    (lam * (d * A.trace) / d) • (1 : Tensor n)) = A
  rw [hcancel]
  ext i j
  simp [stress, smul_eq_mul]
  field_simp [hmu]

theorem stress_compliance (lam mu : ℝ) (A : Tensor n)
    (hmu : mu ≠ 0) (hbulk : (n : ℝ) * lam + 2 * mu ≠ 0) :
    stress lam mu (compliance lam mu A) = A := by
  let d : ℝ := (n : ℝ) * lam + 2 * mu
  have hd : d ≠ 0 := hbulk
  have htrace : (compliance lam mu A).trace = A.trace / d := by
    simp only [compliance, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_one,
      smul_eq_mul, Fintype.card_fin]
    change (1 / (2 * mu)) * (A.trace - (lam * A.trace / d) * (n : ℝ)) = A.trace / d
    field_simp [hmu, hd]
    dsimp [d]
    ring
  unfold stress
  rw [htrace]
  ext i j
  change (lam * (A.trace / d)) * (1 : Tensor n) i j +
    (2 * mu) * ((1 / (2 * mu)) * (A i j -
      (lam * A.trace / d) * (1 : Tensor n) i j)) = A i j
  field_simp [hmu, hd]
  ring

/-- Isotropic Hooke stress preserves every principal strain direction and gives its
principal stress by the Lamé formula. -/
theorem stress_mulVec_of_strain_mulVec {n : ℕ} (lam mu principal : ℝ)
    (A : Tensor n) (v : Vector n) (h : A.mulVec v = principal • v) :
    (stress lam mu A).mulVec v = (lam * A.trace + 2 * mu * principal) • v := by
  rw [stress, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, h, smul_smul, add_smul]

end LeanSolid.LinearElasticity
