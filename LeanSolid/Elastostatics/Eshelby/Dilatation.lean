module

public import LeanSolid.Elastostatics.Eshelby.MomentIdentities
public import LeanSolid.Elastostatics.Eshelby.StoredEnergy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Dilatational eigenstrain in a general ellipsoid -/

@[expose] public section
namespace LeanSolid.Elastostatics.Eshelby
open LeanSolid.Math MeasureTheory

/-- The normal responses depend on shape through the corresponding axial weight. -/
theorem angularEshelby_dilatation_normal (e : Ellipsoid) (lam mu b : ℝ)
    (hm : mu ≠ 0) (hl : lam + 2 * mu ≠ 0) (i : Fin 3) :
    angularEshelby e lam mu (b • (1 : Tensor 3)) i i =
      axisWeight e i * ((3 * lam + 2 * mu) / (lam + 2 * mu) * b) := by
  rw [angularEshelby_normal e lam mu hm hl]
  have h (k : Fin 3) : LinearElasticity.stress lam mu (b • (1 : Tensor 3)) k k =
      (3 * lam + 2 * mu) * b := by
    simp [LinearElasticity.stress, Matrix.trace_smul]
    ring
  simp only [h, ← Finset.sum_mul, sum_axisPairWeight]
  generalize hd : lam + 2 * mu = d at hl ⊢
  field_simp
  subst d
  ring

/-- The total dilatation is independent of the aspect ratios. -/
theorem trace_angularEshelby_dilatation (e : Ellipsoid) (lam mu b : ℝ)
    (hm : mu ≠ 0) (hl : lam + 2 * mu ≠ 0) :
    (angularEshelby e lam mu (b • (1 : Tensor 3))).trace =
      (3 * lam + 2 * mu) / (lam + 2 * mu) * b := by
  simp only [Matrix.trace, Matrix.diag_apply, angularEshelby_dilatation_normal e lam mu b hm hl,
    ← Finset.sum_mul, sum_axisWeight, one_mul]

/-- Total energy per inclusion volume is shape-independent for pure dilatation. -/
theorem wholeSpaceStoredEnergy_dilatation (e : Ellipsoid) (lam mu b : ℝ)
    (hm : 0 < mu) (hb : 0 < 3 * lam + 2 * mu) :
    let hl : lam + 2 * mu ≠ 0 := by linarith
    let E := b • (1 : Tensor 3)
    wholeSpaceStoredEnergy e lam mu E (fourierEigenstrainDisplacement e lam mu E hm.ne' hl) =
      volume.real e.interior * (2 * mu * (3 * lam + 2 * mu) / (lam + 2 * mu) * b ^ 2) := by
  intro hl E
  clear_value hl
  have hs : E.transpose = E := by simp [E]
  rw [wholeSpaceStoredEnergy_fourier e lam mu E hs hm hb, contract_smul_right,
    contract_comm, contract_one_left, LinearElasticity.trace_stress, Matrix.trace_sub,
    trace_angularEshelby_dilatation e lam mu b hm.ne' hl]
  simp [E, Matrix.trace_smul]
  generalize hd : lam + 2 * mu = d at hl ⊢
  field_simp
  subst d
  ring

end LeanSolid.Elastostatics.Eshelby
