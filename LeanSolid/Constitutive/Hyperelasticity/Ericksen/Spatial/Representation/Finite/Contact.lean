module

public import LeanSolid.Constitutive.Hyperelasticity.Ericksen.Spatial.Representation.Finite.Triple
import LeanSolid.Math.Calculus.Theorems
import LeanSolid.Constitutive.Hyperelasticity.Ericksen.Calculus
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # High derivatives forced on an open set of simple spectra -/

@[expose] public section

noncomputable section
namespace LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial.Representation.Finite

open LeanSolid.Math LeanSolid.ContinuumMechanics
open LeanSolid.ContinuumMechanics.Hyperelasticity
open scoped ContDiff Matrix.Norms.Operator Topology
open Filter
variable {g : V → ℝ} {s : V} {k : ℕ}

/-- Partial derivative along the last coordinate. -/
def lastD (g : V → ℝ) := partialDeriv g 2

theorem last_cont (hg : ContDiffAt ℝ k g s) : ContinuousAt (lastD^[k] g) s := by
  induction k generalizing g with
  | zero => exact hg.continuousAt
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    exact ih ((hg.fderiv_right (m := k) (by simp)).clm_apply
      (contDiffAt_const (c := (Pi.single 2 1 : V))))

theorem last_monomial (c : ℝ) (k : ℕ) (v : V) :
    lastD (fun w => c * w 2 ^ (k+1)) v = (c * (k+1 : ℕ)) * v 2 ^ k := by
  have h : HasFDerivAt (fun w : V => w 2) (axis 2) v := (axis 2).hasFDerivAt
  rw [lastD, partial_const_mul_at c (h.pow (k+1)).differentiableAt, partialDeriv,
    (h.pow (k+1)).fderiv]
  simp [axis, nsmul_eq_mul, mul_assoc]

/-- Real fourth root of the middle coordinate. -/
def quarter (v : V) := v 1 ^ (1/4 : ℝ)

theorem last_quarter (hs : 0 < s 1) :
    DifferentiableAt ℝ quarter s ∧ lastD quarter s = 0 := by
  have h : HasFDerivAt (fun w : V => w 1) (axis 1) s := (axis 1).hasFDerivAt
  have hd := h.rpow_const (p := 1/4) (Or.inl hs.ne')
  refine ⟨hd.differentiableAt, ?_⟩
  unfold lastD partialDeriv quarter
  rw [hd.fderiv]
  simp [axis]

theorem differentiate_contact {c : ℝ} (hs : 0 < s 1)
    (hg : ContDiffAt ℝ ((k+1 : ℕ) : ℕ∞ω) g s)
    (he : ∀ᶠ v in 𝓝 s, quarter v * g v = c * v 2 ^ (k+1)) :
    ∀ᶠ v in 𝓝 s, quarter v * lastD g v = (c * (k+1 : ℕ)) * v 2 ^ k := by
  filter_upwards [hg.eventually (by simp), (continuous_apply 1).continuousAt.eventually
    (lt_mem_nhds hs), eventually_eventually_nhds.mpr he] with v hv hv' h
  obtain ⟨hq, hz⟩ := last_quarter (s := v) hv'
  have he' := partial_congr_at (f := fun w => quarter w * g w)
    (g := fun w => c * w 2 ^ (k+1)) h 2
  rw [partial_mul_at hq (hv.differentiableAt (by simp)), show partialDeriv quarter 2 v = 0 from hz,
    mul_zero, add_zero] at he'
  exact he'.trans (last_monomial c k v)

theorem contact_factorial {c : ℝ} (hs : 0 < s 1)
    (hg : ContDiffAt ℝ k g s) (he : ∀ᶠ v in 𝓝 s, quarter v * g v = c * v 2 ^ k) :
    quarter s * lastD^[k] g s = c * k.factorial := by
  induction k generalizing c g with
  | zero => simpa using he.self_of_nhds
  | succ k ih =>
    have hd : ContDiffAt ℝ k (lastD g) s := (hg.fderiv_right (m := k) (by simp)).clm_apply
      (contDiffAt_const (c := (Pi.single 2 1 : V)))
    rw [Function.iterate_succ_apply, ih hd (differentiate_contact hs hg he), Nat.factorial_succ,
      Nat.cast_mul, mul_assoc]

theorem quarter_cont : Continuous quarter :=
  (continuous_apply 1).rpow_const (fun _ => Or.inr (by norm_num))

end LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial.Representation.Finite
