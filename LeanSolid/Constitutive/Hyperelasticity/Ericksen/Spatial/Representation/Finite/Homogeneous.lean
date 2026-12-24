module

public import LeanSolid.Constitutive.Hyperelasticity.Ericksen.Spatial.Representation.Finite.Balance
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Removable singularity of a positively homogeneous function -/

@[expose] public section

noncomputable section
namespace LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial.Representation.Finite

open LeanSolid.Math LeanSolid.ContinuumMechanics
open LeanSolid.ContinuumMechanics.Hyperelasticity
open scoped ContDiff Matrix.Norms.Operator Topology
open Filter
open Asymptotics
open Metric

variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {p : ℝ} {f : E → G}

/-- Positive homogeneity of degree p. -/
def Scales {X Y : Type*} [SMul ℝ X] [SMul ℝ Y] (p : ℝ) (f : X → Y) : Prop :=
  ∀ c : ℝ, 0 < c → ∀ x, f (c • x) = c ^ p • f x

theorem Scales.growth (h : Scales p f) (hz : f 0 = 0)
    (hc : ∀ x ≠ 0, ContinuousAt f x) :
    ∃ A : ℝ, ∀ x, ‖f x‖ ≤ ‖x‖ ^ p * A := by
  have hs : ContinuousOn f (sphere (0 : E) 1) := by
    intro x hx
    exact (hc x (by intro he; simp [he] at hx)).continuousWithinAt
  obtain ⟨C, hC⟩ := (isCompact_sphere (0 : E) 1).exists_bound_of_continuousOn hs
  refine ⟨max C 0, fun x => ?_⟩
  by_cases hx : x = 0
  · rw [hx, hz, norm_zero]
    positivity
  have hp := norm_pos_iff.mpr hx
  have hu : ‖x‖⁻¹ • x ∈ sphere (0 : E) 1 := by
    simp [norm_smul, hp.ne']
  have he := h ‖x‖ hp (‖x‖⁻¹ • x)
  rw [smul_inv_smul₀ hp.ne'] at he
  rw [he, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hp.le _)]
  exact mul_le_mul_of_nonneg_left ((hC _ hu).trans (le_max_left _ _)) (by positivity)

theorem Scales.continuous_zero (h : Scales p f) (hz : f 0 = 0)
    (hc : ∀ x ≠ 0, ContinuousAt f x) (hp : 0 < p) : ContinuousAt f 0 := by
  obtain ⟨C, hC⟩ := h.growth hz hc
  have hb : Continuous (fun x : E => ‖x‖ ^ p * C) :=
    (continuous_norm.rpow_const (fun _ => Or.inr hp.le)).mul continuous_const
  rw [ContinuousAt, hz, tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero (fun x => norm_nonneg (f x)) hC
  simpa [Real.zero_rpow hp.ne'] using hb.tendsto 0

theorem Scales.derivative_zero (h : Scales p f) (hz : f 0 = 0)
    (hc : ∀ x ≠ 0, ContinuousAt f x) (hp : 1 < p) : HasFDerivAt f (0 : E →L[ℝ] G) 0 := by
  obtain ⟨C, hC⟩ := h.growth hz hc
  have hp' : 0 < p - 1 := by linarith
  have hb : Continuous (fun x : E => ‖x‖ ^ (p - 1) * C) :=
    (continuous_norm.rpow_const (fun _ => Or.inr hp'.le)).mul continuous_const
  rw [hasFDerivAt_iff_isLittleO]
  simp only [hz, sub_zero, zero_apply, isLittleO_iff]
  intro ε hε
  have hh : ∀ᶠ x : E in 𝓝 0, ‖x‖ ^ (p - 1) * C < ε :=
    hb.continuousAt.eventually (gt_mem_nhds (by simpa [Real.zero_rpow hp'.ne']))
  filter_upwards [hh] with x hx
  by_cases he : x = 0
  · simp [he, hz]
  have hne := (norm_pos_iff.mpr he).ne'
  refine (hC x).trans ?_
  have ht := mul_le_mul_of_nonneg_right hx.le (norm_nonneg x)
  rw [Real.rpow_sub_one hne] at ht
  rwa [div_mul_eq_mul_div, div_mul_cancel₀ _ hne] at ht

omit [FiniteDimensional ℝ E] in
theorem Scales.derivative (h : Scales p f) (hf : Differentiable ℝ f) :
    Scales (p - 1) (fderiv ℝ f) := by
  intro c hc x
  have hl := (hf (c • x)).hasFDerivAt.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul c)
  have hr := (hf x).hasFDerivAt.const_smul (c ^ p)
  have he : f ∘ (c • (id : E → E)) = c ^ p • f := funext (h c hc)
  rw [← he] at hr
  have hm := hl.unique hr
  ext v
  have hv := DFunLike.congr_fun hm v
  change fderiv ℝ f (c • x) (c • v) = c ^ p • fderiv ℝ f x v at hv
  rw [map_smul] at hv
  rw [smul_apply, Real.rpow_sub_one hc.ne', div_eq_inv_mul,
    ← smul_smul, ← hv, inv_smul_smul₀ hc.ne']

theorem Scales.regular (h : Scales p f) (hz : f 0 = 0)
    (hs : ∀ x ≠ 0, ContDiffAt ℝ ∞ f x) (n : ℕ) (hp : (n : ℝ) < p) :
    ContDiff ℝ n f := by
  induction n generalizing G p with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero, continuous_iff_continuousAt]
    intro x
    by_cases hx : x = 0
    · subst x
      exact h.continuous_zero hz (fun y hy => (hs y hy).continuousAt) (by simpa using hp)
    exact (hs x hx).continuousAt
  | succ n ih =>
    push_cast at hp
    have hp' : 1 < p := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hd := h.derivative_zero hz (fun y hy => (hs y hy).continuousAt) hp'
    have hf : Differentiable ℝ f := by
      intro x
      by_cases hx : x = 0
      · subst x; exact hd.differentiableAt
      exact (hs x hx).differentiableAt (by simp)
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    refine ⟨hf, by simp, ih (h.derivative hf) hd.fderiv ?_ (by linarith)⟩
    exact fun x hx => (hs x hx).fderiv_right (by simp)

end LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial.Representation.Finite
