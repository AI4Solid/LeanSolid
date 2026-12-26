module

public import LeanSolid.Constitutive.Hyperelasticity.Ericksen.Spatial.Representation.Finite.Chart
import LeanSolid.Constitutive.Hyperelasticity.Theorems
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Local invariant representatives at all nonscalar positive spectra -/

@[expose] public section

noncomputable section
namespace LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial.Representation.Finite

open LeanSolid.Math LeanSolid.ContinuumMechanics
open LeanSolid.ContinuumMechanics.Hyperelasticity
open scoped ContDiff Matrix.Norms.Operator Topology
open Filter

theorem centered_disc (s : V) :
    disc (uncenter s) = 108 * s 1 ^ 3 - 27 * s 2 ^ 2 := by
  simp [disc, uncenter]
  ring

theorem chart_disc (v : V) :
    disc (uncenter (chart v)) = 4 * v 2 * (9 * v 1 ^ 2 - v 2) ^ 2 := by
  rw [centered_disc]
  simp [chart]
  ring

theorem chart_real {v u : V} (he : chart v = center (elementary u)) : 0 ≤ v 2 := by
  have h := chart_disc v
  rw [he, uncenter_center] at h
  by_contra! hv
  have hp : 0 < 9 * v 1 ^ 2 - v 2 := sub_pos.mpr (hv.trans_le (by positivity))
  exact (not_lt_of_ge (disc_nonneg u)) (h.trans_lt
    (mul_neg_of_neg_of_pos (by linarith) (by positivity)))

theorem regular_input (v : V) (hn : (chart v) 1 ≠ 0 ∨ (chart v) 2 ≠ 0) :
    ∃ w : V, chart w = chart v ∧ w 2 ≠ 9 * w 1 ^ 2 := by
  by_cases hc : v 2 = 9 * v 1 ^ 2
  · have h : v 1 ≠ 0 := by
      intro he
      simp [chart, hc, he] at hn
    refine ⟨![v 0, -2 * v 1, 0], ?_, ?_⟩
    · funext i
      fin_cases i <;> simp [chart, hc] <;> ring
    · simp [h]
  exact ⟨v, rfl, hc⟩

theorem nonscalar_center {u : V} (hn : ∃ i j, u i ≠ u j) :
    (center (elementary u)) 1 ≠ 0 := by
  intro hz
  let v := unframe u
  have hu : frame v = u := frame_unframe u
  rw [← hu, centered_frame] at hz
  change v 1 ^ 2 + v 2 ^ 2 / 3 = 0 at hz
  have h1 : v 1 = 0 := by nlinarith [sq_nonneg (v 2)]
  have h2 : v 2 = 0 := by nlinarith [sq_nonneg (v 1)]
  obtain ⟨i, j, h⟩ := hn
  apply h
  have hc : frame v = fun _ => v 0 := by
    funext a
    fin_cases a <;> simp [frame, h1, h2]
  rw [← hu, hc]

theorem section_nonscalar {u : V} (hn : ∃ i j, u i ≠ u j) :
    ∃ g : V → V, ContDiffAt ℝ ∞ g (elementary u) ∧
      ∀ᶠ s in 𝓝 (elementary u), chart (g s) = center s := by
  have hv : chart (squareLast (unframe u)) = center (elementary u) := by
    rw [← centered_frame, frame_unframe]
  obtain ⟨v, hv', hr⟩ := regular_input (squareLast (unframe u))
    (Or.inl (by rw [hv]; exact nonscalar_center hn))
  obtain ⟨g, hg, _, he⟩ := chart_section hr
  rw [hv', hv] at hg he
  exact ⟨g ∘ center, hg.comp _ center_regular.contDiffAt,
    center_regular.continuous.continuousAt.eventually he⟩

theorem chart_value {f : V → ℝ} (hs : PermInvariantOn Set.univ f)
    {v u : V} (hv : chart v = center (elementary u)) {N : ℕ} (b : Fin N → ℝ) :
    extendSq b (f ∘ frame) v = f u := by
  have hy := chart_real hv
  let z : V := ![v 0, v 1, Real.sqrt (v 2)]
  have he : squareLast z = v := by
    funext i
    fin_cases i <;> simp [squareLast, z, Real.sq_sqrt hy]
  have hh : elementary (frame z) = elementary u := by
    rw [← uncenter_center (elementary (frame z)), centered_frame, he, hv, uncenter_center]
  obtain ⟨σ, hσ⟩ := (elementary_eq_iff_perm u (frame z)).mp hh.symm
  have hr : rootAt 1 v = z := by simp [rootAt, z]
  simp only [extendSq, hy, ↓reduceIte, hr, Function.comp_apply, hσ, hs u trivial σ]

theorem finite_truncation {f : V → ℝ} {n : ℕ} (hf : ContDiffOn ℝ n f positive) (j : ℕ) :
    ContDiff ℝ n (truncation f j) := by
  refine contDiff_iff_contDiffAt.mpr fun u => ?_
  by_cases hu : u ∈ positive
  · have hc := (smooth_plateau j (elementary_positive hu)).comp u smooth_elementary.contDiffAt
    apply ((hc.of_le (by simp)).mul (hf.contDiffAt (positive_open.mem_nhds hu))).congr_of_eventuallyEq
    filter_upwards [positive_open.mem_nhds hu] with x hx
    simp [truncation, hx]
  · obtain ⟨K, hk, hp, hs⟩ := truncation_support f j
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    have h : u ∈ Kᶜ := fun h => hu (hp h)
    filter_upwards [hk.isClosed.isOpen_compl.mem_nhds h] with x hx
    exact Classical.byContradiction fun he => hx (hs he)

theorem local_symmetric {k : ℕ} {f : V → ℝ}
    (hf : ContDiffOn ℝ ((2 * k : ℕ) : ℕ∞ω) f positive) (hs : PermInvariantOn positive f)
    {u : V} (hu : u ∈ positive) (hn : ∃ i j, u i ≠ u j) :
    ∃ (O : Set V) (W : V → ℝ), IsOpen O ∧ elementary u ∈ O ∧ ContDiffOn ℝ k W O ∧
      ∀ v ∈ positive, elementary v ∈ O → f v = W (elementary v) := by
  obtain ⟨g, hg, he⟩ := section_nonscalar hn
  obtain ⟨j, hj⟩ := exists_nat_gt (height (elementary u))
  let W := extendSq (weights (k + 1)) (truncation f j ∘ frame) ∘ g
  have hT := symmetric_truncation hs j
  have hw : ContDiffAt ℝ k W (elementary u) :=
    (extendSq_regular (frame_even hT) (weights_moments (Nat.lt_succ_self k))
      ((finite_truncation hf j).comp (frame_regular.of_le (by exact_mod_cast (show ((2*k : ℕ) : ℕ∞ω) ≤ ∞ from WithTop.coe_le_coe.mpr le_top))))).contDiffAt.comp _
      (hg.of_le (by simp))
  have hN : ∀ᶠ s in 𝓝 (elementary u), ContDiffAt ℝ k W s ∧
      chart (g s) = center s ∧ height s < j :=
    (hw.eventually (by simp)).and (he.and
      ((smooth_height (elementary_positive hu)).continuousAt.eventually (gt_mem_nhds hj)))
  obtain ⟨O, hO, ho, hmem⟩ := mem_nhds_iff.mp hN
  refine ⟨O, W, ho, hmem, fun x hx => (hO hx).1.contDiffWithinAt, fun v hv hx => ?_⟩
  have hv' := chart_value hT (hO hx).2.1 (weights (k + 1))
  change f v = extendSq _ _ (g (elementary v))
  rw [hv']
  simp [truncation, hv, plateau_one (n := j) (hO hx).2.2.le]

theorem nonscalar_local {k : ℕ} {E : Mat → ℝ} (hi : IsIsotropic E)
    (he : ContDiffOn ℝ ((2 * k : ℕ) : ℕ∞ω) E metrics)
    {u : V} (hu : u ∈ positive) (hn : ∃ i j, u i ≠ u j) :
    LocalRep k E (elementary u) := by
  obtain ⟨O, W, ho, hx, hw, h⟩ := local_symmetric (k := k) (finite_axes he)
    (axes_invariant hi) hu hn
  refine ⟨O, W, ho, hx, hw, fun a ha hO => ?_⟩
  obtain ⟨v, Q, hv, hQ, rfl⟩ := positive_frame ha
  have heq : principalInvariants (conjugate Q (Matrix.diagonal v)) = elementary v :=
    ((invariants_eq_iff_rotation (Matrix.PosDef.diagonal hv)
        (rotation_metric (Matrix.PosDef.diagonal hv) hQ)).mpr ⟨Q, hQ, rfl⟩).symm
  rw [heq] at hO
  rw [hi _ (Matrix.PosDef.diagonal hv) Q hQ, invariantEnergy_conjugate W Q _ hQ.1]
  exact h v hv hO

end LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial.Representation.Finite
