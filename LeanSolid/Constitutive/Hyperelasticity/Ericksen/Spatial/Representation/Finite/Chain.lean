module

public import LeanSolid.Constitutive.Hyperelasticity.Ericksen.Spatial.Representation.Finite.Profile
import LeanSolid.Math.Calculus.Theorems
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The coefficient gradient on the real and nonreal branches -/

@[expose] public section

noncomputable section
namespace LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial.Representation.Finite

open LeanSolid.Math LeanSolid.ContinuumMechanics
open LeanSolid.ContinuumMechanics.Hyperelasticity
open scoped ContDiff Matrix.Norms.Operator Topology
open Filter
variable {H : V → ℝ} {n N m : ℕ} {b : Fin N → ℝ}

theorem off_side {d : ℝ} (hd : d ≠ 0) (v : V) :
    Off (chart (side d v)) ↔ v 1 ≠ 0 ∨ v 2 ≠ 0 := by
  change (v 1 ^ 2 + d * v 2 ^ 2 / 3 ≠ 0 ∨ -2 * v 1 ^ 3 + 2 * v 1 * (d * v 2 ^ 2) ≠ 0) ↔ _
  constructor
  · contrapose!
    rintro ⟨h1,h2⟩
    simp [h1, h2]
  · contrapose!
    rintro ⟨h1, h2⟩
    have h : v 1 ^ 3 = 0 := by linear_combination 3/4*v 1*h1 - h2/8
    have hx : v 1 = 0 := by simpa using h
    simp [hx, hd] at h1
    exact ⟨hx, h1⟩

theorem side_gradient (d : ℝ) (v : V) :
    deformationGradient (fun w => chart (side d w)) v =
      !![1, 0, 0; 0, 2*v 1, 2*d*v 2/3; 0, -6*v 1^2 + 2*d*v 2^2, 4*d*v 1*v 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp (disch := fun_prop) [deformationGradient, chart, side,
      show ∀ a : ℝ, a ^ 3 = a * a * a by intro a; ring, pow_two, div_eq_mul_inv,
      partial_neg, partial_add, partial_mul, partial_coord, partial_const, Pi.single_apply] <;>
    ring

theorem branch_chain {v : V} {d : ℝ} (hh : DifferentiableAt ℝ H (chart (side d v))) :
    partialDeriv (branch d H) 0 v = branch d (partialDeriv H 0) v ∧
    partialDeriv (branch d H) 1 v = 2*v 1 * branch d (partialDeriv H 1) v +
      (-6*v 1^2 + 2*d*v 2^2) * branch d (partialDeriv H 2) v ∧
    partialDeriv (branch d H) 2 v = 2*d*v 2 *
      (branch d (partialDeriv H 1) v / 3 + 2*v 1 * branch d (partialDeriv H 2) v) := by
  have hd : Differentiable ℝ (side d) := differentiable_pi.mpr fun i => by
    fin_cases i <;> simp [side] <;> fun_prop
  have hc := (chart_regular.differentiable (by simp) _).comp v (hd v)
  have he (i : Fin 3) : partialDeriv (branch d H) i v =
      ∑ j, branch d (partialDeriv H j) v * deformationGradient (fun w => chart (side d w)) v j i := by
    unfold branch
    simpa only [coordinateGradient, deformationGradient, Matrix.of_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Function.comp_apply] using! congrFun (chain_coordinate hc hh) i
  rw [he 0, he 1, he 2, side_gradient]
  simp [Fin.sum_univ_three]
  constructor <;> ring

theorem Joined.distinct (h : Joined (n+3) b H) (hb : Moments m b) (hm : 1 ≤ m)
    {v : V} (ht : v 2 ≠ 0) (hs : v 2^2 ≠ 9*v 1^2) :
    branch 1 (partialDeriv H 0) v = partialDeriv (branch 1 H) 0 v ∧
    branch 1 (partialDeriv H 1) v = quadD (branch 1 H) v ∧
    branch 1 (partialDeriv H 2) v = cubicD (branch 1 H) v := by
  have hoff := (off_side one_ne_zero v).mpr (Or.inr ht)
  obtain ⟨h0, h1, h2⟩ := branch_chain ((h.off hb hm hoff).differentiableAt one_ne_zero)
  have ha := (even_branch 1 H).normal_identity (h.plus.of_le (by norm_cast; omega)) v
  have hn : normal (branch 1 H) v =
      branch 1 (partialDeriv H 1) v / 3 + 2*v 1 * branch 1 (partialDeriv H 2) v := by
    apply mul_left_cancel₀ ht
    linear_combination (h2 - ha) / 2
  have hx := real_tangent h.plus (even_branch 1 H) (branch_mix H) ht
  have hr : branch 1 (partialDeriv H 2) v = cubicD (branch 1 H) v := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hs)
    linear_combination (hx - h1) / 2 + 3*v 1 * hn
  exact ⟨h0.symm, by unfold quadD; rw [← hr, hn]; ring, hr⟩

theorem collision_limit {f g : V → ℝ} {v : V} (hf : ContinuousAt f v)
    (hg : ContinuousAt g v) (he : ∀ w : V, w 2 ≠ 0 → w 2^2 ≠ 9*w 1^2 → f w = g w) :
    f v = g v := by
  let a (t : ℝ) : V := ![v 0, v 1, t]
  have ha : Continuous a := continuous_pi fun i => by fin_cases i <;> simp [a] <;> fun_prop
  have hv : a (v 2) = v := by funext i; fin_cases i <;> rfl
  have ht : Tendsto a (𝓝[≠] v 2) (𝓝 v) := by
    have h : Tendsto a (𝓝[≠] v 2) (𝓝 (a (v 2))) := ha.continuousWithinAt
    rwa [hv] at h
  have hn (c : ℝ) : ∀ᶠ t in 𝓝[≠] v 2, t ≠ c := by
    by_cases h : v 2 = c
    · rw [← h]; exact self_mem_nhdsWithin
    exact eventually_ne_nhdsWithin h
  have hh : f ∘ a =ᶠ[𝓝[≠] v 2] g ∘ a := by
    filter_upwards [hn 0, hn (3*v 1), hn (-(3*v 1))] with t ht h1 h2
    apply he (a t) ht
    change t^2 ≠ 9*v 1^2
    rw [show 9*v 1^2 = (3*v 1)^2 by ring, Ne, sq_eq_sq_iff_eq_or_eq_neg]
    exact not_or.mpr ⟨h1,h2⟩
  exact tendsto_nhds_unique ((hf.tendsto.comp ht).congr' hh) (hg.tendsto.comp ht)

/-- Candidate first derivatives of H on the triple-root line, computed from the positive branch.
-/
def profile (H : V → ℝ) : Fin 3 → V → ℝ :=
  ![partialDeriv (branch 1 H) 0, quadD (branch 1 H), cubicD (branch 1 H)]

theorem Joined.profile_regular (h : Joined (n+3) b H) (i : Fin 3) :
    ContDiff ℝ n (profile H i) := by
  fin_cases i
  · exact contDiff_partial h.plus (by norm_cast; omega) 0
  · exact quadD_regular h.plus
  · exact cubicD_regular h.plus

theorem Joined.profile_off (h : Joined (n+3) b H) (hb : Moments m b) (hm : 1 ≤ m)
    {v : V} (hv : Off (chart (side 1 v))) (i : Fin 3) :
    branch 1 (partialDeriv H i) v = profile H i v := by
  have hh := (h.off hb hm hv).fderiv_right (m := 0) (by simp)
  have hd : ContDiffAt ℝ 0 (partialDeriv H i) (chart (side 1 v)) :=
    hh.clm_apply (contDiffAt_const (c := (Pi.single i 1 : V)))
  have hc : Continuous (side 1) := continuous_pi fun j => by
    fin_cases j <;> simp [side] <;> fun_prop
  have he : ContinuousAt (branch 1 (partialDeriv H i)) v :=
    (hd.continuousAt.comp chart_regular.continuous.continuousAt).comp hc.continuousAt
  refine collision_limit he (h.profile_regular i).continuous.continuousAt ?_
  intro w ht hw
  obtain ⟨h0,h1,h2⟩ := h.distinct hb hm ht hw
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

open Classical in

/-- First derivative of H away from the triple-root line and its profile value on that line. -/
def candidate (H : V → ℝ) (i : Fin 3) (s : V) :=
  if Off s then partialDeriv H i s else profile H i ![s 0, 0, 0]

theorem candidate_off (H : V → ℝ) (i : Fin 3) {s : V} (hs : Off s) :
    candidate H i s = partialDeriv H i s := by simp [candidate, hs]

theorem Joined.candidate_plus (h : Joined (n+3) b H) (hb : Moments m b)
    (hm : 1 ≤ m) (i : Fin 3) : branch 1 (candidate H i) = profile H i := by
  funext v
  by_cases hv : Off (chart (side 1 v))
  · rw [branch, candidate_off _ _ hv]
    exact h.profile_off hb hm hv i
  have hh := mt (off_side one_ne_zero v).mpr hv
  simp only [not_or, not_not] at hh
  have he : (![chart (side 1 v) 0, 0, 0] : V) = v := by
    funext j
    fin_cases j <;> simp [chart, side, hh.1, hh.2]
  simp only [branch, candidate, hv, ↓reduceIte, he]

theorem Joined.negative_system (h : Joined (n+3) b H) (hb : Moments m b)
    (hm : 1 ≤ m) {v : V} (hv : v 2 ≠ 0) :
    partialDeriv (branch (-1) H) 0 v = branch (-1) (candidate H 0) v ∧
    partialDeriv (branch (-1) H) 1 v = 2*v 1 * branch (-1) (candidate H 1) v +
      (-6*v 1^2 - 2*v 2^2) * branch (-1) (candidate H 2) v ∧
    partialDeriv (branch (-1) H) 2 v = -2*v 2 *
      (branch (-1) (candidate H 1) v / 3 + 2*v 1 * branch (-1) (candidate H 2) v) := by
  have hs := (off_side (d := -1) (by norm_num) v).mpr (Or.inr hv)
  simpa [branch, candidate_off _ _ hs, sub_eq_add_neg] using
    branch_chain ((h.off hb hm hs).differentiableAt one_ne_zero)

end LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial.Representation.Finite
