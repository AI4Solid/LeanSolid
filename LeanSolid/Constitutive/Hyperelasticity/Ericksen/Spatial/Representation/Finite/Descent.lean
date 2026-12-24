module

public import LeanSolid.Constitutive.Hyperelasticity.Ericksen.Spatial.Representation.Finite.Defect
import LeanSolid.Math.Calculus.Theorems
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Descent through the triple-root axis with three input derivatives per step -/

@[expose] public section

noncomputable section
namespace LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial.Representation.Finite

open LeanSolid.Math LeanSolid.ContinuumMechanics
open LeanSolid.ContinuumMechanics.Hyperelasticity
open scoped ContDiff Matrix.Norms.Operator Topology
open Filter
variable {H : V → ℝ} {n N m : ℕ} {b : Fin N → ℝ}

theorem error_flat {g : V → ℝ} (hb : Moments m b) (hg : Flat n g)
    (he : ∀ v : V, v 2 ≠ 0 → errorTerm b H v = g v) : Flat n (errorTerm b H) := by
  have h : errorTerm b H = g := by
    funext v
    by_cases hv : v 2 = 0
    · rw [error_zero hb _ hv, hg.vanish hv]
    exact he v hv
  rwa [h]

theorem Joined.normal_flat (h : Joined (n+3) b H) (hb : Moments m b)
    (hm : n+3 ≤ m) :
    Flat (n+1) (blend (defect b) (normal (branch 1 H))) := by
  have hf : ContDiff ℝ 2 (branch 1 H) := h.plus.of_le (by norm_cast; omega)
  exact defect_flat hb (by omega) (normal_regular (n := n+1) h.plus)
    ((even_branch 1 H).normal_even (hf.differentiable (by norm_num))
      ((contDiff_partial hf (k := 1) (by norm_num) 2).differentiable one_ne_zero))

theorem Joined.cubic_flat (h : Joined (n+3) b H) (hb : Moments m b)
    (hm : n+3 ≤ m) : Flat n (errorTerm b (candidate H 2)) := by
  have he : SymLast (cubicD (branch 1 H)) := by
    have he' : branch 1 (candidate H 2) = cubicD (branch 1 H) :=
      h.candidate_plus hb (by omega) 2
    rw [← he']
    exact even_branch 1 _
  have hr := defect_flat hb (by omega) (cubicD_regular h.plus) he
  have ha := h.normal_flat hb hm
  refine error_flat (g := cubicError b H) hb ?_ (fun _ hv => h.cubic_error hb (by omega) hv)
  exact (((((ratios_act n).1 hr).mul (contDiff_const (c := (-1 : ℝ)))).sub
    (ha.mixed.mul (contDiff_const (c := (3 : ℝ))))).sub
    ((h.vanish.partial 1).over_radius.mul (contDiff_const (c := (1/2 : ℝ))))).sub
    ((h.vanish.partial 2).quot.mixed.mul (contDiff_const (c := (3/2 : ℝ))))

theorem Joined.quad_flat (h : Joined (n+3) b H) (hb : Moments m b)
    (hm : n+3 ≤ m) : Flat n (errorTerm b (candidate H 1)) := by
  refine error_flat (g := quadError b H) hb ?_ (fun _ hv => h.quad_error hb (by omega) hv)
  have ha := (h.normal_flat hb hm).lower n.le_succ
  have ht := (h.vanish.partial 2).quot.lower n.le_succ
  exact ((ha.mul (contDiff_const (c := (-3 : ℝ)))).sub
    (ht.mul (contDiff_const (c := (3/2 : ℝ))))).sub
    ((h.cubic_flat hb hm).mul (show ContDiff ℝ n (fun v : V => 6*v 1) by fun_prop))

theorem Joined.mean_flat (h : Joined (n+3) b H) (hb : Moments m b)
    (hm : n+3 ≤ m) : Flat n (errorTerm b (candidate H 0)) := by
  refine error_flat hb ((h.vanish.partial 0).lower (by omega)) ?_
  intro v hv
  have he : branch 1 (candidate H 0) = partialDeriv (branch 1 H) 0 :=
    h.candidate_plus hb (by omega) 0
  have hw : move b 0 = b := by funext j; simp [move, factor]
  rw [h.error_partial, hw, (h.negative_system hb (by omega) hv).1, errorTerm, he]

theorem Joined.step (h : Joined (n+3) b H) (hb : Moments m b) (hm : n+3 ≤ m)
    (i : Fin 3) : Joined n b (candidate H i) := by
  constructor
  · rw [h.candidate_plus hb (by omega)]
    exact h.profile_regular i
  · fin_cases i
    · exact h.mean_flat hb hm
    · exact h.quad_flat hb hm
    · exact h.cubic_flat hb hm

theorem Joined.derivative (h : Joined (n+3) b H) (hb : Moments m b) (hm : n+3 ≤ m)
    (v : V) : HasFDerivAt H (covector fun i => candidate H i v) v := by
  have hc := covector_regular (n := 0) (g := candidate H)
    (fun i => by rw [Nat.cast_zero, contDiff_zero]; exact (h.step hb hm i).cont)
  apply across_plane 1 h.cont hc.continuous _ v
  intro w hw
  have ho : Off w := Or.inl hw
  exact partials_deriv ((h.off hb (by omega) ho).differentiableAt one_ne_zero)
    (fun i => (candidate_off H i ho).symm)

theorem Joined.regular {k : ℕ} (h : Joined (3*k) b H) (hb : Moments m b) (hm : 3*k ≤ m) :
    ContDiff ℝ k H := by
  induction k generalizing H with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    exact h.cont
  | succ k ih =>
    rw [Nat.mul_succ] at h hm
    have hd := h.derivative hb hm
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    refine ⟨fun v => (hd v).differentiableAt, by simp, ?_⟩
    rw [show fderiv ℝ H = fun v => covector (fun i => candidate H i v)
      from funext fun v => (hd v).fderiv]
    exact covector_regular (g := candidate H) (fun i => ih (h.step hb hm i) (by omega))

theorem symmetric_factor {k : ℕ} {f : V → ℝ}
    (hf : ContDiff ℝ ((3 * k : ℕ) : ℕ∞ω) f)
    (hs : PermInvariantOn Set.univ f) :
    ∃ W : V → ℝ, ContDiff ℝ k W ∧ ∀ u : V, f u = W (elementary u) := by
  let b := weights (3*k+1)
  have hb : Moments (3*k) b := weights_moments (Nat.lt_succ_self _)
  have hc := (lift_joined hf hs hb).regular (k := k) hb le_rfl
  exact ⟨liftRoots b f ∘ center, hc.comp (center_regular.of_le (by simp)),
    fun u => (lift_value hs b u).symm⟩

end LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial.Representation.Finite
