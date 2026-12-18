module

public import LeanSolid.Noether.Hilbert
import Mathlib.Tactic.Ring

/-! Constructing an arbitrary-function characteristic directly from an
improper current. No ambient transformation group is used here. -/
@[expose] public section
noncomputable section
open LeanSolid.Math
open scoped ContDiff
namespace LeanSolid.Noether

variable {d m : ℕ} {κ : Type*} [Fintype κ]
    {E Q : Fin m → Vector d → ℝ}
    {H : Fin d → Fin m → κ → Vector d → ℝ} {p : Vector d → ℝ}

/-- Spatial flux linear in the Euler field E and its derivatives.
Index j is the flux direction, a the field component and k the jet slot. -/
def eulerCurrent (r : κ → List (Fin d)) (H : Fin d → Fin m → κ → Vector d → ℝ)
    (E : Fin m → Vector d → ℝ) (x : Vector d) (j : Fin d) :=
  ∑ a, ∑ k, H j a k x * iteratedPartial (r k) (E a) x

/-- Vertical characteristic obtained by localizing the scalar parameter
of Q to p. The adjoint correction comes from the differential flux H. -/
def currentLift (r : κ → List (Fin d)) (H : Fin d → Fin m → κ → Vector d → ℝ)
    (Q : Fin m → Vector d → ℝ) (p : Vector d → ℝ) (a : Fin m) (x : Vector d) :=
  p x * Q a x + ∑ j, ∑ k, formalAdjointPartial (r k)
    (fun y => partialDeriv p j y * H j a k y) x

theorem currentLift_const (r : κ → List (Fin d)) (H : Fin d → Fin m → κ → Vector d → ℝ)
    (Q : Fin m → Vector d → ℝ) (c : ℝ) :
    currentLift r H Q (fun _ => c) = fun a x => c * Q a x := by
  have hz (js : List (Fin d)) : formalAdjointPartial js (fun _ => 0) = fun _ => 0 := by
    induction js with
    | nil => rfl
    | cons j js ih => simp [formalAdjointPartial,partial_const,ih]
  funext a x
  simp [currentLift,partial_const,hz]

/-- The closed remainder drops out. Localizing the finite parameter
introduces derivatives of p, transferred off E by the formal adjoint.
This constructs the new generator, including all orders of the current. -/
theorem lift_improper_current (r : κ → List (Fin d))
    (hh : ∀ j a k, ContDiff ℝ ∞ (H j a k)) (he : ∀ a, ContDiff ℝ ∞ (E a))
    (hq : ∀ a, ContDiff ℝ ∞ (Q a)) (hp : ContDiff ℝ ∞ p)
    (law : ∀ x, (∑ a, E a x * Q a x) = coordinateDivergence (eulerCurrent r H E) x) :
    ContDiff ℝ ∞ (fun x a => currentLift r H Q p a x) ∧
      ∃ J : Vector d → Vector d, ContDiff ℝ ∞ J ∧
        ∀ x, (∑ a, E a x * currentLift r H Q p a x) = coordinateDivergence J x := by
  have hdp (j) : ContDiff ℝ ∞ (partialDeriv p j) := contDiff_partial hp (by simp) j
  constructor
  · exact contDiff_pi.mpr fun a => (hp.mul (hq a)).add (ContDiff.sum fun j _ =>
      ContDiff.sum fun k _ => contDiff_formalAdjointPartial (r k) ((hdp j).mul (hh j a k)))
  let A := fun i : Fin d × Fin m × κ => fun y =>
    partialDeriv p i.1 y * H i.1 i.2.1 i.2.2 y
  let F := fun i : Fin d × Fin m × κ => E i.2.1
  let D := fun i : Fin d × Fin m × κ => r i.2.2
  let B := fun y j => ∑ i, partialBoundaryCurrent (D i) (A i) (F i) y j
  let W := fun y j => p y * eulerCurrent r H E y j
  have ha (i) : ContDiff ℝ ∞ (A i) := (hdp _).mul (hh _ _ _)
  have hf (i) : ContDiff ℝ ∞ (F i) := he _
  have hb : ContDiff ℝ ∞ B := contDiff_pi.mpr fun j => ContDiff.sum fun i _ =>
    contDiff_partialBoundaryCurrent_component (D i) (ha i) (hf i) j
  have hc (j) : ContDiff ℝ ∞ (fun y => eulerCurrent r H E y j) :=
    ContDiff.sum fun a _ => ContDiff.sum fun k _ =>
      (hh j a k).mul (contDiff_iteratedPartial _ (he a))
  have hw : ContDiff ℝ ∞ W := contDiff_pi.mpr fun j => hp.mul (hc j)
  refine ⟨W-B,hw.sub hb,fun x => ?_⟩
  have hsub : coordinateDivergence (W-B) x =
      coordinateDivergence W x - coordinateDivergence B x := by
    unfold coordinateDivergence
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => congrFun
      (partial_sub ((contDiff_pi.mp hw i).differentiable (by simp))
        ((contDiff_pi.mp hb i).differentiable (by simp)) i) x
  have hprod : coordinateDivergence W x =
      (∑ i, A i x * iteratedPartial (D i) (F i) x) +
        p x * coordinateDivergence (eulerCurrent r H E) x := by
    simp only [coordinateDivergence,W,A,F,D,Fintype.sum_prod_type,Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [partial_mul (hp.differentiable (by simp)) ((hc j).differentiable (by simp))]
    simp [eulerCurrent,Finset.mul_sum,mul_assoc]
  have hparts := sum_iteratedPartial_mul_eq_adjoint_add_divergence Finset.univ D A F
    (fun i _ => ha i) (fun i _ => hf i) x
  rw [hsub,hprod,hparts,← law]
  change _ = (_ + coordinateDivergence B x + _) - coordinateDivergence B x
  rw [add_right_comm,add_sub_cancel_right,add_comm]
  simp only [currentLift,Finset.mul_sum,mul_add,Finset.sum_add_distrib,
    Fintype.sum_prod_type,D,A,F,mul_left_comm,mul_comm]
  congr 1
  rw [Finset.sum_comm]

end LeanSolid.Noether
