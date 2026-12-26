module

public import LeanSolid.Constitutive.Hyperelasticity.Ericksen.Spatial.Representation.Finite.Cubic
import LeanSolid.Math.Calculus.Theorems
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Finite jets vanishing on the last coordinate plane -/

@[expose] public section

noncomputable section
namespace LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial.Representation.Finite

open LeanSolid.Math LeanSolid.ContinuumMechanics
open LeanSolid.ContinuumMechanics.Hyperelasticity
open scoped ContDiff Matrix.Norms.Operator Topology
open Filter
variable {f g : V → ℝ} {n m : ℕ}

/-- Vanishing through order n on the entire plane, including mixed derivatives. -/
def Flat : ℕ → (V → ℝ) → Prop
  | 0, f => ContDiff ℝ 0 f ∧ ∀ v : V, v 2 = 0 → f v = 0
  | n + 1, f => ContDiff ℝ ((n + 1 : ℕ) : ℕ∞ω) f ∧
      (∀ v : V, v 2 = 0 → f v = 0) ∧ ∀ i, Flat n (partialDeriv f i)

theorem Flat.regular (h : Flat n f) : ContDiff ℝ n f := by
  cases n with
  | zero => rw [Nat.cast_zero]; exact h.1
  | succ n => exact h.1

theorem Flat.vanish (h : Flat n f) {v : V} (hv : v 2 = 0) : f v = 0 := by
  cases n with
  | zero => exact h.2 v hv
  | succ n => exact h.2.1 v hv

theorem Flat.partial (h : Flat (n + 1) f) (i : Fin 3) : Flat n (partialDeriv f i) :=
  h.2.2 i

theorem Flat.lower (h : Flat n f) (hm : m ≤ n) : Flat m f := by
  induction m generalizing n f with
  | zero =>
    exact ⟨h.regular.of_le (by simp), fun _ hv => h.vanish hv⟩
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      exact ⟨h.regular.of_le (Nat.cast_le.mpr hm), fun _ hv => h.vanish hv,
        fun i => ih (h.partial i) (by omega)⟩

theorem flat_zero (n : ℕ) : Flat n (fun _ => 0) := by
  induction n with
  | zero => exact ⟨contDiff_const, fun _ _ => rfl⟩
  | succ n ih =>
    refine ⟨contDiff_const, fun _ _ => rfl, fun i => ?_⟩
    rwa [partial_const]

theorem Flat.add (h : Flat n f) (hg : Flat n g) : Flat n (fun v => f v + g v) := by
  have hz : ∀ v : V, v 2 = 0 → f v + g v = 0 := fun v hv => by
    rw [h.vanish hv, hg.vanish hv, zero_add]
  induction n generalizing f g with
  | zero => exact ⟨h.1.add hg.1, hz⟩
  | succ n ih =>
    refine ⟨h.regular.add hg.regular, hz, fun i => ?_⟩
    rw [partial_add (h.regular.differentiable (by simp)) (hg.regular.differentiable (by simp))]
    exact ih (h.partial i) (hg.partial i) (fun _ hv => by
      rw [(h.partial i).vanish hv, (hg.partial i).vanish hv, zero_add])

theorem Flat.mul (h : Flat n f) (hg : ContDiff ℝ n g) : Flat n (fun v => g v * f v) := by
  induction n generalizing f g with
  | zero =>
    rw [Nat.cast_zero] at hg
    exact ⟨hg.mul h.1, fun _ hv => by simp [h.vanish hv]⟩
  | succ n ih =>
    refine ⟨hg.mul h.regular, fun _ hv => by simp [h.vanish hv], fun i => ?_⟩
    rw [partial_mul (hg.differentiable (by simp)) (h.regular.differentiable (by simp))]
    exact (ih (h.lower n.le_succ) (contDiff_partial hg (by simp) i)).add
      (ih (h.partial i) (hg.of_le (by norm_cast; omega)))

theorem Flat.sub (h : Flat n f) (hg : Flat n g) : Flat n (fun v => f v - g v) := by
  simpa only [neg_one_mul, sub_eq_add_neg] using h.add (hg.mul (contDiff_const (c := (-1 : ℝ))))

theorem flat_of_partials (hc : Continuous f) (hz : ∀ v : V, v 2 = 0 → f v = 0)
    {d : Fin 3 → V → ℝ} (hd : ∀ i, Flat n (d i))
    (hf : ∀ v : V, v 2 ≠ 0 → DifferentiableAt ℝ f v)
    (hp : ∀ (v : V), v 2 ≠ 0 → ∀ i, partialDeriv f i v = d i v) : Flat (n+1) f := by
  have hreg := covector_regular (g := d) (fun i => (hd i).regular)
  have h := across_plane 2 hc hreg.continuous
    (fun v hv => partials_deriv (hf v hv) (hp v hv))
  refine ⟨?_, hz, fun i => ?_⟩
  · rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    refine ⟨fun v => (h v).differentiableAt, by simp, ?_⟩
    rw [show fderiv ℝ f = fun v => covector (fun i => d i v) from funext fun v => (h v).fderiv]
    exact hreg
  · have he : partialDeriv f i = d i := by
      funext v
      rw [partialDeriv, (h v).fderiv, covector_basis]
    rw [he]
    exact hd i

end LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial.Representation.Finite
