module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Derivative-dependent generators and the limitations of point jets. -/

@[expose] public section
noncomputable section
open Filter Set
open scoped ContDiff Topology
namespace LeanSolid.Noether

/-- Vertical evolution with first derivative generator on scalar
fields of one coordinate. Translation solves the evolution exactly. -/
def jetShift (t : ℝ) (u : ℝ → ℝ) (x : ℝ) := u (x+t)

theorem jetShift_add (s t : ℝ) (u : ℝ → ℝ) :
    jetShift s (jetShift t u) = jetShift (s+t) u := by
  funext x
  simp [jetShift,add_assoc]

theorem jetShift_generator {u : ℝ → ℝ} (hu : ContDiff ℝ ∞ u) (x t : ℝ) :
    HasDerivAt (fun s => jetShift s u x) (deriv (jetShift t u) x) t := by
  have h := (hu.differentiable (by simp) (x+t)).hasDerivAt
  have hd : HasDerivAt (jetShift t u) (deriv u (x+t)) x := h.comp_add_const x t
  rw [hd.deriv]
  exact h.comp_const_add x t

theorem jetShift_orders (u : ℝ → ℝ) (x : ℝ) (n : ℕ) :
    iteratedDeriv n (fun s => jetShift s u x) 0 = iteratedDeriv n u x := by
  have h (k : ℕ) : iteratedDeriv k (fun s => jetShift s u x) =
      fun t => iteratedDeriv k u (x+t) := by
    induction k with
    | zero => simp [jetShift]
    | succ k ih =>
      rw [iteratedDeriv_succ,ih,iteratedDeriv_succ]
      funext y
      exact deriv_comp_const_add _ _ _
  simp only [h,add_zero]

/-- Even the full Taylor jet fails to determine the finite shift in
the smooth category, for every nonzero amplitude, however small. -/
theorem jetShift_not_determined (t : ℝ) (ht : t ≠ 0) :
    ∃ u v : ℝ → ℝ, ContDiff ℝ ∞ u ∧ ContDiff ℝ ∞ v ∧
      (∀ n, iteratedDeriv n u 0 = iteratedDeriv n v 0) ∧
      jetShift t u 0 ≠ jetShift t v 0 := by
  obtain ⟨u,hs,_,hu,_,hv⟩ := exists_contDiff_tsupport_subset (n := ⊤)
    (x := t) (s := ({0} : Set ℝ)ᶜ) (isClosed_singleton.isOpen_compl.mem_nhds ht)
  have he : u =ᶠ[𝓝 0] (fun _ => 0) :=
    notMem_tsupport_iff_eventuallyEq.mp (fun h => hs h rfl)
  exact ⟨u,fun _ => 0,hu,contDiff_const,
    fun n => (he.iteratedDeriv n).self_of_nhds,by simp [jetShift,hv]⟩

/-- Noether's §3 example for density p²/2. The transport flux is -u
and the fixed-coordinate characteristic is x, on the nonzero-slope locus. -/
theorem noether_slope_lift (x u p : ℝ) (hp : p ≠ 0) :
    let ξ := -2*u/p^2
    let η := x - 2*u/p
    η - p*ξ = x ∧ p^2/2 * ξ = -u := by
  dsimp
  constructor <;> field_simp; ring

/-- Off-shell divergence relation in the same example, including points
at which the slope vanishes. -/
theorem noether_slope_current {u : ℝ → ℝ} (hu : ContDiff ℝ ∞ u) (x : ℝ) :
    HasDerivAt (fun y => u y - deriv u y * y) (-deriv (deriv u) x * x) x := by
  have h := (hu.differentiable (by simp) x).hasDerivAt
  have hd := ((show ContDiff ℝ 1 (deriv u) from (hu.of_le (show (1:WithTop ℕ∞) + 1 ≤ ∞ by simp)).deriv').differentiable (by simp) x).hasDerivAt
  exact (h.sub (hd.mul (hasDerivAt_id' x))).congr_deriv (by ring)
end LeanSolid.Noether
