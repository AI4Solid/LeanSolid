module

public import LeanSolid.Constitutive.Hyperelasticity.Ericksen.Spatial.Representation.Finite.Extension
import LeanSolid.Math.Calculus.Theorems
import LeanSolid.ContinuumMechanics.Theorems
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Centered cubic coefficients and a chart at a separated root -/

@[expose] public section

noncomputable section
namespace LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial.Representation.Finite

open LeanSolid.Math LeanSolid.ContinuumMechanics
open LeanSolid.ContinuumMechanics.Hyperelasticity
open scoped ContDiff Matrix.Norms.Operator Topology
open Filter

/-- Mean root and centered cubic coefficients computed from the elementary invariants. -/
def center (s : V) : V :=
  let m := s 0 / 3
  ![m, m ^ 2 - s 1 / 3, s 2 - m * s 1 + 2 * m ^ 3]

/-- Elementary invariants recovered from the mean root and centered coefficients. -/
def uncenter (v : V) : V :=
  ![3 * v 0, 3 * (v 0 ^ 2 - v 1), v 0 ^ 3 - 3 * v 0 * v 1 + v 2]

theorem uncenter_center (s : V) : uncenter (center s) = s := by
  funext i
  fin_cases i <;> simp [center, uncenter] <;> ring

theorem center_uncenter (v : V) : center (uncenter v) = v := by
  funext i
  fin_cases i <;> simp [center, uncenter]
  ring

theorem center_regular : ContDiff ℝ ∞ center := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp [center] <;> fun_prop

theorem uncenter_regular : ContDiff ℝ ∞ uncenter := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp [uncenter] <;> fun_prop

/-- Three eigenvalues in terms of their mean, a double-root coordinate and the half gap of the
first two. -/
def frame (v : V) : V :=
  ![v 0 + v 1 + v 2, v 0 + v 1 - v 2, v 0 - 2 * v 1]

/-- Inverse of `frame`. -/
def unframe (u : V) : V :=
  ![(u 0 + u 1 + u 2) / 3, (u 0 + u 1 - 2 * u 2) / 6, (u 0 - u 1) / 2]

theorem frame_unframe (u : V) : frame (unframe u) = u := by
  funext i
  fin_cases i <;> simp [frame, unframe] <;> ring

theorem frame_regular : ContDiff ℝ ∞ frame := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp [frame] <;> fun_prop

theorem frame_even {f : V → ℝ} (hs : PermInvariantOn Set.univ f) :
    SymLast (f ∘ frame) := by
  funext v
  have h : frame (stretch (-1) v) = frame v ∘ Equiv.swap 0 1 := by
    change frame ![v 0, v 1, -1 * v 2] = _
    funext i
    fin_cases i <;> norm_num [frame, Equiv.swap_apply_def]
    ring
  exact (congrArg f h).trans (hs _ trivial _)

/-- Centered cubic coefficients in terms of the coordinates of `frame`, with the last one squared.
-/
def chart (v : V) : V :=
  ![v 0, v 1 ^ 2 + v 2 / 3, -2 * v 1 ^ 3 + 2 * v 1 * v 2]

/-- The map that squares the last coordinate. -/
def squareLast (v : V) : V := ![v 0, v 1, v 2 ^ 2]

theorem centered_frame (v : V) :
    center (elementary (frame v)) = chart (squareLast v) := by
  funext i
  fin_cases i <;>
    simp [center, elementary, rivlin_diagonal_invariants, frame, chart, squareLast] <;> ring

theorem chart_regular : ContDiff ℝ ∞ chart := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp [chart] <;> fun_prop

theorem chart_gradient (v : V) :
    deformationGradient chart v =
      !![1, 0, 0; 0, 2 * v 1, 1/3; 0, -6 * v 1 ^ 2 + 2 * v 2, 2 * v 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp (disch := fun_prop) [deformationGradient, chart, show ∀ a : ℝ, a ^ 3 = a * a * a by intro a; ring, pow_two, div_eq_mul_inv,
      partial_neg, partial_add, partial_mul, partial_coord, partial_const, Pi.single_apply] <;>
    ring

theorem chart_det (v : V) :
    (deformationGradient chart v).det = 6 * v 1 ^ 2 - 2 * v 2 / 3 := by
  rw [chart_gradient, Matrix.det_fin_three]
  simp
  ring

theorem chart_equiv {v : V} (hv : v 2 ≠ 9 * v 1 ^ 2) :
    ∃ L : V ≃L[ℝ] V, HasFDerivAt chart (L : V →L[ℝ] V) v := by
  have he := chart_regular.differentiable (by simp) v
  have hd : (deformationGradient chart v).det ≠ 0 := by rw [chart_det]; exact fun h => hv (by linarith)
  have hu := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hd)
  rw [deformationGradient_eq_toMatrix he] at hu
  let A := (fderiv ℝ chart v).toLinearMap
  have hA : Function.Injective A := by
    intro x y h
    apply Matrix.mulVec_injective_of_isUnit hu
    simpa only [LinearMap.toMatrix'_mulVec] using h
  let L := LinearEquiv.ofBijective A ⟨hA, LinearMap.injective_iff_surjective.mp hA⟩
  exact ⟨L.toContinuousLinearEquiv, he.hasFDerivAt⟩

theorem chart_section {v : V} (hv : v 2 ≠ 9 * v 1 ^ 2) :
    ∃ g : V → V, ContDiffAt ℝ ∞ g (chart v) ∧ g (chart v) = v ∧
      ∀ᶠ s in 𝓝 (chart v), chart (g s) = s := by
  obtain ⟨L, hL⟩ := chart_equiv hv
  have hf := chart_regular.contDiffAt (x := v)
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  let e := hf.toOpenPartialHomeomorph chart hL hn
  have hs : v ∈ e.source := hf.mem_toOpenPartialHomeomorph_source hL hn
  refine ⟨e.symm, ?_, e.left_inv hs, ?_⟩
  · apply e.contDiffAt_symm (e.map_source hs) (f₀' := L)
    · rw [e.left_inv hs]
      exact hL
    · exact chart_regular.contDiffAt
  · filter_upwards [e.open_target.mem_nhds (e.map_source hs)] with s h using e.right_inv h

end LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial.Representation.Finite
