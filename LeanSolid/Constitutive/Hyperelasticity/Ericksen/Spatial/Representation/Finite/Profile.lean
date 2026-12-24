module

public import LeanSolid.Constitutive.Hyperelasticity.Ericksen.Spatial.Representation.Finite.Seam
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

/-! # Divided differences for the real branch -/

@[expose] public section

noncomputable section
namespace LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial.Representation.Finite

open LeanSolid.Math LeanSolid.ContinuumMechanics
open LeanSolid.ContinuumMechanics.Hyperelasticity
open scoped ContDiff Matrix.Norms.Operator Topology
open Filter
variable {H f : V → ℝ} {n N m : ℕ} {b : Fin N → ℝ}

/-- Linear change of frame coordinates that exchanges two eigenvalue labels. -/
def mix : V →L[ℝ] V :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v : V => ![v 0, -(v 1 + v 2)/2, (v 2 - 3*v 1)/2]
      map_add' := by
        intro u v
        funext i
        fin_cases i <;> simp <;> ring
      map_smul' := by
        intro a v
        funext i
        fin_cases i <;> simp <;> ring }

theorem branch_mix (H : V → ℝ) : branch 1 H ∘ mix = branch 1 H := by
  funext v
  have he : chart (side 1 (mix v)) = chart (side 1 v) := by
    change chart (side 1 ![v 0, -(v 1+v 2)/2, (v 2-3*v 1)/2]) = _
    funext i
    fin_cases i <;> simp [chart, side] <;> ring
  exact congrArg H he

theorem mix_difference (hf : Differentiable ℝ f) (hm : f ∘ mix = f) (v : V) :
    partialDeriv f 1 v - partialDeriv f 2 v = -2 * partialDeriv f 2 (mix v) := by
  let a : V := Pi.single 1 1 - Pi.single 2 1
  have he : mix a = (-2 : ℝ) • (Pi.single 2 1 : V) := by
    change ![a 0, -(a 1+a 2)/2, (a 2-3*a 1)/2] = _
    funext i
    fin_cases i <;> norm_num [a, Pi.single_apply]
  have h := (hf (mix v)).hasFDerivAt.comp v mix.hasFDerivAt
  rw [hm] at h
  have ht : fderiv ℝ f v a = fderiv ℝ f (mix v) (mix a) := by rw [h.fderiv]; rfl
  rw [he, map_smul, smul_eq_mul] at ht
  unfold a at ht
  rw [map_sub] at ht
  exact ht

theorem mix_normal (hf : ContDiff ℝ 2 f) (he : SymLast f) (hm : f ∘ mix = f) (v : V) :
    partialDeriv f 1 v - partialDeriv f 2 v =
      -2 * (v 2 - 3*v 1) * normal f (mix v) := by
  rw [mix_difference (hf.differentiable (by norm_num)) hm,
    he.normal_identity hf (mix v)]
  change -2 * (2 * ((v 2 - 3*v 1)/2) * _) = _
  ring

theorem mix_reflected (hf : ContDiff ℝ 2 f) (he : SymLast f) (hm : f ∘ mix = f) (v : V) :
    partialDeriv f 1 v + partialDeriv f 2 v =
      2 * (v 2 + 3*v 1) * normal f (mix (stretch (-1) v)) := by
  have hd := hf.differentiable (by norm_num)
  have h := mix_normal hf he hm (stretch (-1) v)
  rw [show stretch (-1) v 2 = -v 2 from neg_one_mul _, show stretch (-1) v 1 = v 1 from rfl] at h
  have h1 := he.partial hd 1 v
  have h2 := he.partial hd 2 v
  simp only [factor, show (1 : Fin 3) ≠ 2 by decide, ↓reduceIte] at h1 h2
  linarith

/-- Difference of the normal quotient between the two reflected label exchanges. -/
def jump (f : V → ℝ) (v : V) :=
  normal f (mix (stretch (-1) v)) - normal f (mix v)

/-- Candidate derivative in the third centered coefficient. -/
def cubicD (f : V → ℝ) (v : V) := strip (jump f) v / 2

/-- Candidate derivative in the second centered coefficient. -/
def quadD (f : V → ℝ) (v : V) := 3 * normal f v - 6 * v 1 * cubicD f v

theorem jump_regular (hf : ContDiff ℝ ((n+3 : ℕ) : ℕ∞ω) f) :
    ContDiff ℝ ((n+1 : ℕ) : ℕ∞ω) (jump f) :=
  ((normal_regular (n := n+1) hf).comp (mix.contDiff.comp (stretch (-1)).contDiff)).sub
    ((normal_regular (n := n+1) hf).comp mix.contDiff)

theorem cubicD_regular (hf : ContDiff ℝ ((n+3 : ℕ) : ℕ∞ω) f) :
    ContDiff ℝ n (cubicD f) :=
  (strip_regular (jump_regular hf)).div_const 2

theorem quadD_regular (hf : ContDiff ℝ ((n+3 : ℕ) : ℕ∞ω) f) :
    ContDiff ℝ n (quadD f) := by
  have hn := normal_regular (n := n) (hf.of_le (by norm_cast; omega))
  have hr := cubicD_regular hf
  exact (contDiff_const.mul hn).sub ((contDiff_const.mul
    (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 1)).mul hr)

theorem jump_eq (hf : ContDiff ℝ ((n+3 : ℕ) : ℕ∞ω) f) (v : V) :
    jump f v = 2 * v 2 * cubicD f v := by
  have hz (w : V) (hw : w 2 = 0) : jump f w = 0 := by
    have he : stretch (-1) w = w := by
      change ![w 0,w 1,-1*w 2] = w
      funext i
      fin_cases i <;> simp [hw]
    simp [jump, he]
  rw [strip_identity ((jump_regular hf).of_le (by simp)) hz v, cubicD]
  ring

theorem real_tangent (hf : ContDiff ℝ ((n+3 : ℕ) : ℕ∞ω) f)
    (he : SymLast f) (hm : f ∘ mix = f) {v : V} (hv : v 2 ≠ 0) :
    partialDeriv f 1 v = 6 * v 1 * normal f v +
      2 * (v 2 ^ 2 - 9 * v 1 ^ 2) * cubicD f v := by
  have hc : ContDiff ℝ 2 f := hf.of_le (by norm_cast; omega)
  have hd := jump_eq hf v
  unfold jump at hd
  apply mul_left_cancel₀ hv
  linear_combination
    (v 2 + 3*v 1)/2 * mix_normal hc he hm v +
    (v 2 - 3*v 1)/2 * mix_reflected hc he hm v +
    (v 2^2 - 9*v 1^2) * hd + 3*v 1 * he.normal_identity hc v

end LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial.Representation.Finite
