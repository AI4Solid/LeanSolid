import LeanSolid.Elastostatics.Sobolev.Variational

/-!
# Multidimensional first-order Noether identities

On an open subset of Cartesian space, vanishing of the integrated first
variation for every compactly supported scalar parameter yields a pointwise
identity among the Euler–Lagrange expressions of finitely many fields.
This is the first-order integration-by-parts step in §2 of Noether (1918),
https://arxiv.org/abs/physics/0503066.
-/

open MeasureTheory Set LeanSolid.Math LeanSolid.Elastostatics.Korn
open scoped ContDiff

namespace LeanSolid.NoetherPrototype

/-- First-order localization for one scalar parameter on an open set `U`.
The coefficients are defined on the ambient Cartesian space and the variation
is integrated against ambient Lebesgue measure, with test support inside `U`. -/
theorem first_order_variation_iff {d : ℕ} {U : Set (Vector d)} (hU : IsOpen U)
    (A : Vector d → ℝ) (B : Fin d → Vector d → ℝ)
    (hA : Continuous A) (hB : ∀ j, ContDiff ℝ 1 (B j)) :
    (∀ f : Vector d → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ U →
      (∫ x, A x * f x + ∑ j, B j x * partialDeriv f j x) = 0) ↔
    ∀ x ∈ U, A x = ∑ j, partialDeriv (B j) j x := by
  let F (x : Vector d) := A x - ∑ j, partialDeriv (B j) j x
  have hF : Continuous F :=
    hA.sub (continuous_finsetSum _ fun j _ => continuous_pd (hB j) j)
  have transfer (f : Vector d → ℝ) (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
      (∫ x, A x * f x + ∑ j, B j x * partialDeriv f j x) =
        ∫ x, f x * F x := by
    have hf₁ : ContDiff ℝ 1 f := hf.of_le (by simp)
    have hAf := integrable_mul_cs hA hf.continuous hfc
    have hBf (j : Fin d) : Integrable (fun x => B j x * partialDeriv f j x) :=
      integrable_mul_cs (hB j).continuous (continuous_pd hf₁ j) (hasCompactSupport_pd hfc j)
    have hdivf (j : Fin d) : Integrable (fun x => partialDeriv (B j) j x * f x) :=
      integrable_mul_cs (continuous_pd (hB j) j) hf.continuous hfc
    rw [integral_add hAf (integrable_finsetSum _ fun j _ => hBf j),
      integral_finsetSum _ (fun j _ => hBf j)]
    simp_rw [fun j => integral_mul_pd' (hB j) hf₁ hfc j]
    rw [Finset.sum_neg_distrib, ← integral_finsetSum _ (fun j _ => hdivf j), ← sub_eq_add_neg,
      ← integral_sub hAf (integrable_finsetSum _ fun j _ => hdivf j)]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => by
      dsimp only [F]
      rw [← Finset.sum_mul]
      ring
  constructor
  · intro h x hx
    have hzero := eq_zero_on_of_integral hF hU (fun f hf hfc hfU =>
      (transfer f hf hfc).symm.trans (h f hf hfc hfU))
    exact sub_eq_zero.mp (hzero x hx)
  · intro h f hf hfc hfU
    rw [transfer f hf hfc]
    apply integral_eq_zero_of_ae
    filter_upwards [] with x
    by_cases hx : x ∈ tsupport f
    · simp [F, h x (hfU hx)]
    · simp [image_eq_zero_of_notMem_tsupport hx]

/-- For finitely many Euler–Lagrange expressions `E i`, a scalar symmetry
parameter generates the field variations `R i * f + ∑ j, S i j * ∂ⱼ f`.
If the integrated first variation vanishes for all admissible parameters,
the resulting differential identity holds pointwise on `U`. -/
theorem first_order_field_identity {d m : ℕ} {U : Set (Vector d)} (hU : IsOpen U)
    (E R : Fin m → Vector d → ℝ) (S : Fin m → Fin d → Vector d → ℝ)
    (hER : ∀ i, Continuous (fun x => E i x * R i x))
    (hES : ∀ i j, ContDiff ℝ 1 (fun x => E i x * S i j x))
    (h : ∀ f : Vector d → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ U →
      (∫ x, ∑ i, E i x * (R i x * f x + ∑ j, S i j x * partialDeriv f j x)) = 0) :
    ∀ x ∈ U, (∑ i, E i x * R i x) =
      ∑ j, partialDeriv (fun y => ∑ i, E i y * S i j y) j x := by
  apply (first_order_variation_iff hU _ _
    (continuous_finsetSum _ fun i _ => hER i)
    (fun j => ContDiff.sum fun i _ => hES i j)).mp
  intro f hf hfc hfU
  refine (integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)).trans (h f hf hfc hfU)
  simp only [Finset.sum_mul, Finset.mul_sum, Finset.sum_add_distrib, mul_add, mul_assoc]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun (j : Fin d) (i : Fin m) => E i x * (S i j x * partialDeriv f j x))]

end LeanSolid.NoetherPrototype

#print axioms LeanSolid.NoetherPrototype.first_order_field_identity
