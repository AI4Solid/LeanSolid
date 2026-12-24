module

public import LeanSolid.Constitutive.Hyperelasticity.Ericksen.Spatial.Classification.FirstOrder
import LeanSolid.Math.Calculus.Theorems
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Matrix.Normed

@[expose] public section

noncomputable section
namespace LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial.Classification

open LeanSolid.Math LeanSolid.ContinuumMechanics
open LeanSolid.ContinuumMechanics.Hyperelasticity
open scoped Matrix

variable {D : Set V} {c : V → Mat} {x : V} {a : Mat}

open Filter
open scoped Topology ContDiff
open scoped Matrix.Norms.Operator

theorem firstKind_swap (hc : IsMetricOn D c) (hx : x ∈ D) (i j : Fin 3) :
    firstKind c x j i = firstKind c x i j := by
  funext k
  unfold firstKind
  rw [Reconstruction.mp_symm hc hx j i k, add_comm]

theorem firstKind_diagonal (hc : IsMetricOn D c) (hx : x ∈ D) (i k : Fin 3) :
    firstKind c x i i k = partialDeriv (fun y => c y k i) i x -
      partialDeriv (fun y => c y i i) k x / 2 := by
  unfold firstKind
  rw [Reconstruction.mp_symm hc hx i k i]
  ring

theorem firstKind_mixed (hc : IsMetricOn D c) (hx : x ∈ D) (i k : Fin 3) :
    firstKind c x i k i = partialDeriv (fun y => c y i i) k x / 2 := by
  unfold firstKind
  rw [Reconstruction.mp_symm hc hx k i i]
  ring

theorem trace_partial_sum (hc : IsMetricOn D c) (hx : x ∈ D) (k : Fin 3) :
    (∑ i, partialDeriv (fun y => c y i i) k x) =
      partialDeriv (fun y => (c y).trace) k x :=
  (partial_sum_at (u := fun i y => c y i i) (fun i => metric_diff hc hx i i) k).symm

theorem firstKind_traces_zero (h : IsAdmissibleOn D c) (hx : x ∈ D) (k : Fin 3) :
    (∑ i, firstKind c x i i k) = 0 ∧ (∑ i, firstKind c x i k i) = 0 := by
  obtain ⟨hd,ht⟩ := div_trace_zero h hx
  have hdiv : (∑ i, partialDeriv (fun y => c y k i) i x) = 0 := congrFun hd k
  have htr : partialDeriv (fun y => (c y).trace) k x = 0 := congrFun ht k
  simp only [firstKind_diagonal h.1 hx, firstKind_mixed h.1 hx, Finset.sum_sub_distrib,
    div_eq_mul_inv, ← Finset.sum_mul, trace_partial_sum h.1 hx, htr, hdiv, zero_mul, sub_zero,
    and_self]

theorem firstKind_diff (hc : IsMetricOn D c) (hx : x ∈ D) (i j k : Fin 3) :
    DifferentiableAt ℝ (fun y => firstKind c y i j k) x :=
  (Reconstruction.entry k j).differentiableAt.comp x
    ((Reconstruction.lower_c1 hc hx i).differentiableAt one_ne_zero)

theorem sum_partial_zero {u : Fin 3 → V → ℝ} (ho : IsOpen D) (hx : x ∈ D)
    (hu : ∀ i, DifferentiableAt ℝ (u i) x) (hz : ∀ y ∈ D, ∑ i, u i y = 0) (k : Fin 3) :
    (∑ i, partialDeriv (u i) k x) = 0 := by
  have he : (fun y => ∑ i, u i y) =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) :=
    eventually_of_mem (ho.mem_nhds hx) hz
  rw [← partial_sum_at hu, partial_congr_at he, partial_const]

theorem contracted_derivatives (h : IsAdmissibleOn D c) (hx : x ∈ D) :
    (∑ i, ∑ j, (partialDeriv (fun y => firstKind c y i j i) j x -
      partialDeriv (fun y => firstKind c y j j i) i x)) = 0 := by
  simp only [Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun i j => partialDeriv (fun y => firstKind c y i j i) j x)]
  have h₁ (j : Fin 3) := sum_partial_zero (u := fun i y => firstKind c y i j i) h.1.1 hx
    (fun i => firstKind_diff h.1 hx i j i) (fun y hy => (firstKind_traces_zero h hy j).2) j
  have h₂ (i : Fin 3) := sum_partial_zero (u := fun j y => firstKind c y j j i) h.1.1 hx
    (fun j => firstKind_diff h.1 hx j j i) (fun y hy => (firstKind_traces_zero h hy i).1) i
  simp only [h₁, h₂, Finset.sum_const_zero, sub_zero]

theorem inverse_pair (a : Mat) (u v : V) :
    (∑ r, ∑ s, a⁻¹ r s * (u r * v s)) = u ⬝ᵥ (a⁻¹ *ᵥ v) := by
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem curvature_diagonal (hc : IsMetricOn D c) (hx : x ∈ D) (i j : Fin 3) :
    paperCurvature c x i j j i =
      (partialDeriv (fun y => firstKind c y i j i) j x -
       partialDeriv (fun y => firstKind c y j j i) i x) +
      (firstKind c x j j ⬝ᵥ ((c x)⁻¹ *ᵥ firstKind c x i i) -
       firstKind c x i j ⬝ᵥ ((c x)⁻¹ *ᵥ firstKind c x i j)) := by
  rw [curvature_split hc hx, firstKind_swap hc hx i j]
  simp only [mul_sub, Finset.sum_sub_distrib, inverse_pair]

theorem diagonal_pair_zero (h : IsAdmissibleOn D c) (hx : x ∈ D) (i : Fin 3) :
    (∑ j, firstKind c x j j ⬝ᵥ ((c x)⁻¹ *ᵥ firstKind c x i i)) = 0 := by
  have he : (∑ j, firstKind c x j j) = (0 : V) := by
    funext k
    rw [Finset.sum_apply]
    exact (firstKind_traces_zero h hx k).1
  rw [← sum_dotProduct, he, zero_dotProduct]

theorem contracted_curvature (h : IsAdmissibleOn D c) (hx : x ∈ D) :
    (∑ i, ∑ j, paperCurvature c x i j j i) =
      -(∑ i, ∑ j, firstKind c x i j ⬝ᵥ ((c x)⁻¹ *ᵥ firstKind c x i j)) := by
  simp only [curvature_diagonal h.1 hx, Finset.sum_add_distrib]
  rw [contracted_derivatives h hx, zero_add]
  simp only [Finset.sum_sub_distrib, diagonal_pair_zero h hx, zero_sub,
    Finset.sum_neg_distrib]

end LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial.Classification
