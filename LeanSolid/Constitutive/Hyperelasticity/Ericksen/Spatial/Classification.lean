module

public import LeanSolid.Constitutive.Hyperelasticity.Ericksen.Spatial.Classification.Contraction
import LeanSolid.Math.Calculus.Theorems
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Module.Connected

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

/-- Flatness makes the sum of all inverse-metric quadratic forms vanish. -/
theorem quadratic_sum_zero (h : IsAdmissibleOn D c) (hx : x ∈ D) :
    (∑ i, ∑ j, firstKind c x i j ⬝ᵥ ((c x)⁻¹ *ᵥ firstKind c x i j)) = 0 := by
  have he := contracted_curvature h hx
  simp only [h.2.1 x hx, Finset.sum_const_zero, eq_neg_iff_add_eq_zero, zero_add] at he
  exact he

theorem quadratic_entry_zero (h : IsAdmissibleOn D c) (hx : x ∈ D) (i j : Fin 3) :
    firstKind c x i j ⬝ᵥ ((c x)⁻¹ *ᵥ firstKind c x i j) = 0 := by
  have hn (k l : Fin 3) :
      0 ≤ firstKind c x k l ⬝ᵥ ((c x)⁻¹ *ᵥ firstKind c x k l) := by
    simpa using (h.1.2.1 x hx).inv.posSemidef.dotProduct_mulVec_nonneg (firstKind c x k l)
  have hi := (Finset.sum_eq_zero_iff_of_nonneg
    (fun k _ => Finset.sum_nonneg fun l _ => hn k l)).mp (quadratic_sum_zero h hx)
    i (Finset.mem_univ _)
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun l _ => hn i l)).mp hi j (Finset.mem_univ _)

theorem firstKind_zero (h : IsAdmissibleOn D c) (hx : x ∈ D) (i j k : Fin 3) :
    firstKind c x i j k = 0 := by
  by_contra hne
  have hv : firstKind c x i j ≠ (0 : V) := fun e => hne (congrFun e k)
  have hp : 0 < firstKind c x i j ⬝ᵥ ((c x)⁻¹ *ᵥ firstKind c x i j) := by
    simpa using (h.1.2.1 x hx).inv.dotProduct_mulVec_pos hv
  exact hp.ne' (quadratic_entry_zero h hx i j)

theorem metric_partial_zero (h : IsAdmissibleOn D c) (hx : x ∈ D) (i : Fin 3) :
    Reconstruction.matrixPartial c i x = 0 := by
  rw [Reconstruction.compatibility h.1 hx]
  ext j k
  simp only [Matrix.add_apply, Matrix.transpose_apply, Reconstruction.lower,
    Matrix.of_apply, firstKind_zero h hx, add_zero, Matrix.zero_apply]

theorem constant_on_connected_subset (h : IsAdmissibleOn D c) {U : Set V}
    (ho : IsOpen U) (hd : IsConnected U) (hs : U ⊆ D) :
    ∃ a : Mat, ∀ x ∈ U, c x = a :=
  Reconstruction.matrix_constant ho hd
    (fun _ hy => (Reconstruction.metric_c2 h.1 (hs hy)).differentiableAt (by norm_num))
    (fun _ hy => metric_partial_zero h (hs hy))

theorem admissible_constant (hd : IsConnected D) (h : IsAdmissibleOn D c) :
    ∃ a : Mat, a.PosDef ∧ ∀ x ∈ D, c x = a := by
  obtain ⟨a,ha⟩ := constant_on_connected_subset h h.1.1 hd (Set.Subset.refl D)
  obtain ⟨x,hx⟩ := hd.nonempty
  refine ⟨a,?_,ha⟩
  rw [← ha x hx]
  exact h.1.2.1 x hx

theorem admissible_locally_constant (h : IsAdmissibleOn D c) (hx : x ∈ D) :
    ∃ r : ℝ, 0 < r ∧ Metric.ball x r ⊆ D ∧
      ∀ y ∈ Metric.ball x r, c y = c x := by
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (h.1.1.mem_nhds hx)
  obtain ⟨a,ha⟩ := constant_on_connected_subset h Metric.isOpen_ball
    (Metric.isConnected_ball hr) hs
  exact ⟨r,hr,hs,fun y hy => (ha y hy).trans (ha x (Metric.mem_ball_self hr)).symm⟩

end LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial.Classification
