module

public import LeanSolid.Constitutive.Hyperelasticity.Ericksen.Spatial.Reconstruction.Frame
import LeanSolid.Math.Calculus.Theorems
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.FunProp

@[expose] public section

noncomputable section
namespace LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial.Classification

open LeanSolid.Math LeanSolid.ContinuumMechanics
open LeanSolid.ContinuumMechanics.Hyperelasticity
open scoped Matrix

variable {D : Set V} {c : V → Mat} {x : V} {a : Mat}

open Filter
open scoped Topology ContDiff

/-- The ordered term of (3.2), after cancelling the positive density ratio. -/
def mixedTerm (c : V → Mat) (x : V) (n m : Fin 3) : V :=
  (invariantGradient (c x) (Pi.single n 1) * c x).mulVec
    (coordinateGradient (fun y => principalInvariants (c y) m) x)

theorem coordinate_energy (n : Fin 3) : IsSpatialEnergy (fun s => s n) :=
  ⟨Set.univ, isOpen_univ, fun _ _ => Set.mem_univ _,
    (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) n).contDiffOn⟩

theorem product_energy (n m : Fin 3) : IsSpatialEnergy (fun s => s n * s m) :=
  ⟨Set.univ, isOpen_univ, fun _ _ => Set.mem_univ _,
    ((contDiff_apply ℝ (fun _ : Fin 3 => ℝ) n).mul
      (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) m)).contDiffOn⟩

theorem partial_coordinate (n i : Fin 3) :
    partialDeriv (fun s : V => s n) i = fun _ => if n = i then 1 else 0 := by
  funext s
  simp [partial_coord, Pi.single_apply]

theorem residual_coordinate (n : Fin 3) :
    paperResidual (fun s => s n) c x =
      tensorDivergence (fun y => fluxCoeff (c y) n) x := by
  simp [paperResidual, partial_coordinate, partial_const, ite_smul]

theorem product_hessian (n m i j : Fin 3) (s : V) :
    partialDeriv (partialDeriv (fun t : V => t n * t m) i) j s =
      (if n = i then (1 : ℝ) else 0) * (if m = j then 1 else 0) +
      (if m = i then (1 : ℝ) else 0) * (if n = j then 1 else 0) := by
  have hd (k : Fin 3) : Differentiable ℝ (fun t : V => t k) :=
    differentiable_apply k
  let δ := fun k : Fin 3 => if k = i then (1 : ℝ) else 0
  have h : partialDeriv (fun t : V => t n * t m) i =
      fun t => δ n * t m + δ m * t n := by
    rw [partial_mul (hd n) (hd m), partial_coordinate, partial_coordinate]
    funext t
    unfold δ
    rw [mul_comm (t n)]
  rw [h, partial_add ((hd m).const_mul (δ n)) ((hd n).const_mul (δ m)),
    partial_const_mul _ (hd m), partial_const_mul _ (hd n), partial_coordinate,
    partial_coordinate]

theorem residual_second {W : V → ℝ}
    (hd : ∀ n, tensorDivergence (fun y => fluxCoeff (c y) n) x = 0) :
    paperResidual W c x = densityRatio (c x) •
      ∑ n, ∑ m, partialDeriv (partialDeriv W n) m (principalInvariants (c x)) •
        mixedTerm c x n m := by
  simp only [paperResidual, hd, smul_zero, Finset.sum_const_zero, zero_add]
  simp only [mixedTerm, fluxCoeff, Matrix.smul_mulVec, Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

theorem residual_product
    (hd : ∀ n, tensorDivergence (fun y => fluxCoeff (c y) n) x = 0) (n m : Fin 3) :
    paperResidual (fun s => s n * s m) c x =
      densityRatio (c x) • (mixedTerm c x n m + mixedTerm c x m n) := by
  rw [residual_second hd]
  simp [product_hessian, add_smul, ite_smul, Finset.sum_add_distrib]

theorem hessian_contraction_zero {b : Fin 3 → Fin 3 → ℝ}
    (hb : ∀ i j, b i j = b j i) (hm : ∀ i j, mixedTerm c x i j + mixedTerm c x j i = 0) :
    (∑ i, ∑ j, b i j • mixedTerm c x i j) = 0 := by
  let f := fun i j => b i j • mixedTerm c x i j
  have h : (∑ i, ∑ j, f i j) + (∑ i, ∑ j, f j i) = 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j _ => ?_
    unfold f
    rw [hb j i, ← smul_add, hm, smul_zero]
  rw [Finset.sum_comm (f := fun i j => f j i), ← two_smul ℝ] at h
  exact (smul_eq_zero.mp h).resolve_left (by norm_num)

theorem density_pos (ha : a.PosDef) : 0 < densityRatio a :=
  Real.sqrt_pos.mpr ha.det_pos

theorem paper_coefficients_iff (hc : IsMetricOn D c) (hx : x ∈ D) :
    (∀ W : V → ℝ, IsSpatialEnergy W → paperResidual W c x = 0) ↔
      (∀ n, tensorDivergence (fun y => fluxCoeff (c y) n) x = 0) ∧
      (∀ n m, mixedTerm c x n m + mixedTerm c x m n = 0) := by
  constructor
  · intro he
    have hd (n : Fin 3) : tensorDivergence (fun y => fluxCoeff (c y) n) x = 0 :=
      (residual_coordinate n).symm.trans (he _ (coordinate_energy n))
    refine ⟨hd, fun n m => ?_⟩
    have h := he _ (product_energy n m)
    rw [residual_product hd] at h
    exact (smul_eq_zero.mp h).resolve_left (density_pos (hc.2.1 x hx)).ne'
  · rintro ⟨hd,hm⟩ W hw
    have hs : ContDiffAt ℝ 2 W (principalInvariants (c x)) :=
      (energy_smooth_at hw (hc.2.1 x hx)).of_le (by simp)
    rw [residual_second hd, hessian_contraction_zero (partial_partial_comm_at hs) hm,
      smul_zero]

end LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial.Classification
