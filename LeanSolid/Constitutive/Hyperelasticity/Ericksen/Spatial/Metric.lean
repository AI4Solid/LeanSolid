module

public import LeanSolid.Constitutive.Hyperelasticity.Ericksen.Spatial.Charts
import LeanSolid.Math.Calculus.Theorems
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
namespace LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial

open LeanSolid.Math LeanSolid.ContinuumMechanics
open LeanSolid.ContinuumMechanics.Hyperelasticity
open scoped ContDiff

variable {Ω U D : Set V} {χ ψ : V → V} {X x : V}
variable {W : V → ℝ} {c : V → Mat} {F : Mat}
open Filter
open scoped Topology Matrix

/-- Vector-valued partial derivative in the direction of one Cartesian axis. -/
def pd (i : Fin 3) (u : V → V) (y : V) : V :=
  fun r => partialDeriv (fun z => u z r) i y

theorem pd_c2 (hp : IsInverseChart U χ ψ) (hx : x ∈ χ '' U) (i r : Fin 3) :
    ContDiffAt ℝ 2 (fun y => pd i ψ y r) x :=
  partial_c2_at (contDiffAt_pi.mp
    (hp.2.2.2.contDiffAt (hp.2.1.mem_nhds hx)) r) i

theorem metric_pair (ψ : V → V) (i j : Fin 3) (y : V) :
    spatialMetric ψ y i j = pd i ψ y ⬝ᵥ pd j ψ y := rfl

theorem metric_regular (hχ : IsDeformationOn U χ) (hp : IsInverseChart U χ ψ) :
    IsMetricOn (χ '' U) (spatialMetric ψ) := by
  refine ⟨hp.2.1, fun _ hy => metric_positive hχ hp hy, ?_⟩
  intro i j y hy
  apply ContDiffAt.contDiffWithinAt
  simp only [metric_pair, dotProduct]
  exact ContDiffAt.sum (f := fun r z => pd i ψ z r * pd j ψ z r)
    (fun r _ => (pd_c2 hp hy i r).mul (pd_c2 hp hy j r))

theorem pd_comm {u : V → V} (hu : ∀ r, ContDiffAt ℝ 2 (fun y => u y r) x)
    (i j : Fin 3) : pd i (pd j u) x = pd j (pd i u) x := by
  funext r
  exact partial_partial_comm_at (hu r) j i

theorem partial_pair {u v : V → V}
    (hu : ∀ r, DifferentiableAt ℝ (fun y => u y r) x)
    (hv : ∀ r, DifferentiableAt ℝ (fun y => v y r) x) (k : Fin 3) :
    partialDeriv (fun y => u y ⬝ᵥ v y) k x =
      u x ⬝ᵥ pd k v x + v x ⬝ᵥ pd k u x := by
  unfold dotProduct
  rw [partial_sum_at (u := fun r y => u y r * v y r)
    (fun r => (hu r).mul (hv r)) k, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun r _ => partial_mul_at (hu r) (hv r) k

theorem firstKind_pair (hp : IsInverseChart U χ ψ) (hx : x ∈ χ '' U) (i j k : Fin 3) :
    firstKind (spatialMetric ψ) x i j k = pd k ψ x ⬝ᵥ pd i (pd j ψ) x := by
  have hd (a r : Fin 3) := (pd_c2 hp hx a r).differentiableAt (by norm_num)
  have h2 (r : Fin 3) := (contDiffAt_pi.mp
    (hp.2.2.2.contDiffAt (hp.2.1.mem_nhds hx)) r).of_le (by norm_num : (2 : ℕ∞ω) ≤ 3)
  simp only [firstKind, metric_pair]
  rw [partial_pair (u := pd i ψ) (v := pd k ψ) (hd i) (hd k),
    partial_pair (u := pd j ψ) (v := pd k ψ) (hd j) (hd k),
    partial_pair (u := pd i ψ) (v := pd j ψ) (hd i) (hd j),
    pd_comm (u := ψ) h2 j i, pd_comm (u := ψ) h2 k j, pd_comm (u := ψ) h2 k i]
  ring

theorem d_firstKind_pair (hp : IsInverseChart U χ ψ) (hx : x ∈ χ '' U)
    (i k m j : Fin 3) :
    partialDeriv (fun y => firstKind (spatialMetric ψ) y i k m) j x =
      pd m ψ x ⬝ᵥ pd j (pd i (pd k ψ)) x + pd i (pd k ψ) x ⬝ᵥ pd j (pd m ψ) x := by
  have he : (fun y => firstKind (spatialMetric ψ) y i k m) =ᶠ[𝓝 x]
      (fun y => pd m ψ y ⬝ᵥ pd i (pd k ψ) y) :=
    Filter.eventually_of_mem (hp.2.1.mem_nhds hx) fun _ hy => firstKind_pair hp hy i k m
  rw [partial_congr_at he]
  exact partial_pair (u := pd m ψ) (v := pd i (pd k ψ))
    (fun r => (pd_c2 hp hx m r).differentiableAt (by norm_num))
    (fun r => partial_diff_at (pd_c2 hp hx k r) i) j

/-- Differentiate the three scalar terms of a Christoffel symbol of the first kind. -/
theorem partial_half {u v w : V → ℝ} (hu : DifferentiableAt ℝ u x)
    (hv : DifferentiableAt ℝ v x) (hw : DifferentiableAt ℝ w x) (j : Fin 3) :
    partialDeriv (fun y => (u y + v y - w y) / 2) j x =
      (partialDeriv u j x + partialDeriv v j x - partialDeriv w j x) / 2 := by
  have hd := ((hu.hasFDerivAt.add hv.hasFDerivAt).sub hw.hasFDerivAt).mul_const (2 : ℝ)⁻¹
  simp only [div_eq_mul_inv, partialDeriv]
  change fderiv ℝ (fun y => (u + v - w) y * (2 : ℝ)⁻¹) x (Pi.single j 1) = _
  rw [hd.fderiv]
  exact mul_comm _ _

/-- The second-derivative part of (2.4) as a difference of differentiated symbols. -/
theorem curvature_split (hc : IsMetricOn D c) (hx : x ∈ D) (i j k m : Fin 3) :
    paperCurvature c x i j k m =
      (partialDeriv (fun y => firstKind c y i k m) j x -
       partialDeriv (fun y => firstKind c y j k m) i x) +
      ∑ r, ∑ s, (c x)⁻¹ r s * (firstKind c x j k r * firstKind c x i m s -
        firstKind c x j m r * firstKind c x i k s) := by
  have h a b := (hc.2.2 a b).contDiffAt (hc.1.mem_nhds hx)
  have hd a b d := partial_diff_at (h a b) d
  have comm a b := partial_partial_comm_at (h a b)
  unfold paperCurvature
  dsimp only
  congr 1
  unfold firstKind
  rw [partial_half (hd i m k) (hd k m i) (hd i k m),
      partial_half (hd j m k) (hd k m j) (hd j k m),
      comm k m i j, comm j m k i, comm j k m i]
  ring

/-- Contraction in the inverse Gram matrix recovers the Cartesian inner product. -/
theorem contract_gram (G : Mat) (hg : (rightCauchyGreen G).PosDef) (u v : V) :
    (∑ r, ∑ s, (rightCauchyGreen G)⁻¹ r s *
      ((G.transpose *ᵥ u) r * (G.transpose *ᵥ v) s)) = u ⬝ᵥ v := by
  have h : IsUnit G.det := by
    apply isUnit_iff_ne_zero.mpr
    intro hz
    apply hg.det_pos.ne'
    rw [rightCauchyGreen, Matrix.det_mul, hz, mul_zero]
  have ht : IsUnit G.transpose.det := by rwa [Matrix.det_transpose]
  have he : G * (rightCauchyGreen G)⁻¹ * G.transpose = 1 := by
    rw [rightCauchyGreen, Matrix.mul_inv_rev, Matrix.mul_nonsing_inv_cancel_left _ _ h,
      Matrix.nonsing_inv_mul _ ht]
  calc
    _ = (G.transpose *ᵥ u) ⬝ᵥ ((rightCauchyGreen G)⁻¹ *ᵥ (G.transpose *ᵥ v)) := by
      let a := G.transpose *ᵥ u
      let b := G.transpose *ᵥ v
      let M := (rightCauchyGreen G)⁻¹
      change (∑ r, ∑ s, M r s * (a r * b s)) = ∑ r, a r * ∑ s, M r s * b s
      apply Finset.sum_congr rfl
      intro r _
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
    _ = _ := by
      rw [dotProduct_comm, Matrix.dotProduct_transpose_mulVec, Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec, he, Matrix.one_mulVec]

theorem contract_symbols (hp : IsInverseChart U χ ψ) (hx : x ∈ χ '' U)
    (ha : (spatialMetric ψ x).PosDef) (i j k m : Fin 3) :
    (∑ r, ∑ s, (spatialMetric ψ x)⁻¹ r s *
      (firstKind (spatialMetric ψ) x i j r * firstKind (spatialMetric ψ) x k m s)) =
    pd i (pd j ψ) x ⬝ᵥ pd k (pd m ψ) x := by
  simp only [firstKind_pair hp hx]
  exact contract_gram (deformationGradient ψ x) ha _ _

theorem metric_flat (hχ : IsDeformationOn U χ) (hp : IsInverseChart U χ ψ) :
    IsFlatOn (χ '' U) (spatialMetric ψ) := by
  intro y hy i j k m
  have ha := metric_positive hχ hp hy
  rw [curvature_split (metric_regular hχ hp) hy, d_firstKind_pair hp hy,
    d_firstKind_pair hp hy, pd_comm (u := pd k ψ) (pd_c2 hp hy k) j i]
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [contract_symbols hp hy ha, contract_symbols hp hy ha,
    dotProduct_comm (pd i (pd k ψ) y) (pd j (pd m ψ) y)]
  ring

theorem metric_regular_flat (hχ : IsDeformationOn U χ) (hp : IsInverseChart U χ ψ) :
    IsMetricOn (χ '' U) (spatialMetric ψ) ∧ IsFlatOn (χ '' U) (spatialMetric ψ) := ⟨metric_regular hχ hp, metric_flat hχ hp⟩

end LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial
