module

public import LeanSolid.Constitutive.Hyperelasticity.Ericksen.Spatial.Reconstruction.Definitions
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing

@[expose] public section

noncomputable section
namespace LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial.Reconstruction

open LeanSolid.Math LeanSolid.ContinuumMechanics LeanSolid.RigidBody

variable {D : Set V} {c : V → Mat} {ψ φ : V → V}
variable {x : V} {A : Mat} {r : ℝ} {G : V → Mat}

open Filter
open scoped Topology Matrix ContDiff
open scoped Matrix.Norms.Operator
variable {H : V → Mat} {n : ℕ∞ω}

/-- The continuous linear functional that reads matrix entry `(i, j)`. -/
def entry (i j : Fin 3) : Mat →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun B : Mat => B i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

theorem matrix_smooth (h : ∀ i j, ContDiffAt ℝ n (fun y => G y i j) x) :
    ContDiffAt ℝ n G x := by
  have he : G = fun y => ∑ i, ∑ j, G y i j • (Matrix.single i j 1 : Mat) := by
    funext y
    simp only [Matrix.smul_single, smul_eq_mul, mul_one]
    exact Matrix.matrix_eq_sum_single (G y)
  rw [he]
  exact ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
    (h i j).smul contDiffAt_const

theorem mp_eq (hg : DifferentiableAt ℝ G x) (i : Fin 3) :
    matrixPartial G i x = fderiv ℝ G x (Pi.single i 1) := by
  ext k j
  change fderiv ℝ (entry k j ∘ G) x (Pi.single i 1) = _
  exact congrArg (fun L : V →L[ℝ] ℝ => L (Pi.single i 1))
    (((entry k j).hasFDerivAt.comp x hg.hasFDerivAt).fderiv)

theorem mp_mul (hg : DifferentiableAt ℝ G x) (hh : DifferentiableAt ℝ H x) (i : Fin 3) :
    matrixPartial (fun y => G y * H y) i x =
      G x * matrixPartial H i x + matrixPartial G i x * H x := by
  rw [mp_eq (G := fun y => G y * H y) (hg.mul hh), mp_eq hg, mp_eq hh]
  exact congrArg (fun L : V →L[ℝ] Mat => L (Pi.single i 1))
    (hg.hasFDerivAt.mul' hh.hasFDerivAt).fderiv

theorem mp_congr (he : G =ᶠ[𝓝 x] H) (i : Fin 3) :
    matrixPartial G i x = matrixPartial H i x := by
  ext a b
  exact partial_congr_at (f := fun y => G y a b) (g := fun y => H y a b)
    (he.mono fun _ e => congrArg (fun M : Mat => M a b) e) i

theorem metric_c2 (hc : IsMetricOn D c) (hx : x ∈ D) : ContDiffAt ℝ 2 c x :=
  matrix_smooth fun i j => (hc.2.2 i j).contDiffAt (hc.1.mem_nhds hx)

theorem inv_smooth (hg : ContDiffAt ℝ n G x) (hu : IsUnit (G x).det) :
    ContDiffAt ℝ n (fun y => (G y)⁻¹) x := by
  have h := (Matrix.isUnit_iff_isUnit_det _).mpr hu
  simp only [Matrix.nonsing_inv_eq_ringInverse]
  exact (contDiffAt_ringInverse (n := n) (𝕜 := ℝ) h.unit).comp x hg

/-- Matrix of first-kind symbols with derivative index i, row m for the lowered index and column
j. -/
def lower (c : V → Mat) (i : Fin 3) (y : V) : Mat :=
  Matrix.of fun m j => firstKind c y i j m

theorem lower_c1 (hc : IsMetricOn D c) (hx : x ∈ D) (i : Fin 3) :
    ContDiffAt ℝ 1 (lower c i) x := by
  have hd (a b j : Fin 3) :
      ContDiffAt ℝ 1 (partialDeriv (fun z => c z a b) j) x :=
    (((hc.2.2 a b).contDiffAt (hc.1.mem_nhds hx)).fderiv_right (by norm_num :
      (1 : ℕ∞ω) + 1 ≤ 2)).clm_apply contDiffAt_const
  apply matrix_smooth
  intro m j
  simp only [lower, Matrix.of_apply, firstKind, div_eq_mul_inv]
  exact (((hd i m j).add (hd j m i)).sub (hd i j m)).mul contDiffAt_const

theorem gamma_c1 (hc : IsMetricOn D c) (hx : x ∈ D) (i : Fin 3) :
    ContDiffAt ℝ 1 (christoffel c i) x := by
  have hi := inv_smooth (metric_c2 hc hx) (isUnit_iff_ne_zero.mpr (hc.2.1 x hx).det_pos.ne')
  exact (hi.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).mul (lower_c1 hc hx i)

theorem lower_eq (hc : IsMetricOn D c) (hx : x ∈ D) (i : Fin 3) :
    c x * christoffel c i x = lower c i x :=
  Matrix.mul_nonsing_inv_cancel_left (c x) (lower c i x) (isUnit_iff_ne_zero.mpr (hc.2.1 x hx).det_pos.ne')

theorem mp_symm (hc : IsMetricOn D c) (hx : x ∈ D) (i j k : Fin 3) :
    partialDeriv (fun y => c y i j) k x = partialDeriv (fun y => c y j i) k x := by
  apply partial_congr_at
  filter_upwards [hc.1.mem_nhds hx] with y hy
  exact congrArg (fun M : Mat => M j i) (pos_transpose (hc.2.1 y hy))

theorem gamma_symm (hc : IsMetricOn D c) (hx : x ∈ D) (i j k : Fin 3) :
    christoffel c i x k j = christoffel c j x k i := by
  simp only [christoffel, Matrix.of_apply, firstKind]
  apply Finset.sum_congr rfl
  intro m _
  rw [mp_symm hc hx i j m, add_comm]

theorem compatibility (hc : IsMetricOn D c) (hx : x ∈ D) (i : Fin 3) :
    matrixPartial c i x = (lower c i x).transpose + lower c i x := by
  ext a b
  simp only [matrixPartial, Matrix.of_apply, Matrix.add_apply, Matrix.transpose_apply, lower, firstKind]
  rw [mp_symm hc hx b a i]
  ring

theorem lower_partial (hc : IsMetricOn D c) (hx : x ∈ D) (i j : Fin 3) :
    matrixPartial (lower c j) i x =
      c x * matrixPartial (christoffel c j) i x +
      ((lower c i x).transpose + lower c i x) * christoffel c j x := by
  have he : lower c j =ᶠ[𝓝 x] (fun y => c y * christoffel c j y) :=
    eventually_of_mem (hc.1.mem_nhds hx) fun y hy => (lower_eq hc hy j).symm
  rw [mp_congr he, mp_mul ((metric_c2 hc hx).differentiableAt (by norm_num))
    ((gamma_c1 hc hx j).differentiableAt one_ne_zero), compatibility hc hx]

theorem lowered_curvature (hc : IsMetricOn D c) (hx : x ∈ D) (i j : Fin 3) :
    c x * connectionCurvature c i j x =
      matrixPartial (lower c j) i x - matrixPartial (lower c i) j x -
      (lower c i x).transpose * christoffel c j x +
      (lower c j x).transpose * christoffel c i x := by
  rw [lower_partial hc hx, lower_partial hc hx, connectionCurvature, ← lower_eq hc hx i,
    ← lower_eq hc hx j]
  noncomm_ring

theorem symbol_product (i j k m : Fin 3) (c : V → Mat) (x : V) :
    ((lower c i x).transpose * christoffel c j x) m k =
      ∑ r, ∑ s, (c x)⁻¹ r s * (firstKind c x i m r * firstKind c x j k s) := by
  simp only [Matrix.mul_apply, lower, Matrix.transpose_apply, christoffel, Matrix.of_apply,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem symbol_swap (hc : IsMetricOn D c) (hx : x ∈ D) (i j k m : Fin 3) :
    ((lower c i x).transpose * christoffel c j x) m k =
      ((lower c j x).transpose * christoffel c i x) k m := by
  rw [symbol_product, symbol_product, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  have he := congrArg (fun M : Mat => M a b) (pos_transpose (hc.2.1 x hx).inv)
  change (c x)⁻¹ b a = (c x)⁻¹ a b at he
  rw [he, mul_comm (firstKind _ _ _ _ _)]

theorem paperCurvature_eq (hc : IsMetricOn D c) (hx : x ∈ D)
    (i j k m : Fin 3) :
    paperCurvature c x i j k m = -((c x * connectionCurvature c i j x) m k) := by
  rw [curvature_split hc hx, lowered_curvature hc hx, Matrix.add_apply, Matrix.sub_apply,
    symbol_swap hc hx i j k m]
  rw [symbol_product, symbol_product]
  simp only [Matrix.sub_apply, matrixPartial, Matrix.of_apply, lower, mul_sub, Finset.sum_sub_distrib]
  ring

theorem flat_iff_connection (hc : IsMetricOn D c) :
    IsFlatOn D c ↔ ∀ y ∈ D, ∀ i j, connectionCurvature c i j y = 0 := by
  constructor
  · intro hf y hy i j
    have hz : c y * connectionCurvature c i j y = 0 := by
      ext m k
      simpa only [paperCurvature_eq hc hy, neg_eq_zero, Matrix.zero_apply] using hf y hy i j k m
    have hu := isUnit_iff_ne_zero.mpr (hc.2.1 y hy).det_pos.ne'
    rw [← Matrix.nonsing_inv_mul_cancel_left (c y) (connectionCurvature c i j y) hu, hz, mul_zero]
  · intro hf y hy i j k m
    rw [paperCurvature_eq hc hy, hf y hy i j, mul_zero, Matrix.zero_apply, neg_zero]

end LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial.Reconstruction
