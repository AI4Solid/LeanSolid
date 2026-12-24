module

public import LeanSolid.Constitutive.Hyperelasticity.Ericksen.Spatial.Classification.Contraction
public import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Ericksen’s inverse square root and the component form of the contracted curvature. -/

@[expose] public section

noncomputable section
namespace LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial.Classification

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator

/-- The positive square root `B = c^(-1/2)` used after equation (3.6), taken pointwise as the
square root of the inverse metric. -/
def inverseMetricSqrt (a : Mat) : Mat :=
  CFC.sqrt a⁻¹

/-- The canonical square root squares to the inverse metric. -/
theorem inverseMetricSqrt_mul_self {a : Mat} (ha : a.PosDef) :
    inverseMetricSqrt a * inverseMetricSqrt a = a⁻¹ := by
  exact CFC.sqrt_mul_sqrt_self _ ha.inv.posSemidef.nonneg

theorem inverseMetricSqrt_posDef {a : Mat} (ha : a.PosDef) :
    (inverseMetricSqrt a).PosDef := by
  have hB : (inverseMetricSqrt a).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg a⁻¹)
  apply hB.posDef_iff_det_ne_zero.mpr
  intro hz
  have hdet := congrArg Matrix.det (inverseMetricSqrt_mul_self ha)
  rw [Matrix.det_mul, hz, zero_mul] at hdet
  exact ha.inv.det_pos.ne' hdet.symm

theorem inverseMetricSqrt_transpose {a : Mat} (ha : a.PosDef) :
    (inverseMetricSqrt a).transpose = inverseMetricSqrt a := by
  simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
    (inverseMetricSqrt_posDef ha).isHermitian

/-- The same orthogonal eigenbasis diagonalizes the inverse metric and its positive square root. -/
theorem inverseMetricSqrt_spectral {a : Mat} (ha : a.PosDef) :
    let h := ha.inv.isHermitian
    let Q : Mat := h.eigenvectorUnitary
    inverseMetricSqrt a =
      Q * Matrix.diagonal (fun k => Real.sqrt (h.eigenvalues k)) * Q.transpose := by
  change CFC.sqrt a⁻¹ = _
  have hsqrt : (fun x : ℝ => (NNReal.sqrt x.toNNReal : ℝ)) = Real.sqrt := by
    funext x
    rw [Real.sqrt]
  rw [CFC.sqrt_eq_cfc, cfc_nnreal_eq_real _ _ ha.inv.posSemidef.nonneg, hsqrt,
    ha.inv.isHermitian.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  simp only [Function.comp_def, RCLike.ofReal_real_eq_id, id_eq, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial]

theorem inverseMetricSqrt_isUnit {a : Mat} (ha : a.PosDef) :
    IsUnit (inverseMetricSqrt a) := by
  exact (inverseMetricSqrt_posDef ha).isUnit

/-- Write the inverse metric as a contracted product of two square root factors. -/
theorem inverse_apply_eq_sum_sqrt_products {a : Mat} (ha : a.PosDef) (r s : Fin 3) :
    a⁻¹ r s = ∑ k : Fin 3, inverseMetricSqrt a r k * inverseMetricSqrt a s k := by
  calc
    a⁻¹ r s = (inverseMetricSqrt a * (inverseMetricSqrt a).transpose) r s := by
      rw [inverseMetricSqrt_transpose ha, inverseMetricSqrt_mul_self ha]
    _ = _ := by simp only [Matrix.mul_apply, Matrix.transpose_apply]

/-- Expand the quadratic form in the original Cartesian coordinates. -/
theorem inverse_quadratic_eq_sum_sqrt_squares {a : Mat} (ha : a.PosDef) (u : V) :
    u ⬝ᵥ (a⁻¹ *ᵥ u) =
      ∑ k : Fin 3, (∑ r : Fin 3, u r * inverseMetricSqrt a r k) ^ 2 := by
  let term (r s k : Fin 3) : ℝ :=
    (u r * inverseMetricSqrt a r k) * (u s * inverseMetricSqrt a s k)
  rw [← inverse_pair a u u]
  simp_rw [inverse_apply_eq_sum_sqrt_products ha, Finset.sum_mul]
  calc
    _ = ∑ r : Fin 3, ∑ s : Fin 3, ∑ k : Fin 3, term r s k := by
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ =>
        Finset.sum_congr rfl fun k _ => ?_
      dsimp only [term]
      ac_rfl
    _ = ∑ r : Fin 3, ∑ k : Fin 3, ∑ s : Fin 3, term r s k :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ k : Fin 3, ∑ r : Fin 3, ∑ s : Fin 3, term r s k := Finset.sum_comm
    _ = _ := by simp only [pow_two, Finset.sum_mul_sum, term]

theorem contracted_curvature_eq_neg_sum_sqrt_squares {D : Set V} {c : V → Mat} {x : V}
    (h : IsAdmissibleOn D c) (hx : x ∈ D) :
    (∑ i : Fin 3, ∑ j : Fin 3, paperCurvature c x i j j i) =
      -(∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
        (∑ r : Fin 3, firstKind c x i j r * inverseMetricSqrt (c x) r k) ^ 2) := by
  rw [contracted_curvature h hx]
  simp_rw [inverse_quadratic_eq_sum_sqrt_squares (h.1.2.1 x hx)]

theorem firstKind_sqrt_component_zero {D : Set V} {c : V → Mat} {x : V}
    (h : IsAdmissibleOn D c) (hx : x ∈ D) (i j k : Fin 3) :
    (∑ r : Fin 3, firstKind c x i j r * inverseMetricSqrt (c x) r k) = 0 := by
  let b (i j k : Fin 3) : ℝ :=
    ∑ r : Fin 3, firstKind c x i j r * inverseMetricSqrt (c x) r k
  have hsum : (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, b i j k ^ 2) = 0 := by
    apply neg_eq_zero.mp
    simpa only [h.2.1 x hx, Finset.sum_const_zero] using
      (contracted_curvature_eq_neg_sum_sqrt_squares h hx).symm
  have hi : (∑ j : Fin 3, ∑ k : Fin 3, b i j k ^ 2) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun l _ =>
      Finset.sum_nonneg fun m _ => Finset.sum_nonneg fun n _ => sq_nonneg (b l m n))).mp
      hsum i (Finset.mem_univ _)
  have hij : (∑ k : Fin 3, b i j k ^ 2) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun l _ =>
      Finset.sum_nonneg fun m _ => sq_nonneg (b i l m))).mp hi j (Finset.mem_univ _)
  exact sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg (fun l _ => sq_nonneg (b i j l))).mp hij k (Finset.mem_univ _))

/-- Recover vanishing of the first-kind symbols by cancelling the inverse metric square root. -/
theorem firstKind_zero_via_inverseMetricSqrt {D : Set V} {c : V → Mat} {x : V}
    (h : IsAdmissibleOn D c) (hx : x ∈ D) (i j k : Fin 3) :
    firstKind c x i j k = 0 := by
  let B := inverseMetricSqrt (c x)
  have hzero : firstKind c x i j ᵥ* B = (0 : V) ᵥ* B := by
    rw [Matrix.zero_vecMul]
    funext l
    exact firstKind_sqrt_component_zero h hx i j l
  have hinj := Matrix.vecMul_injective_iff_isUnit.mpr
    (inverseMetricSqrt_isUnit (h.1.2.1 x hx))
  exact congrFun (hinj hzero) k

theorem inverseMetricSqrt_diagonal_example :
    inverseMetricSqrt (Matrix.diagonal (![4, 1, 1] : V)) =
      Matrix.diagonal (![1 / 2, 1, 1] : V) := by
  let d : V := ![4, 1, 1]
  let e : V := ![1 / 2, 1, 1]
  have hd : (Matrix.diagonal d).PosDef := by
    apply Matrix.posDef_diagonal_iff.mpr
    intro i
    fin_cases i <;> norm_num [d]
  have he : (Matrix.diagonal e).PosDef := by
    apply Matrix.posDef_diagonal_iff.mpr
    intro i
    fin_cases i <;> norm_num [e]
  have hunit : IsUnit d := Matrix.isUnit_diagonal.mp hd.isUnit
  have hinv (i : Fin 3) : (Ring.inverse d) i = (d i)⁻¹ :=
    (hunit.map_ringInverse (Pi.evalRingHom (fun _ : Fin 3 => ℝ) i)).trans (Ring.inverse_eq_inv _)
  change CFC.sqrt (Matrix.diagonal d)⁻¹ = Matrix.diagonal e
  apply (CFC.sqrt_eq_iff _ _ hd.inv.posSemidef.nonneg he.posSemidef.nonneg).mpr
  rw [Matrix.diagonal_mul_diagonal, Matrix.inv_diagonal]
  apply congrArg Matrix.diagonal
  funext i
  change e i * e i = (Ring.inverse d) i
  rw [hinv i]
  fin_cases i <;> norm_num [d, e]

end LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial.Classification
end
