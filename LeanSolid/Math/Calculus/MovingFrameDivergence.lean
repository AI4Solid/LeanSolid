module

public import LeanSolid.Math.Calculus.FrameDivergence
public import LeanSolid.Math.Calculus.TensorPath

/-! # Stress divergence from moving-frame components

A frame matrix has its basis vectors in its columns. If `S` is the stress
matrix in that orthonormal frame, its Cartesian matrix is `Q * S * Qᵀ`.
-/

public section

namespace LeanSolid.Math

open Filter
open scoped Topology

variable {n : ℕ}

/-- The derivative of the Cartesian reconstruction contains one stress-component
term and one term for each of the two moving basis indices. -/
theorem HasTensorDerivAt.frameConjugation {Q S : ℝ → Tensor n}
    {Q' S' : Tensor n} {t : ℝ}
    (hQ : HasTensorDerivAt Q Q' t) (hS : HasTensorDerivAt S S' t) :
    HasTensorDerivAt (fun s => Q s * S s * (Q s).transpose)
      (Q' * S t * (Q t).transpose + Q t * S' * (Q t).transpose +
        Q t * S t * Q'.transpose) t := by
  simpa only [Matrix.add_mul] using (hQ.mul hS).mul hQ.transpose

/-- Express the reconstructed derivative back in the moving basis. The two basis
terms act on opposite sides and the input-side matrix is transposed. -/
theorem frameConjugation_rate_components (Q S dQ dS : Tensor n)
    (hQ : Q.transpose * Q = 1) :
    Q.transpose * (dQ * S * Q.transpose + Q * dS * Q.transpose + Q * S * dQ.transpose) * Q =
      (Q.transpose * dQ) * S + dS + S * (Q.transpose * dQ).transpose := by
  calc
    _ = (Q.transpose * dQ) * S * (Q.transpose * Q) +
          (Q.transpose * Q) * dS * (Q.transpose * Q) +
          (Q.transpose * Q) * S * (dQ.transpose * Q) := by
        simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
    _ = _ := by simp [hQ, Matrix.transpose_mul]

/-- The frame rate in frame coordinates is skew when the frame stays orthonormal. -/
theorem frameRate_add_transpose_eq_zero {Q : ℝ → Tensor n} {dQ : Tensor n} {t : ℝ}
    (hQ : HasTensorDerivAt Q dQ t)
    (hOrth : ∀ᶠ s in 𝓝 t, (Q s).transpose * Q s = 1) :
    (Q t).transpose * dQ + ((Q t).transpose * dQ).transpose = 0 := by
  have hZero : HasTensorDerivAt (fun s => (Q s).transpose * Q s) 0 t := by
    intro i j
    exact (hasTensorDerivAt_const 1 t i j).congr_of_eventuallyEq
      (hOrth.mono fun s hs => congrArg (fun M : Tensor n => M i j) hs)
  have h := (hQ.transpose.mul hQ).unique hZero
  simpa [Matrix.transpose_mul, add_comm] using h

/-- Divergence from stress components in a moving orthonormal frame along
coordinate curves. The vectors `e` give the unit tangent directions, and the
scale converts parameter derivatives to physical directional derivatives.
The reconstruction need only hold near the point on each curve. -/
theorem tensorDivergence_eq_movingFrame_curves
    (A : Vector n → Tensor n) (x : Vector n) (e : Fin n → Vector n)
    (he : ∀ j, Pi.single j (1 : ℝ) = ∑ l, e l j • e l) (i : Fin n)
    (curve : Fin n → ℝ → Vector n) (param scale : Fin n → ℝ)
    (Q S : Fin n → ℝ → Tensor n) (dQ dS : Fin n → Tensor n)
    (hpoint : ∀ l, curve l (param l) = x) (hscale : ∀ l, scale l ≠ 0)
    (hcurve : ∀ l, HasDerivAt (curve l) (scale l • e l) (param l))
    (hA : ∀ j, DifferentiableAt ℝ (fun y => A y i j) x)
    (hQ : ∀ l, HasTensorDerivAt (Q l) (dQ l) (param l))
    (hS : ∀ l, HasTensorDerivAt (S l) (dS l) (param l))
    (hRep : ∀ l, (fun t => A (curve l t)) =ᶠ[𝓝 (param l)]
      (fun t => Q l t * S l t * (Q l t).transpose)) :
    tensorDivergence A x i =
      ∑ l, ((dQ l * S l (param l) * (Q l (param l)).transpose +
        Q l (param l) * dS l * (Q l (param l)).transpose +
        Q l (param l) * S l (param l) * (dQ l).transpose).mulVec (e l) i) / scale l := by
  rw [tensorDivergence_eq_frame_curves A x e he i curve param scale hpoint hscale hcurve hA]
  apply Finset.sum_congr rfl
  intro l _
  have hj (j : Fin n) := (((hQ l).frameConjugation (hS l) i j).congr_of_eventuallyEq
    ((hRep l).mono fun t ht => congrArg (fun M : Tensor n => M i j) ht)).deriv
  simp_rw [hj, div_mul_eq_mul_div]
  rw [← Finset.sum_div]
  rfl

/-- Components of divergence in the frame at the point. The column of each
corrected derivative is selected by the tangent direction of its coordinate curve. -/
theorem movingFrame_divergence_components
    (A : Vector n → Tensor n) (x : Vector n) (Q₀ : Tensor n)
    (e : Fin n → Vector n) (he : ∀ j, Pi.single j (1 : ℝ) = ∑ l, e l j • e l)
    (curve : Fin n → ℝ → Vector n) (param scale : Fin n → ℝ)
    (Q S : Fin n → ℝ → Tensor n) (dQ dS : Fin n → Tensor n)
    (hpoint : ∀ l, curve l (param l) = x) (hscale : ∀ l, scale l ≠ 0)
    (hcurve : ∀ l, HasDerivAt (curve l) (scale l • e l) (param l))
    (hA : ∀ i j, DifferentiableAt ℝ (fun y => A y i j) x)
    (hQ : ∀ l, HasTensorDerivAt (Q l) (dQ l) (param l))
    (hS : ∀ l, HasTensorDerivAt (S l) (dS l) (param l))
    (hRep : ∀ l, (fun t => A (curve l t)) =ᶠ[𝓝 (param l)]
      (fun t => Q l t * S l t * (Q l t).transpose))
    (hBase : ∀ l, Q l (param l) = Q₀) (hOrth : Q₀.transpose * Q₀ = 1)
    (hCol : ∀ l, e l = Q₀.mulVec (Pi.single l 1)) :
    let K := fun l => Q₀.transpose * dQ l
    Q₀.transpose.mulVec (tensorDivergence A x) =
      ∑ l, (scale l)⁻¹ • ((K l * S l (param l) + dS l + S l (param l) * (K l).transpose).mulVec
        (Pi.single l 1)) := by
  dsimp only
  let R := fun l => dQ l * S l (param l) * Q₀.transpose +
    Q₀ * dS l * Q₀.transpose + Q₀ * S l (param l) * (dQ l).transpose
  have hDiv : tensorDivergence A x = ∑ l, (scale l)⁻¹ • (R l).mulVec (e l) := by
    funext i
    rw [tensorDivergence_eq_movingFrame_curves A x e he i curve param scale Q S dQ dS
      hpoint hscale hcurve (hA i) hQ hS hRep]
    simp [R, hBase, div_eq_mul_inv, mul_comm]
  rw [hDiv, ← Matrix.mulVecLin_apply, map_sum]
  apply Finset.sum_congr rfl
  intro l _
  have hRate := frameConjugation_rate_components Q₀ (S l (param l)) (dQ l) (dS l) hOrth
  change Q₀.transpose * R l * Q₀ = _ at hRate
  rw [Matrix.mulVecLin_apply, Matrix.mulVec_smul, hCol, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, hRate]

end LeanSolid.Math
