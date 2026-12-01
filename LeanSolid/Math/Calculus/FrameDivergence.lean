module

public import LeanSolid.Math.Calculus.Definitions
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! # Tensor divergence in a resolved frame -/

public section

namespace LeanSolid.Math

variable {n k : ℕ}

open scoped RealInnerProductSpace

/-- An orthonormal frame resolves each Cartesian unit vector into frame vectors. -/
theorem cartesianUnit_eq_sum_orthonormalBasis
    (e : OrthonormalBasis (Fin k) ℝ (EuclideanSpace ℝ (Fin n))) (j : Fin n) :
    (Pi.single j (1 : ℝ) : Vector n) =
      ∑ l, (e l) j • (WithLp.ofLp (e l)) := by
  have h := congrArg WithLp.ofLp (e.sum_repr' (EuclideanSpace.single j 1))
  simpa [EuclideanSpace.inner_single_right] using h.symm

/-- Resolve the contracted index of Cartesian divergence along any frame with
the given unit-vector resolution. Derivatives act on the Cartesian field. -/
theorem tensorDivergence_eq_frame
    (A : Vector n → Tensor n) (x : Vector n) (e : Fin k → Vector n)
    (he : ∀ j, Pi.single j (1 : ℝ) = ∑ l, e l j • e l) (i : Fin n) :
    tensorDivergence A x i =
      ∑ l, ∑ j, fderiv ℝ (fun y => A y i j) x (e l) * e l j := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  change fderiv ℝ (fun y => A y i j) x (Pi.single j 1) = _
  rw [he j, map_sum]
  simp [mul_comm]

/-- Evaluate the directional derivatives along curves tangent to scaled frame
vectors. Each curve passes through the same point at its specified parameter. -/
theorem tensorDivergence_eq_frame_curves
    (A : Vector n → Tensor n) (x : Vector n) (e : Fin k → Vector n)
    (he : ∀ j, Pi.single j (1 : ℝ) = ∑ l, e l j • e l) (i : Fin n)
    (curve : Fin k → ℝ → Vector n) (atParam scale : Fin k → ℝ)
    (hpoint : ∀ l, curve l (atParam l) = x) (hscale : ∀ l, scale l ≠ 0)
    (hcurve : ∀ l, HasDerivAt (curve l) (scale l • e l) (atParam l))
    (hA : ∀ j, DifferentiableAt ℝ (fun y => A y i j) x) :
    tensorDivergence A x i =
      ∑ l, ∑ j, (deriv (fun t => A (curve l t) i j) (atParam l) / scale l) * e l j := by
  rw [tensorDivergence_eq_frame A x e he i]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  have hOuter : DifferentiableAt ℝ (fun y => A y i j) (curve l (atParam l)) := by
    rw [hpoint l]
    exact hA j
  have h := (hOuter.hasFDerivAt.comp_hasDerivAt (atParam l) (hcurve l)).deriv
  apply (eq_div_iff (hscale l)).2
  simpa [Function.comp_def, hpoint l, smul_eq_mul, mul_comm] using h.symm

end LeanSolid.Math
