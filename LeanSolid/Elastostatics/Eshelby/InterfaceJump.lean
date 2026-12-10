module

public import LeanSolid.Elastostatics.Eshelby.AngularTensor
import Mathlib.Tactic.Ring

/-! # Local strain and stress at an inclusion interface -/

@[expose] public section

namespace LeanSolid.Elastostatics.Eshelby

open LeanSolid.Math

/-- If the tangential derivatives agree, the exterior gradient can differ from
the interior gradient only by a rank-one term in the normal direction. -/
theorem gradient_eq_add_normal_of_tangential (Ginside Goutside : Tensor 3) (n : Vector 3)
    (hn : n ⬝ᵥ n = 1)
    (htan : ∀ w : Vector 3, n ⬝ᵥ w = 0 → Goutside.mulVec w = Ginside.mulVec w) :
    Goutside = Ginside + Matrix.vecMulVec ((Goutside - Ginside).mulVec n) n := by
  let D := Goutside - Ginside
  have he (w : Vector 3) : D.mulVec w = (n ⬝ᵥ w) • D.mulVec n := by
    let v := w - (n ⬝ᵥ w) • n
    have hv : n ⬝ᵥ v = 0 := by
      dsimp only [v]
      rw [dotProduct_sub, dotProduct_smul, hn, smul_eq_mul, mul_one, sub_self]
    have h := htan v hv
    have hz : D.mulVec v = 0 := by
      simp [D, Matrix.sub_mulVec, h]
    change D.mulVec (w - (n ⬝ᵥ w) • n) = 0 at hz
    rwa [Matrix.mulVec_sub, Matrix.mulVec_smul, sub_eq_zero] at hz
  have hD : D = Matrix.vecMulVec (D.mulVec n) n := by
    ext i j
    have h := congrFun (he (Pi.single j (1 : ℝ))) i
    simpa [Matrix.mulVec_single_one, dotProduct_single_one, Matrix.vecMulVec_apply,
      Pi.smul_apply, smul_eq_mul, mul_comm] using h
  rw [← hD, add_comm, sub_add_cancel]

/-- For a unit normal, the common traction and the interior displacement
gradient determine the exterior gradient when tangential derivatives agree. -/
theorem exteriorGradient_eq_of_interface (lam mu : ℝ) (Ginside Goutside : Tensor 3)
    (n t : Vector 3) (hn : n ⬝ᵥ n = 1) (hμ : mu ≠ 0) (hLong : lam + 2 * mu ≠ 0)
    (htan : ∀ w : Vector 3, n ⬝ᵥ w = 0 → Goutside.mulVec w = Ginside.mulVec w)
    (htraction : (LinearElasticity.stress lam mu (symPart Goutside)).mulVec n = t) :
    Goutside = Ginside + Matrix.vecMulVec
      ((inverseAcoustic lam mu n).mulVec
        (t - (LinearElasticity.stress lam mu (symPart Ginside)).mulVec n)) n := by
  let v := (Goutside - Ginside).mulVec n
  have hG : Goutside = Ginside + Matrix.vecMulVec v n :=
    gradient_eq_add_normal_of_tangential Ginside Goutside n hn htan
  rw [hG, symPart_add, LinearElasticity.stress_add, Matrix.add_mulVec,
    stress_symPart_mulVec_eq_acoustic] at htraction
  have hv : (acoustic lam mu n).mulVec v =
      t - (LinearElasticity.stress lam mu (symPart Ginside)).mulVec n := by
    rw [← htraction, add_comm, add_sub_cancel_right]
  have hInv : inverseAcoustic lam mu n * acoustic lam mu n = 1 :=
    (mul_eq_one_comm.mp (acoustic_mul_inverseAcoustic lam mu n hμ hLong (by simp [hn])))
  rw [← hv, Matrix.mulVec_mulVec, hInv, Matrix.one_mulVec]
  exact hG

/-- For a homogeneous matrix and inclusion, the strain jump is the
symmetrized normal gradient jump induced by minus the polarization traction. -/
theorem exteriorStrain_eq_of_eigenstrain_interface (lam mu : ℝ)
    (Ginside Goutside εstar : Tensor 3) (n : Vector 3)
    (hn : n ⬝ᵥ n = 1) (hμ : mu ≠ 0) (hLong : lam + 2 * mu ≠ 0)
    (htan : ∀ w : Vector 3, n ⬝ᵥ w = 0 → Goutside.mulVec w = Ginside.mulVec w)
    (htraction : (LinearElasticity.stress lam mu (symPart Goutside)).mulVec n =
      (LinearElasticity.stress lam mu (symPart Ginside - εstar)).mulVec n) :
    symPart Goutside = symPart Ginside + symPart (Matrix.vecMulVec
      (-((inverseAcoustic lam mu n).mulVec ((LinearElasticity.stress lam mu εstar).mulVec n))) n) := by
  have h := exteriorGradient_eq_of_interface lam mu Ginside Goutside n _ hn hμ hLong htan htraction
  have hs : LinearElasticity.stress lam mu (symPart Ginside - εstar) =
      LinearElasticity.stress lam mu (symPart Ginside) - LinearElasticity.stress lam mu εstar := by
    simp only [← LinearElasticity.stiffness_apply, map_sub]
  rw [hs, Matrix.sub_mulVec, sub_sub_cancel_left, Matrix.mulVec_neg] at h
  exact (congrArg symPart h).trans (symPart_add _ _)

end LeanSolid.Elastostatics.Eshelby
