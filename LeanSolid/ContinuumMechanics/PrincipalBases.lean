module

public import LeanSolid.ContinuumMechanics.BasedKinematics
public import Mathlib.Analysis.InnerProductSpace.Spectrum

/-! # Material and spatial principal bases -/

@[expose] public section

namespace LeanSolid.ContinuumMechanics

variable {n : ℕ} {Ref Cur : Type*}
  [NormedAddCommGroup Ref] [InnerProductSpace ℝ Ref] [FiniteDimensional ℝ Ref]
  [NormedAddCommGroup Cur] [InnerProductSpace ℝ Cur] [FiniteDimensional ℝ Cur]

/-- The right Cauchy–Green operator is symmetric in the material inner product. -/
theorem rightCauchyGreen_isSymmetric (F : Ref →ₗ[ℝ] Cur) :
    (F.adjoint.comp F).IsSymmetric :=
  (LinearMap.eq_adjoint_iff _ _).mp (by simp)

/-- The left Cauchy–Green operator is symmetric in the spatial inner product. -/
theorem leftCauchyGreen_isSymmetric (F : Ref →ₗ[ℝ] Cur) :
    (F.comp F.adjoint).IsSymmetric :=
  (LinearMap.eq_adjoint_iff _ _).mp (by simp)

/-- A chosen orthonormal eigenbasis of the right Cauchy–Green operator in the reference
space. Within a repeated eigenspace the choice of basis need not be unique. -/
noncomputable def rightPrincipalBasis (F : Ref →ₗ[ℝ] Cur)
    (hRef : Module.finrank ℝ Ref = n) : OrthonormalBasis (Fin n) ℝ Ref :=
  (rightCauchyGreen_isSymmetric F).eigenvectorBasis hRef

/-- A chosen orthonormal eigenbasis of the left Cauchy–Green operator in the current
space. Its eigenvectors are chosen independently of the reference basis. -/
noncomputable def leftPrincipalBasis (F : Ref →ₗ[ℝ] Cur)
    (hCur : Module.finrank ℝ Cur = n) : OrthonormalBasis (Fin n) ℝ Cur :=
  (leftCauchyGreen_isSymmetric F).eigenvectorBasis hCur

theorem rightPrincipalBasis_apply (F : Ref →ₗ[ℝ] Cur)
    (hRef : Module.finrank ℝ Ref = n) (i : Fin n) :
    F.adjoint (F (rightPrincipalBasis F hRef i)) =
      (rightCauchyGreen_isSymmetric F).eigenvalues hRef i • rightPrincipalBasis F hRef i :=
  (rightCauchyGreen_isSymmetric F).apply_eigenvectorBasis hRef i

theorem leftPrincipalBasis_apply (F : Ref →ₗ[ℝ] Cur)
    (hCur : Module.finrank ℝ Cur = n) (i : Fin n) :
    F (F.adjoint (leftPrincipalBasis F hCur i)) =
      (leftCauchyGreen_isSymmetric F).eigenvalues hCur i • leftPrincipalBasis F hCur i :=
  (leftCauchyGreen_isSymmetric F).apply_eigenvectorBasis hCur i

/-- Right Cauchy–Green is diagonal when both matrix indices use its material principal basis. -/
theorem rightCauchyGreen_in_principalBasis (F : Ref →ₗ[ℝ] Cur)
    (hRef : Module.finrank ℝ Ref = n) :
    let basis := (rightPrincipalBasis F hRef).toBasis
    (Math.BasedMatrix.ofLinearMap basis basis (F.adjoint.comp F)).components =
      Matrix.diagonal ((rightCauchyGreen_isSymmetric F).eigenvalues hRef) :=
  (rightCauchyGreen_isSymmetric F).toMatrix_eigenvectorBasis hRef

/-- Left Cauchy–Green is diagonal when both matrix indices use its spatial principal basis. -/
theorem leftCauchyGreen_in_principalBasis (F : Ref →ₗ[ℝ] Cur)
    (hCur : Module.finrank ℝ Cur = n) :
    let basis := (leftPrincipalBasis F hCur).toBasis
    (Math.BasedMatrix.ofLinearMap basis basis (F.comp F.adjoint)).components =
      Matrix.diagonal ((leftCauchyGreen_isSymmetric F).eigenvalues hCur) :=
  (leftCauchyGreen_isSymmetric F).toMatrix_eigenvectorBasis hCur

/-- The image of a material eigenvector under an injective deformation gradient is
a nonzero spatial eigenvector with the same eigenvalue. -/
theorem map_rightPrincipalDirection (F : Ref →ₗ[ℝ] Cur) (hF : Function.Injective F)
    {v : Ref} (hv : v ≠ 0) {eigenvalue : ℝ} (h : F.adjoint (F v) = eigenvalue • v) :
    F v ≠ 0 ∧ F (F.adjoint (F v)) = eigenvalue • F v := by
  refine ⟨fun hz => hv (hF (hz.trans F.map_zero.symm)), ?_⟩
  rw [h, map_smul]

end LeanSolid.ContinuumMechanics
