module

public import LeanSolid.ContinuumMechanics.Definitions
public import LeanSolid.Math.BasedComponents

/-! # Deformation measures in specified bases

At a material point the deformation gradient maps reference tangent vectors to
current tangent vectors. The two spaces carry their own inner products.
-/

public section

namespace LeanSolid.ContinuumMechanics

open LeanSolid.Math

variable {n : ℕ}
variable {Ref Cur : Type*} [NormedAddCommGroup Ref] [InnerProductSpace ℝ Ref]
  [NormedAddCommGroup Cur] [InnerProductSpace ℝ Cur]
  [FiniteDimensional ℝ Ref] [FiniteDimensional ℝ Cur]

/-- The material map `F* ∘ F` has the legacy right Cauchy–Green components in
orthonormal reference and current bases. -/
theorem rightCauchyGreen_components (ref : OrthonormalBasis (Fin n) ℝ Ref)
    (cur : OrthonormalBasis (Fin n) ℝ Cur) (F : Ref →ₗ[ℝ] Cur) :
    (BasedMatrix.ofLinearMap ref.toBasis ref.toBasis
        ((LinearMap.adjoint F).comp F)).components =
      rightCauchyGreen (BasedMatrix.ofLinearMap ref.toBasis cur.toBasis F).components := by
  rw [BasedMatrix.ofLinearMap_comp (b := cur.toBasis)]
  change (BasedMatrix.ofLinearMap cur.toBasis ref.toBasis
      (LinearMap.adjoint F)).components * _ = _
  rw [BasedMatrix.adjoint_components]
  rfl

/-- The spatial map `F ∘ F*` has the legacy left Cauchy–Green components in
orthonormal reference and current bases. -/
theorem leftCauchyGreen_components (ref : OrthonormalBasis (Fin n) ℝ Ref)
    (cur : OrthonormalBasis (Fin n) ℝ Cur) (F : Ref →ₗ[ℝ] Cur) :
    (BasedMatrix.ofLinearMap cur.toBasis cur.toBasis
        (F.comp (LinearMap.adjoint F))).components =
      leftCauchyGreen (BasedMatrix.ofLinearMap ref.toBasis cur.toBasis F).components := by
  rw [BasedMatrix.ofLinearMap_comp (b := ref.toBasis)]
  change _ * (BasedMatrix.ofLinearMap cur.toBasis ref.toBasis
      (LinearMap.adjoint F)).components = _
  rw [BasedMatrix.adjoint_components]
  rfl

end LeanSolid.ContinuumMechanics
