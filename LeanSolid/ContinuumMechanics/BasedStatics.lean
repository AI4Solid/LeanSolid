module

public import LeanSolid.ContinuumMechanics.Statics
public import LeanSolid.Math.BasedComponents

/-! # Traction and stress conversion in specified bases -/

public section

namespace LeanSolid.ContinuumMechanics

open LeanSolid.Math Module

variable {n : ℕ} {Ref Cur : Type*}
  [AddCommGroup Ref] [Module ℝ Ref] [AddCommGroup Cur] [Module ℝ Cur]

/-- Cauchy stress acts on a current normal and gives a spatial force per unit current area. -/
theorem spatialTraction_components (cur : Basis (Fin n) ℝ Cur)
    (σ : Cur →ₗ[ℝ] Cur) (normal : Cur) :
    (BasedVector.ofVector cur (σ normal)).components =
      spatialTraction (BasedMatrix.ofLinearMap cur cur σ).components
        (BasedVector.ofVector cur normal).components :=
  (congrArg BasedVector.components (BasedMatrix.ofLinearMap_apply (a := cur) (b := cur) σ normal)).symm

/-- First Piola stress acts on a reference normal and gives a spatial force per unit reference area. -/
theorem nominalTraction_components (ref : Basis (Fin n) ℝ Ref) (cur : Basis (Fin n) ℝ Cur)
    (P : Ref →ₗ[ℝ] Cur) (normal : Ref) :
    (BasedVector.ofVector cur (P normal)).components =
      nominalTraction (BasedMatrix.ofLinearMap ref cur P).components
        (BasedVector.ofVector ref normal).components :=
  (congrArg BasedVector.components (BasedMatrix.ofLinearMap_apply (a := ref) (b := cur) P normal)).symm

/-- Convert first Piola stress to Cauchy stress as a map on the current space.
The caller supplies the signed volume ratio `J` of the deformation; a physical
orientation-preserving placement has `0 < J`. -/
noncomputable def cauchyFromPiolaMap {E H : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (J : ℝ) (F P : E →ₗ[ℝ] H) : H →ₗ[ℝ] H :=
  J⁻¹ • P.comp F.adjoint

/-- In orthonormal reference and current bases, the abstract conversion reduces to
the Cartesian formula when `J` equals the determinant in those bases. For a
physical volume ratio the two bases must respect their respective orientations. -/
theorem cauchyFromPiolaMap_components {E H : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (ref : OrthonormalBasis (Fin n) ℝ E) (cur : OrthonormalBasis (Fin n) ℝ H)
    (J : ℝ) (F P : E →ₗ[ℝ] H)
    (hJ : J = jacobian (BasedMatrix.ofLinearMap ref.toBasis cur.toBasis F).components) :
    (BasedMatrix.ofLinearMap cur.toBasis cur.toBasis (cauchyFromPiolaMap J F P)).components =
      cauchyFromPiola (BasedMatrix.ofLinearMap ref.toBasis cur.toBasis F).components
        (BasedMatrix.ofLinearMap ref.toBasis cur.toBasis P).components := by
  change LinearMap.toMatrix cur.toBasis cur.toBasis (J⁻¹ • P.comp F.adjoint) = _
  rw [map_smul, LinearMap.toMatrix_comp cur.toBasis ref.toBasis cur.toBasis]
  change J⁻¹ • ((BasedMatrix.ofLinearMap ref.toBasis cur.toBasis P).components *
    (BasedMatrix.ofLinearMap cur.toBasis ref.toBasis F.adjoint).components) = _
  rw [BasedMatrix.adjoint_components, hJ]
  rfl

end LeanSolid.ContinuumMechanics
