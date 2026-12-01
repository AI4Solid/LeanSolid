module

public import LeanSolid.ContinuumMechanics.Statics
public import LeanSolid.Math.BasedComponents

/-! # Traction and stress conversion in specified bases -/

public section

namespace LeanSolid.ContinuumMechanics

open LeanSolid.Math Module

variable {n : ℕ} {Ref Cur : Type*}
  [AddCommGroup Ref] [Module ℝ Ref] [AddCommGroup Cur] [Module ℝ Cur]

/-- Current traction in the same basis as both indices of the Cauchy stress. -/
noncomputable def spatialTractionBased {cur : Basis (Fin n) ℝ Cur}
    (σ : BasedMatrix cur cur) (normal : BasedVector cur) : BasedVector cur :=
  σ.apply normal

/-- Evaluate current traction on component arrays in their shared basis. -/
theorem spatialTractionBased_components {cur : Basis (Fin n) ℝ Cur}
    (σ : BasedMatrix cur cur) (normal : BasedVector cur) :
    (spatialTractionBased σ normal).components =
      spatialTraction σ.components normal.components := by rfl

/-- Nominal traction in the current basis, from a normal in the Piola input basis. -/
noncomputable def nominalTractionBased {ref : Basis (Fin n) ℝ Ref}
    {cur : Basis (Fin n) ℝ Cur} (P : BasedMatrix ref cur) (normal : BasedVector ref) :
    BasedVector cur :=
  P.apply normal

/-- Cauchy stress acts on a current normal and gives a spatial force per unit current area. -/
theorem spatialTraction_components (cur : Basis (Fin n) ℝ Cur)
    (σ : Cur →ₗ[ℝ] Cur) (normal : Cur) :
    (BasedVector.ofVector cur (σ normal)).components =
      spatialTraction (BasedMatrix.ofLinearMap cur cur σ).components
        (BasedVector.ofVector cur normal).components :=
  let stress := BasedMatrix.ofLinearMap cur cur σ
  let direction := BasedVector.ofVector cur normal
  have h : spatialTractionBased stress direction = BasedVector.ofVector cur (σ normal) :=
    BasedMatrix.ofLinearMap_apply σ normal
  (congrArg BasedVector.components h).symm

/-- First Piola stress acts on a reference normal and gives a spatial force per unit reference area. -/
theorem nominalTraction_components (ref : Basis (Fin n) ℝ Ref) (cur : Basis (Fin n) ℝ Cur)
    (P : Ref →ₗ[ℝ] Cur) (normal : Ref) :
    (BasedVector.ofVector cur (P normal)).components =
      nominalTraction (BasedMatrix.ofLinearMap ref cur P).components
        (BasedVector.ofVector ref normal).components :=
  let stress := BasedMatrix.ofLinearMap ref cur P
  let direction := BasedVector.ofVector ref normal
  have h : nominalTractionBased stress direction = BasedVector.ofVector cur (P normal) :=
    BasedMatrix.ofLinearMap_apply P normal
  (congrArg BasedVector.components h).symm

/-- Convert first Piola stress to Cauchy stress as a map on the current space.
The caller supplies the signed volume ratio `J` of the deformation; a physical
orientation-preserving placement has `0 < J`. -/
noncomputable def cauchyFromPiolaMap {E H : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (J : ℝ) (F P : E →ₗ[ℝ] H) : H →ₗ[ℝ] H :=
  J⁻¹ • P.comp F.adjoint

/-- Convert basis-indexed first Piola components to Cauchy components. Both
two-point maps must use the same reference and current bases. The geometric
adjoint ensures that the conversion also works in nonorthonormal bases. -/
noncomputable def cauchyFromPiolaBased {E H : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {ref : Basis (Fin n) ℝ E} {cur : Basis (Fin n) ℝ H}
    (J : ℝ) (F P : BasedMatrix ref cur) : BasedMatrix cur cur :=
  BasedMatrix.ofLinearMap cur cur (cauchyFromPiolaMap J F.toLinearMap P.toLinearMap)

/-- Converting components represents the same geometric map as converting before
choosing the bases. -/
@[simp] theorem cauchyFromPiolaBased_ofLinearMap {E H : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (ref : Basis (Fin n) ℝ E) (cur : Basis (Fin n) ℝ H)
    (J : ℝ) (F P : E →ₗ[ℝ] H) :
    cauchyFromPiolaBased J (BasedMatrix.ofLinearMap ref cur F) (BasedMatrix.ofLinearMap ref cur P) =
      BasedMatrix.ofLinearMap cur cur (cauchyFromPiolaMap J F P) := by
  simp [cauchyFromPiolaBased]

/-- In orthonormal bases the basis-indexed conversion agrees with the Cartesian
formula when the supplied volume ratio is the determinant in those bases. -/
theorem cauchyFromPiolaBased_components {E H : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (ref : OrthonormalBasis (Fin n) ℝ E) (cur : OrthonormalBasis (Fin n) ℝ H)
    (J : ℝ) (F P : BasedMatrix ref.toBasis cur.toBasis)
    (hJ : J = jacobian F.components) :
    (cauchyFromPiolaBased J F P).components = cauchyFromPiola F.components P.components := by
  change LinearMap.toMatrix cur.toBasis cur.toBasis
    (J⁻¹ • P.toLinearMap.comp F.toLinearMap.adjoint) = _
  rw [map_smul, LinearMap.toMatrix_comp cur.toBasis ref.toBasis cur.toBasis]
  change J⁻¹ • (LinearMap.toMatrix ref.toBasis cur.toBasis P.toLinearMap *
    (BasedMatrix.ofLinearMap cur.toBasis ref.toBasis F.toLinearMap.adjoint).components) = _
  rw [BasedMatrix.adjoint_components]
  simp only [BasedMatrix.ofLinearMap, BasedMatrix.toLinearMap, LinearMap.toMatrix_toLin, hJ]
  rfl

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
  rw [← cauchyFromPiolaBased_ofLinearMap ref.toBasis cur.toBasis]
  exact cauchyFromPiolaBased_components ref cur J _ _ hJ

end LeanSolid.ContinuumMechanics
