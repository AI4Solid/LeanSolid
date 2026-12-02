module

public import LeanSolid.ContinuumMechanics.SpatialStatics
public import LeanSolid.Math.BasedComponents

/-! # Current traction in a specified spatial basis -/

public section

namespace LeanSolid.ContinuumMechanics

open LeanSolid.Math Module

variable {n : ℕ} {Cur : Type*} [AddCommGroup Cur] [Module ℝ Cur]

/-- Current traction in the same basis as both indices of the Cauchy stress. -/
noncomputable def spatialTractionBased {cur : Basis (Fin n) ℝ Cur}
    (σ : BasedMatrix cur cur) (normal : BasedVector cur) : BasedVector cur :=
  σ.apply normal

/-- Evaluate current traction on component arrays in their shared basis. -/
theorem spatialTractionBased_components {cur : Basis (Fin n) ℝ Cur}
    (σ : BasedMatrix cur cur) (normal : BasedVector cur) :
    (spatialTractionBased σ normal).components =
      spatialTraction σ.components normal.components := by rfl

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

end LeanSolid.ContinuumMechanics
