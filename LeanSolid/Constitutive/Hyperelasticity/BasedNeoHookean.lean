module

public import LeanSolid.Constitutive.Hyperelasticity.Incompressible
public import LeanSolid.ContinuumMechanics.PrincipalBases

/-! # Incompressible neo-Hookean stress in spatial bases -/

@[expose] public section

namespace LeanSolid.ContinuumMechanics.Hyperelasticity

open LeanSolid.Math Module

variable {Ref Cur : Type*}
  [NormedAddCommGroup Ref] [InnerProductSpace ℝ Ref] [FiniteDimensional ℝ Ref]
  [NormedAddCommGroup Cur] [InnerProductSpace ℝ Cur] [FiniteDimensional ℝ Cur]

/-- Spatial Cauchy stress of an isochoric neo-Hookean state. The scalar pressure
is supplied by the model, and the identity acts on the current space. -/
noncomputable def incompressibleNeoHookeanCauchyMap (mu p : ℝ) (F : Ref →ₗ[ℝ] Cur) :
    Cur →ₗ[ℝ] Cur :=
  mu • F.comp F.adjoint - p • LinearMap.id

/-- The constitutive expression commutes with taking components in any single
current basis, including a nonorthonormal basis. -/
theorem incompressibleNeoHookeanCauchyMap_components (mu p : ℝ)
    (F : Ref →ₗ[ℝ] Cur) {n : ℕ} (cur : Basis (Fin n) ℝ Cur) :
    (BasedMatrix.ofLinearMap cur cur (incompressibleNeoHookeanCauchyMap mu p F)).components =
      mu • (BasedMatrix.ofLinearMap cur cur (F.comp F.adjoint)).components -
        p • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  change LinearMap.toMatrix cur cur (mu • F.comp F.adjoint - p • LinearMap.id) = _
  rw [map_sub, map_smul, map_smul, LinearMap.toMatrix_id]
  rfl

/-- Changing the spatial basis after computing stress gives the same matrix as
changing the basis of the left Cauchy–Green tensor before applying the law. -/
theorem incompressibleNeoHookeanCauchyMap_rebase (mu p : ℝ)
    (F : Ref →ₗ[ℝ] Cur) {n : ℕ} (cur cur' : Basis (Fin n) ℝ Cur) :
    ((BasedMatrix.ofLinearMap cur cur (incompressibleNeoHookeanCauchyMap mu p F)).rebase
      cur' cur').components =
      mu • ((BasedMatrix.ofLinearMap cur cur (F.comp F.adjoint)).rebase cur' cur').components -
        p • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  simp only [BasedMatrix.rebase_ofLinearMap, incompressibleNeoHookeanCauchyMap_components]

/-- With orthonormal bases the map agrees with the existing Cartesian formula. -/
theorem incompressibleNeoHookeanCauchyMap_cartesian (mu p : ℝ)
    (F : Ref →ₗ[ℝ] Cur) (ref : OrthonormalBasis (Fin 3) ℝ Ref)
    (cur : OrthonormalBasis (Fin 3) ℝ Cur) :
    (BasedMatrix.ofLinearMap cur.toBasis cur.toBasis
      (incompressibleNeoHookeanCauchyMap mu p F)).components =
      incompressibleNeoHookeanCauchy mu p
        (BasedMatrix.ofLinearMap ref.toBasis cur.toBasis F).components := by
  rw [incompressibleNeoHookeanCauchyMap_components, leftCauchyGreen_components ref cur]
  rfl

/-- In the spatial principal basis of the left Cauchy–Green tensor, the stress is
diagonal with entries equal to shear modulus times squared stretch minus pressure. -/
theorem incompressibleNeoHookeanCauchyMap_in_principalBasis (mu p : ℝ)
    (F : Ref →ₗ[ℝ] Cur) {n : ℕ} (hCur : Module.finrank ℝ Cur = n) :
    let basis := (leftPrincipalBasis F hCur).toBasis
    (BasedMatrix.ofLinearMap basis basis (incompressibleNeoHookeanCauchyMap mu p F)).components =
      Matrix.diagonal (fun i => mu * (leftCauchyGreen_isSymmetric F).eigenvalues hCur i - p) := by
  dsimp only
  rw [incompressibleNeoHookeanCauchyMap_components, leftCauchyGreen_in_principalBasis F hCur]
  ext i j
  by_cases h : i = j
  · subst j
    simp [smul_eq_mul]
  · simp [h]

end LeanSolid.ContinuumMechanics.Hyperelasticity
