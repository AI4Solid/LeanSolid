module

public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! # Components in specified bases

The underlying geometric objects are vectors and linear maps. Component types
retain the actual bases, with matrix rows in the output basis and columns in
the input basis.
-/

@[expose] public section

namespace LeanSolid.Math
open Module

variable {m n k : ℕ}
variable {U V W : Type*} [AddCommGroup U] [Module ℝ U]
  [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

/-- Vector components in the specified basis. -/
structure BasedVector (basis : Basis (Fin n) ℝ U) where
  /-- The coefficients of the vector in basis order. -/
  components : Fin n → ℝ

/-- Matrix components of a map from the input basis to the output basis. -/
structure BasedMatrix (input : Basis (Fin n) ℝ U) (output : Basis (Fin m) ℝ V) where
  /-- Rows use the output basis and columns use the input basis. -/
  components : Matrix (Fin m) (Fin n) ℝ

variable {a : Basis (Fin n) ℝ U} {b : Basis (Fin m) ℝ V} {c : Basis (Fin k) ℝ W}

/-- Express a vector in a specified basis. -/
noncomputable def BasedVector.ofVector (a : Basis (Fin n) ℝ U) (v : U) : BasedVector a :=
  ⟨a.repr v⟩

/-- Express a linear map in a pair of bases. -/
noncomputable def BasedMatrix.ofLinearMap (a : Basis (Fin n) ℝ U) (b : Basis (Fin m) ℝ V)
    (f : U →ₗ[ℝ] V) : BasedMatrix a b :=
  ⟨LinearMap.toMatrix a b f⟩

/-- Recover the linear map represented by the matrix in its specified bases. -/
noncomputable def BasedMatrix.toLinearMap (A : BasedMatrix a b) : U →ₗ[ℝ] V :=
  Matrix.toLin a b A.components

@[simp] theorem BasedMatrix.toLinearMap_ofLinearMap (f : U →ₗ[ℝ] V) :
    (ofLinearMap a b f).toLinearMap = f :=
  Matrix.toLin_toMatrix a b f

/-- Apply a matrix to a vector whose basis matches the matrix input. -/
noncomputable def BasedMatrix.apply (A : BasedMatrix a b) (v : BasedVector a) :
    BasedVector b :=
  ⟨A.components.mulVec v.components⟩

/-- Compose matrices with a common intermediate basis. -/
noncomputable def BasedMatrix.comp (B : BasedMatrix b c) (A : BasedMatrix a b) :
    BasedMatrix a c :=
  ⟨B.components * A.components⟩

/-- Express the identity map in two bases of the same space to change coordinates. -/
noncomputable def BasedMatrix.changeOfBasis (a : Basis (Fin n) ℝ U)
    (a' : Basis (Fin k) ℝ U) : BasedMatrix a a' :=
  ofLinearMap a a' LinearMap.id

/-- Re-express the same linear map in a new input and output basis. -/
noncomputable def BasedMatrix.rebase (A : BasedMatrix a b)
    (a' : Basis (Fin n) ℝ U) (b' : Basis (Fin m) ℝ V) : BasedMatrix a' b' :=
  ofLinearMap a' b' A.toLinearMap

@[simp] theorem BasedMatrix.rebase_ofLinearMap (f : U →ₗ[ℝ] V)
    (a' : Basis (Fin n) ℝ U) (b' : Basis (Fin m) ℝ V) :
    (ofLinearMap a b f).rebase a' b' = ofLinearMap a' b' f := by
  simp [rebase]

theorem BasedMatrix.ofLinearMap_apply (f : U →ₗ[ℝ] V) (v : U) :
    (ofLinearMap a b f).apply (BasedVector.ofVector a v) = BasedVector.ofVector b (f v) :=
  congrArg BasedVector.mk (LinearMap.toMatrix_mulVec_repr a b f v)

theorem BasedMatrix.ofLinearMap_comp (g : V →ₗ[ℝ] W) (f : U →ₗ[ℝ] V) :
    ofLinearMap a c (g.comp f) = (ofLinearMap b c g).comp (ofLinearMap a b f) :=
  congrArg BasedMatrix.mk (LinearMap.toMatrix_comp a b c g f)

theorem BasedMatrix.changeOfBasis_apply (a' : Basis (Fin k) ℝ U) (v : U) :
    (changeOfBasis a a').apply (BasedVector.ofVector a v) = BasedVector.ofVector a' v :=
  ofLinearMap_apply LinearMap.id v

/-- The identity map has unit matrix when both indices use the same basis. -/
@[simp] theorem BasedMatrix.changeOfBasis_self_components (a : Basis (Fin n) ℝ U) :
    (changeOfBasis a a).components = 1 :=
  LinearMap.toMatrix_id a

/-- Re-express a map by converting the new input coordinates to the old input basis
and converting the old output coordinates to the new output basis. -/
theorem BasedMatrix.rebase_components (A : BasedMatrix a b)
    (a' : Basis (Fin n) ℝ U) (b' : Basis (Fin m) ℝ V) :
    (A.rebase a' b').components =
      (changeOfBasis b b').components * (A.components * (changeOfBasis a' a).components) := by
  change LinearMap.toMatrix a' b' A.toLinearMap = _
  calc
    _ = LinearMap.toMatrix a' b'
        (LinearMap.id.comp (A.toLinearMap.comp LinearMap.id)) := by simp
    _ = _ := by
      rw [LinearMap.toMatrix_comp a' b b', LinearMap.toMatrix_comp a' a b]
      simp only [changeOfBasis, ofLinearMap, toLinearMap, LinearMap.toMatrix_toLin]

section Adjoint
variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ H]

/-- Take the metric adjoint of the represented map and exchange its input and output bases. -/
noncomputable def BasedMatrix.adjoint {e : Basis (Fin n) ℝ E} {h : Basis (Fin m) ℝ H}
    (A : BasedMatrix e h) : BasedMatrix h e :=
  ofLinearMap h e (LinearMap.adjoint A.toLinearMap)

@[simp] theorem BasedMatrix.adjoint_ofLinearMap (e : Basis (Fin n) ℝ E)
    (h : Basis (Fin m) ℝ H) (f : E →ₗ[ℝ] H) :
    (ofLinearMap e h f).adjoint = ofLinearMap h e (LinearMap.adjoint f) := by
  simp [adjoint]

/-- In orthonormal bases the real adjoint is represented by the transposed matrix. -/
theorem BasedMatrix.adjoint_components (e : OrthonormalBasis (Fin n) ℝ E)
    (h : OrthonormalBasis (Fin m) ℝ H) (f : E →ₗ[ℝ] H) :
    (ofLinearMap h.toBasis e.toBasis (LinearMap.adjoint f)).components =
      (ofLinearMap e.toBasis h.toBasis f).components.transpose := by
  simpa only [ofLinearMap, Matrix.conjTranspose_eq_transpose_of_trivial] using
    LinearMap.toMatrix_adjoint e h f

end Adjoint
end LeanSolid.Math
