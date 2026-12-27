module

public import LeanSolid.Constitutive.Hyperelasticity.Ericksen.Spatial.Energy
public import LeanSolid.RigidBody.Rotation
public import LeanSolid.Constitutive.Hyperelasticity.PrincipalInvariants
public import LeanSolid.Constitutive.Hyperelasticity.Theorems
public import Mathlib.Analysis.Matrix.Normed
import LeanSolid.Math.Theorems
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Energy values on the orthogonal orbits of positive definite matrices -/

@[expose] public section

noncomputable section
namespace LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial.Representation

open LeanSolid.Math LeanSolid.ContinuumMechanics
open LeanSolid.ContinuumMechanics.Hyperelasticity LeanSolid.RigidBody
open scoped ContDiff Matrix.Norms.Operator

/-- The set of positive definite matrices. -/
def metrics : Set Mat := {a | a.PosDef}

/-- Triples with positive entries. -/
def positive : Set V := {u | ∀ i, 0 < u i}

/-- Elementary symmetric functions of an eigenvalue triple, the principal invariants of its
diagonal matrix. -/
def elementary (u : V) : V := principalInvariants (Matrix.diagonal u)

/-- Restriction of a matrix energy to diagonal matrices. -/
def onAxes (E : Mat → ℝ) (u : V) : ℝ := E (Matrix.diagonal u)

/-- The energy of a positive definite metric is unchanged by conjugation with a rotation. -/
def IsIsotropic (E : Mat → ℝ) : Prop :=
  ∀ a ∈ metrics, ∀ Q : Mat, IsRotationMatrix Q → E (conjugate Q a) = E a

/-- E is given on positive definite matrices by the invariant function W. -/
def Represents (E : Mat → ℝ) (W : V → ℝ) : Prop :=
  ∀ a ∈ metrics, E a = invariantEnergy W a

/-- Invariance of f on D under permutations of the three coordinates. -/
def PermInvariantOn (D : Set V) (f : V → ℝ) : Prop :=
  ∀ u ∈ D, ∀ σ : Equiv.Perm (Fin 3), f (u ∘ σ) = f u

/-- In dimension three the central sign can correct the orientation. -/
theorem rotation_for_orthogonal {Q : Mat} (hQ : Q.transpose * Q = 1) :
    ∃ R : Mat, IsRotationMatrix R ∧ ∀ a : Mat, conjugate R a = conjugate Q a := by
  have h := congrArg Matrix.det hQ
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
  rcases mul_self_eq_one_iff.mp h with h | h
  · exact ⟨Q, ⟨hQ, h⟩, fun _ => rfl⟩
  · refine ⟨-Q, ⟨?_, ?_⟩, ?_⟩
    · simp [hQ]
    · norm_num [Matrix.det_neg, h]
    · intro a
      simp [conjugate]

theorem positive_frame {a : Mat} (ha : a ∈ metrics) :
    ∃ (u : V) (Q : Mat), u ∈ positive ∧ IsRotationMatrix Q ∧
      a = conjugate Q (Matrix.diagonal u) := by
  obtain ⟨F, hF, hA⟩ := gram_of_posDef ha
  obtain ⟨Q, hQ, h⟩ := rivlin_principal_frame F hF.ne'
  obtain ⟨R, hR, he⟩ := rotation_for_orthogonal hQ
  refine ⟨fun i => principalStretch F i ^ 2, R, ?_, hR, ?_⟩
  · intro i
    exact pow_pos (principalStretch_pos F hF.ne' i) 2
  · rw [he, ← h, hA]

theorem rotation_metric {a Q : Mat} (ha : a ∈ metrics) (hQ : IsRotationMatrix Q) :
    conjugate Q a ∈ metrics := by
  have hu : IsUnit Q := (Matrix.isUnit_iff_isUnit_det _).mpr (by rw [hQ.2]; exact isUnit_one)
  have h : a.PosDef := ha
  simpa only [metrics, Set.mem_ofPred_eq, conjugate, Matrix.conjTranspose_eq_transpose_of_trivial]
    using h.mul_mul_conjTranspose_same (Matrix.vecMul_injective_of_isUnit hu)

theorem axes_rotation (σ : Equiv.Perm (Fin 3)) :
    ∃ Q : Mat, IsRotationMatrix Q ∧ ∀ u : V,
      conjugate Q (Matrix.diagonal u) = Matrix.diagonal (u ∘ σ) := by
  have h : (σ.permMatrix ℝ).transpose * σ.permMatrix ℝ = 1 := by
    rw [Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul, mul_inv_cancel,
      Matrix.permMatrix_one]
  obtain ⟨Q, hQ, he⟩ := rotation_for_orthogonal h
  refine ⟨Q, hQ, fun u => ?_⟩
  rw [he, conjugate, Matrix.transpose_permMatrix]
  unfold Equiv.Perm.permMatrix
  rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
  exact Matrix.submatrix_diagonal_equiv u σ

theorem perm_of_triple_eq {u v : V}
    (h : ({u 0, u 1, u 2} : Multiset ℝ) = {v 0, v 1, v 2}) :
    ∃ σ : Equiv.Perm (Fin 3), v = u ∘ σ := by
  have hp : (List.ofFn u).Perm (List.ofFn v) := by
    apply Multiset.coe_eq_coe.mp
    simp only [List.ofFn_succ, List.ofFn_zero]
    exact h
  have he : u ∘ Tuple.sort u = v ∘ Tuple.sort v :=
    List.ofFn_injective <|
      (((Tuple.sort u).ofFn_comp_perm u).trans
        (hp.trans ((Tuple.sort v).ofFn_comp_perm v).symm)).eq_of_pairwise'
          (Tuple.monotone_sort u).sortedLE_ofFn.pairwise
          (Tuple.monotone_sort v).sortedLE_ofFn.pairwise
  refine ⟨(Tuple.sort v).symm.trans (Tuple.sort u), ?_⟩
  funext i
  simpa [Function.comp_def] using (congrFun he ((Tuple.sort v).symm i)).symm

theorem elementary_eq_iff_perm (u v : V) :
    elementary u = elementary v ↔ ∃ σ : Equiv.Perm (Fin 3), v = u ∘ σ := by
  constructor
  · intro h
    apply perm_of_triple_eq
    rw [← rivlin_spectrum_diagonal u, ← rivlin_spectrum_diagonal v]
    exact congrArg rivlinSpectrum h
  · rintro ⟨σ, rfl⟩
    obtain ⟨Q, hQ, he⟩ := axes_rotation σ
    unfold elementary
    rw [← he, principalInvariants_conjugate Q _ hQ.1]

theorem conjugate_product (P Q a : Mat) :
    conjugate (P * Q) a = conjugate P (conjugate Q a) := by
  simp only [conjugate, Matrix.transpose_mul, Matrix.mul_assoc]

theorem invariants_eq_iff_rotation {a b : Mat} (ha : a ∈ metrics) (hb : b ∈ metrics) :
    principalInvariants a = principalInvariants b ↔
      ∃ Q : Mat, IsRotationMatrix Q ∧ b = conjugate Q a := by
  constructor
  · obtain ⟨u, Q, _, hQ, rfl⟩ := positive_frame ha
    obtain ⟨v, R, _, hR, rfl⟩ := positive_frame hb
    intro he
    rw [principalInvariants_conjugate Q _ hQ.1,
      principalInvariants_conjugate R _ hR.1] at he
    obtain ⟨σ, rfl⟩ := (elementary_eq_iff_perm u v).mp he
    obtain ⟨P, hP, hp⟩ := axes_rotation σ
    have ht : IsRotationMatrix Q.transpose :=
      ⟨by rw [Matrix.transpose_transpose]; exact mul_eq_one_comm.mp hQ.1,
        (Matrix.det_transpose Q).trans hQ.2⟩
    refine ⟨R * (P * Q.transpose), hR.mul (hP.mul ht), ?_⟩
    rw [conjugate_product, conjugate_product, conjugate_undo _ _ hQ.1, hp]
  · rintro ⟨Q, hQ, rfl⟩
    exact (principalInvariants_conjugate Q a hQ.1).symm

theorem isotropic_iff_orthogonal (E : Mat → ℝ) :
    IsIsotropic E ↔
      ∀ a ∈ metrics, ∀ Q : Mat, Q.transpose * Q = 1 → E (conjugate Q a) = E a := by
  constructor
  · intro hi a ha Q hQ
    obtain ⟨R, hR, he⟩ := rotation_for_orthogonal hQ
    rw [← he a, hi a ha R hR]
  · exact fun h a ha Q hQ => h a ha Q hQ.1

theorem isotropic_iff_representation (E : Mat → ℝ) :
    IsIsotropic E ↔ ∃ W : V → ℝ, Represents E W := by
  constructor
  · intro hi
    let I : metrics → V := fun a => principalInvariants a.val
    let e : metrics → ℝ := fun a => E a.val
    have h : Function.FactorsThrough e I := by
      intro a b he
      obtain ⟨Q, hQ, hba⟩ := (invariants_eq_iff_rotation a.property b.property).mp he
      change E a.val = E b.val
      rw [hba, hi _ a.property Q hQ]
    exact ⟨Function.extend I e (fun _ => 0), fun a ha =>
      (h.extend_apply (fun _ => 0) ⟨a, ha⟩).symm⟩
  · rintro ⟨W, hw⟩ a ha Q hQ
    rw [hw _ (rotation_metric ha hQ), hw a ha, invariantEnergy_conjugate W Q a hQ.1]

theorem representatives_agree {E : Mat → ℝ} {W₁ W₂ : V → ℝ}
    (h₁ : Represents E W₁) (h₂ : Represents E W₂) :
    Set.EqOn W₁ W₂ (principalInvariants '' metrics) := by
  rintro _ ⟨a, ha, rfl⟩
  exact (h₁ a ha).symm.trans (h₂ a ha)

end LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial.Representation
