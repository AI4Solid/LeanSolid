module

public import LeanSolid.Elastostatics.Eshelby.StoredEnergy
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! # Equivalent inclusion under a uniform far-field strain -/

@[expose] public section

namespace LeanSolid.Elastostatics.Eshelby

open LeanSolid.Math MeasureTheory Sobolev

/-- Weak balance for the localized perturbation to a uniform far-field
strain. The constant matrix far-field stress has zero distributional
divergence. The stress correction on the inclusion accounts for both
the stiffness contrast and the prescribed inclusion eigenstrain. -/
def IsInhomogeneousEquilibrium (e : Ellipsoid) (lam₀ mu₀ lam₁ mu₁ : ℝ)
    (remote transformation : Tensor 3) (U : WholeSpaceDisplacement) : Prop :=
  ∀ V : WholeSpaceDisplacement,
    lameForm strain div mu₀ lam₀ (U : G 3) (V : G 3) =
      ∫ x in e.interior,
        contract (LinearElasticity.stress lam₀ mu₀ (remote + weakStrainTensor U x) -
          LinearElasticity.stress lam₁ mu₁ (remote + weakStrainTensor U x - transformation))
          (weakStrainTensor V x)

/-- The finite-dimensional stress-matching equation of the equivalent
inclusion method. Both sides are the total constitutive stress in the
inclusion, with the respective stiffnesses and eigenstrains. -/
def MatchesInteriorStress (e : Ellipsoid) (lam₀ mu₀ lam₁ mu₁ : ℝ)
    (remote transformation Q : Tensor 3) : Prop :=
  let A := remote + angularEshelby e lam₀ mu₀ Q
  LinearElasticity.stress lam₀ mu₀ (A - Q) =
    LinearElasticity.stress lam₁ mu₁ (A - transformation)

/-- An equivalent eigenstrain satisfying stress matching produces the
inhomogeneous inclusion equilibrium under the prescribed far-field strain. -/
theorem isInhomogeneousEquilibrium_of_matchesInteriorStress
    (e : Ellipsoid) (lam₀ mu₀ lam₁ mu₁ : ℝ) (remote transformation Q : Tensor 3)
    (hQ : Q.transpose = Q) (hμ : 0 < mu₀) (hbulk : 0 < 3 * lam₀ + 2 * mu₀)
    (hm : MatchesInteriorStress e lam₀ mu₀ lam₁ mu₁ remote transformation Q) :
    let hLong : lam₀ + 2 * mu₀ ≠ 0 := by linarith
    IsInhomogeneousEquilibrium e lam₀ mu₀ lam₁ mu₁ remote transformation
      (fourierEigenstrainDisplacement e lam₀ mu₀ Q hμ.ne' hLong) := by
  intro hLong V
  let U := fourierEigenstrainDisplacement e lam₀ mu₀ Q hμ.ne' hLong
  let S := angularEshelby e lam₀ mu₀ Q
  let C := LinearElasticity.stiffness 3 lam₀ mu₀
  let C₁ := LinearElasticity.stiffness 3 lam₁ mu₁
  have hmatch : C (remote + S - Q) = C₁ (remote + S - transformation) := hm
  have hcontrast : C (remote + S) - C₁ (remote + S - transformation) = C Q := by
    rw [← hmatch, map_sub, sub_sub_cancel]
  have he := fourierEigenstrainDisplacement_equilibrium e lam₀ mu₀ Q hQ hμ.ne' hLong V
  refine he.trans ?_
  apply integral_congr_ae
  have h (i j : Fin 3) := strain_fourierEigenstrainDisplacement_ae e lam₀ mu₀ Q hμ hbulk i j
  filter_upwards [ae_all_iff.mpr (fun i => ae_all_iff.mpr (h i))] with x hx
  have hs : weakStrainTensor U x = S := by
    funext i j
    exact hx i j
  change contract (C Q) (weakStrainTensor V x) =
    contract (C (remote + weakStrainTensor U x) - C₁ (remote + weakStrainTensor U x - transformation))
      (weakStrainTensor V x)
  rw [hs, hcontrast]

/-- Symmetric second-order tensors in the principal frame. -/
def symmetricTensors : Submodule ℝ (Tensor 3) where
  carrier := {A | A.transpose = A}
  zero_mem' := Matrix.transpose_zero
  add_mem' := by
    intro A B hA hB
    change (A + B).transpose = A + B
    rw [Matrix.transpose_add, show A.transpose = A from hA, show B.transpose = B from hB]
  smul_mem' := by
    intro a A hA
    change (a • A).transpose = a • A
    rw [Matrix.transpose_smul, show A.transpose = A from hA]

theorem angularEshelby_symmetric (e : Ellipsoid) (lam mu : ℝ) (Q : Tensor 3) :
    (angularEshelby e lam mu Q).transpose = angularEshelby e lam mu Q := by
  ext i j
  simp only [angularEshelby, LinearMap.comp_apply, angularHill, LinearMap.coe_mk,
    AddHom.coe_mk, Matrix.of_apply, Matrix.transpose_apply]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  rw [hillComponent, hillComponent, add_comm]

/-- The linear coefficient of the equivalent eigenstrain in the matching
equation, with both stiffness maps acting in principal coordinates. -/
noncomputable def matchingOperator (e : Ellipsoid) (lam₀ mu₀ lam₁ mu₁ : ℝ) :
    Tensor 3 →ₗ[ℝ] Tensor 3 :=
  LinearElasticity.stiffness 3 lam₀ mu₀ +
    (LinearElasticity.stiffness 3 lam₁ mu₁ - LinearElasticity.stiffness 3 lam₀ mu₀).comp
      (angularEshelby e lam₀ mu₀)

theorem matchesInteriorStress_iff_matchingOperator (e : Ellipsoid)
    (lam₀ mu₀ lam₁ mu₁ : ℝ) (remote transformation Q : Tensor 3) :
    MatchesInteriorStress e lam₀ mu₀ lam₁ mu₁ remote transformation Q ↔
      matchingOperator e lam₀ mu₀ lam₁ mu₁ Q =
        LinearElasticity.stress lam₀ mu₀ remote -
          LinearElasticity.stress lam₁ mu₁ (remote - transformation) := by
  let C := LinearElasticity.stiffness 3 lam₀ mu₀
  let D := LinearElasticity.stiffness 3 lam₁ mu₁
  let S := angularEshelby e lam₀ mu₀ Q
  change C (remote + S - Q) = D (remote + S - transformation) ↔
    C Q + (D S - C S) = C remote - D (remote - transformation)
  simp only [map_sub, map_add]
  constructor <;> intro h
  · rw [show C Q + (D S - C S) =
        C remote - D remote + D transformation -
          ((C remote + C S - C Q) - (D remote + D S - D transformation)) by abel,
      h, sub_self]
    abel
  · rw [show C remote + C S - C Q =
        D remote + D S - D transformation +
          ((C remote - (D remote - D transformation)) - (C Q + (D S - C S))) by abel,
      h, sub_self, add_zero]

/-- The matching operator preserves the symmetric tensor space. -/
noncomputable def symmetricMatchingOperator (e : Ellipsoid) (lam₀ mu₀ lam₁ mu₁ : ℝ) :
    symmetricTensors →ₗ[ℝ] symmetricTensors :=
  ((matchingOperator e lam₀ mu₀ lam₁ mu₁).comp symmetricTensors.subtype).codRestrict
    symmetricTensors (by
      intro Q
      have hQ : (Q : Tensor 3).transpose = Q := Q.property
      have hS := angularEshelby_symmetric e lam₀ mu₀ (Q : Tensor 3)
      change (_ : Tensor 3).transpose = _
      simp only [matchingOperator, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sub_apply,
        Submodule.subtype_apply, LinearElasticity.stiffness_apply, Matrix.transpose_add,
        Matrix.transpose_sub, LinearElasticity.stress_transpose _ _ _ hQ,
        LinearElasticity.stress_transpose _ _ _ hS])

/-- The elastic energy is nonnegative for positive shear and bulk moduli. -/
theorem energyDensity_nonneg_of_physical (lam mu : ℝ) (hμ : 0 < mu)
    (hb : 0 < 3 * lam + 2 * mu) (A : Tensor 3) :
    0 ≤ LinearElasticity.energyDensity lam mu A := by
  rw [LinearElasticity.energyDensity_volumetric_deviatoric]
  exact add_nonneg (mul_nonneg (by positivity) (sq_nonneg _))
    (mul_nonneg hμ.le (contract_self_nonneg _))

/-- For a strain in the kernel of stress matching, the exterior matrix
energy and the interior inclusion energy sum to zero. This identity also
applies at zero inclusion stiffness. -/
theorem matchingOperator_kernel_energy_balance (e : Ellipsoid) (lam₀ mu₀ lam₁ mu₁ : ℝ)
    (hμ₀ : 0 < mu₀) (hb₀ : 0 < 3 * lam₀ + 2 * mu₀)
    (Q : Tensor 3) (hQ : Q.transpose = Q)
    (h : matchingOperator e lam₀ mu₀ lam₁ mu₁ Q = 0) :
    let U := fourierEigenstrainDisplacement e lam₀ mu₀ Q hμ₀.ne' (by linarith)
    (∫ x in e.interiorᶜ, LinearElasticity.energyDensity lam₀ mu₀ (weakStrainTensor U x)) +
      volume.real e.interior * LinearElasticity.energyDensity lam₁ mu₁
        (angularEshelby e lam₀ mu₀ Q) = 0 := by
  have hLong : lam₀ + 2 * mu₀ ≠ 0 := by linarith
  let U := fourierEigenstrainDisplacement e lam₀ mu₀ Q hμ₀.ne' hLong
  let S := angularEshelby e lam₀ mu₀ Q
  let W (x : Vector 3) := LinearElasticity.energyDensity lam₀ mu₀ (weakStrainTensor U x)
  let v := volume.real e.interior
  have hcontrast : LinearElasticity.stress lam₀ mu₀ Q =
      LinearElasticity.stress lam₀ mu₀ S - LinearElasticity.stress lam₁ mu₁ S := by
    change LinearElasticity.stress lam₀ mu₀ Q +
      (LinearElasticity.stress lam₁ mu₁ S - LinearElasticity.stress lam₀ mu₀ S) = 0 at h
    rw [eq_neg_of_add_eq_zero_left h, neg_sub]
  have hin : (∫ x in e.interior, W x) = v * LinearElasticity.energyDensity lam₀ mu₀ S := by
    have hs (i j : Fin 3) := strain_fourierEigenstrainDisplacement_ae e lam₀ mu₀ Q hμ₀ hb₀ i j
    calc
      _ = ∫ _ in e.interior, LinearElasticity.energyDensity lam₀ mu₀ S := by
        apply integral_congr_ae
        filter_upwards [ae_all_iff.mpr (fun i => ae_all_iff.mpr (hs i))] with x hx
        have he : weakStrainTensor U x = S := by
          funext i j
          exact hx i j
        simp only [W, he]
      _ = _ := by rw [integral_const, measureReal_restrict_apply_univ, smul_eq_mul]
  have hwhole : (∫ x, W x) = v * contract (LinearElasticity.stress lam₀ mu₀ Q) S / 2 := by
    rw [show (∫ x, W x) = _ from integral_energyDensity_weakStrainTensor lam₀ mu₀ U,
      lameForm_fourierEigenstrainDisplacement_self e lam₀ mu₀ Q hQ hμ₀ hb₀]
  have hsplit := integral_add_compl e.isOpen_interior.measurableSet
    (integrable_energyDensity_weakStrainTensor lam₀ mu₀ (U : G 3))
  change (∫ x in e.interior, W x) + (∫ x in e.interiorᶜ, W x) = ∫ x, W x at hsplit
  rw [hin, hwhole, hcontrast] at hsplit
  have hc : contract (LinearElasticity.stress lam₀ mu₀ S - LinearElasticity.stress lam₁ mu₁ S) S =
      contract (LinearElasticity.stress lam₀ mu₀ S) S -
        contract (LinearElasticity.stress lam₁ mu₁ S) S := by
    rw [sub_eq_add_neg, ← neg_one_smul ℝ (LinearElasticity.stress lam₁ mu₁ S),
      contract_add_left, contract_smul_left]
    ring
  rw [hc, LinearElasticity.energyDensity_eq_half_stress_contract] at hsplit
  change (∫ x in e.interiorᶜ, W x) + v * LinearElasticity.energyDensity lam₁ mu₁ S = 0
  rw [LinearElasticity.energyDensity_eq_half_stress_contract]
  linarith

/-- A fixed point of the Eshelby map has zero weak strain almost everywhere
in the matrix outside the inclusion. -/
theorem weakStrainTensor_exterior_ae_zero_of_angularEshelby_eq_self
    (e : Ellipsoid) (lam mu : ℝ) (hμ : 0 < mu) (hb : 0 < 3 * lam + 2 * mu)
    (Q : Tensor 3) (hQ : Q.transpose = Q) (hS : angularEshelby e lam mu Q = Q) :
    let U := fourierEigenstrainDisplacement e lam mu Q hμ.ne' (by linarith)
    weakStrainTensor U =ᵐ[volume.restrict e.interiorᶜ] fun _ => 0 := by
  let U := fourierEigenstrainDisplacement e lam mu Q hμ.ne' (show lam + 2 * mu ≠ 0 by linarith)
  have hm : matchingOperator e lam mu 0 0 Q = 0 := by
    change LinearElasticity.stress lam mu Q +
      (LinearElasticity.stress 0 0 (angularEshelby e lam mu Q) -
        LinearElasticity.stress lam mu (angularEshelby e lam mu Q)) = 0
    simp [hS, LinearElasticity.stress]
  have hw := matchingOperator_kernel_energy_balance e lam mu 0 0 hμ hb Q hQ hm
  have hz : (∫ x in e.interiorᶜ,
      LinearElasticity.energyDensity lam mu (weakStrainTensor U x)) = 0 := by
    have he : LinearElasticity.energyDensity 0 0 (angularEshelby e lam mu Q) = 0 := by
      simp [LinearElasticity.energyDensity_eq_half_stress_contract, LinearElasticity.stress, contract]
    simpa only [he, mul_zero, add_zero] using hw
  have hnonneg (x : Vector 3) :
      0 ≤ LinearElasticity.energyDensity lam mu (weakStrainTensor U x) :=
    energyDensity_nonneg_of_physical lam mu hμ hb _
  have ha := (integral_eq_zero_iff_of_nonneg hnonneg
    (integrable_energyDensity_weakStrainTensor lam mu (U : G 3)).integrableOn).1 hz
  change weakStrainTensor U =ᵐ[volume.restrict e.interiorᶜ] fun _ => 0
  filter_upwards [ha] with x hx
  by_contra hne
  have hsym : (weakStrainTensor U x).transpose = weakStrainTensor U x := by
    ext i j
    change strain (U : G 3) j i x = strain (U : G 3) i j x
    rw [strain_apply, strain_apply, add_comm]
  exact ((LinearElasticity.energyPosDef3_iff lam mu).mpr ⟨hμ, hb⟩ _ hsym hne).ne' hx

/-- Positive phase energies rule out a nonzero equivalent eigenstrain
in the kernel of the stress-matching operator. -/
theorem eq_zero_of_matchingOperator_eq_zero (e : Ellipsoid) (lam₀ mu₀ lam₁ mu₁ : ℝ)
    (hμ₀ : 0 < mu₀) (hb₀ : 0 < 3 * lam₀ + 2 * mu₀)
    (hμ₁ : 0 < mu₁) (hb₁ : 0 < 3 * lam₁ + 2 * mu₁)
    (Q : Tensor 3) (hQ : Q.transpose = Q)
    (h : matchingOperator e lam₀ mu₀ lam₁ mu₁ Q = 0) : Q = 0 := by
  have hLong : lam₀ + 2 * mu₀ ≠ 0 := by linarith
  let U := fourierEigenstrainDisplacement e lam₀ mu₀ Q hμ₀.ne' hLong
  let S := angularEshelby e lam₀ mu₀ Q
  let W (x : Vector 3) := LinearElasticity.energyDensity lam₀ mu₀ (weakStrainTensor U x)
  let v := volume.real e.interior
  have hv : 0 < v := by
    apply ENNReal.toReal_pos _ e.volume_interior_lt_top.ne
    exact (e.isOpen_interior.measure_pos volume ⟨e.center, e.center_mem_interior⟩).ne'
  have hbalance : (∫ x in e.interiorᶜ, W x) +
      v * LinearElasticity.energyDensity lam₁ mu₁ S = 0 :=
    matchingOperator_kernel_energy_balance e lam₀ mu₀ lam₁ mu₁ hμ₀ hb₀ Q hQ h
  have hout : 0 ≤ ∫ x in e.interiorᶜ, W x :=
    integral_nonneg fun x => energyDensity_nonneg_of_physical lam₀ mu₀ hμ₀ hb₀ _
  have hS : S = 0 := by
    by_contra hne
    have hpos := (LinearElasticity.energyPosDef3_iff lam₁ mu₁).mpr ⟨hμ₁, hb₁⟩
      S (angularEshelby_symmetric e lam₀ mu₀ Q) hne
    linarith only [hbalance, hout, mul_pos hv hpos]
  have hzero : LinearElasticity.stress lam₀ mu₀ Q = 0 := by
    change LinearElasticity.stress lam₀ mu₀ Q +
      (LinearElasticity.stress lam₁ mu₁ S - LinearElasticity.stress lam₀ mu₀ S) = 0 at h
    simpa [hS, ← LinearElasticity.stiffness_apply] using h
  have hcomp := LinearElasticity.compliance_stress lam₀ mu₀ Q hμ₀.ne'
    (by simpa using hb₀.ne')
  rw [hzero] at hcomp
  exact hcomp.symm.trans (by simp [LinearElasticity.compliance])

/-- For physically positive matrix and inclusion moduli, the equivalent
eigenstrain exists and is unique among symmetric tensors. -/
theorem bijective_symmetricMatchingOperator (e : Ellipsoid) (lam₀ mu₀ lam₁ mu₁ : ℝ)
    (hμ₀ : 0 < mu₀) (hb₀ : 0 < 3 * lam₀ + 2 * mu₀)
    (hμ₁ : 0 < mu₁) (hb₁ : 0 < 3 * lam₁ + 2 * mu₁) :
    Function.Bijective (symmetricMatchingOperator e lam₀ mu₀ lam₁ mu₁) := by
  let F := symmetricMatchingOperator e lam₀ mu₀ lam₁ mu₁
  have hinj : Function.Injective F := by
    apply (LinearMap.ker_eq_bot.mp ?_)
    rw [Submodule.eq_bot_iff]
    intro Q h
    apply Subtype.ext
    apply eq_zero_of_matchingOperator_eq_zero e lam₀ mu₀ lam₁ mu₁ hμ₀ hb₀ hμ₁ hb₁ Q Q.property
    exact congrArg Subtype.val (LinearMap.mem_ker.mp h)
  exact ⟨hinj, LinearMap.surjective_of_injective hinj⟩

/-- A uniform far-field strain and transformation strain determine a
unique symmetric equivalent strain by stress matching. -/
theorem existsUnique_matchesInteriorStress (e : Ellipsoid) (lam₀ mu₀ lam₁ mu₁ : ℝ)
    (hμ₀ : 0 < mu₀) (hb₀ : 0 < 3 * lam₀ + 2 * mu₀)
    (hμ₁ : 0 < mu₁) (hb₁ : 0 < 3 * lam₁ + 2 * mu₁)
    (remote transformation : Tensor 3) (hr : remote.transpose = remote)
    (ht : transformation.transpose = transformation) :
    ∃! Q : symmetricTensors, MatchesInteriorStress e lam₀ mu₀ lam₁ mu₁ remote transformation Q := by
  let F := symmetricMatchingOperator e lam₀ mu₀ lam₁ mu₁
  have ⟨hinj, hsurj⟩ := bijective_symmetricMatchingOperator e lam₀ mu₀ lam₁ mu₁ hμ₀ hb₀ hμ₁ hb₁
  let b : symmetricTensors :=
    ⟨LinearElasticity.stress lam₀ mu₀ remote -
      LinearElasticity.stress lam₁ mu₁ (remote - transformation), by
        change (_ : Tensor 3).transpose = _
        rw [Matrix.transpose_sub, LinearElasticity.stress_transpose _ _ _ hr,
          LinearElasticity.stress_transpose _ _ _ (by rw [Matrix.transpose_sub, hr, ht])]⟩
  obtain ⟨Q, hQ⟩ := hsurj b
  refine ⟨Q, (matchesInteriorStress_iff_matchingOperator ..).2 (congrArg Subtype.val hQ), ?_⟩
  intro P hP
  apply hinj
  rw [hQ]
  apply Subtype.ext
  exact (matchesInteriorStress_iff_matchingOperator ..).1 hP

/-- With zero far-field strain and zero prescribed transformation, the
only equilibrated perturbation is zero. -/
theorem eq_zero_of_inhomogeneousEquilibrium_zero (e : Ellipsoid) (lam₀ mu₀ lam₁ mu₁ : ℝ)
    (hμ₀ : 0 < mu₀) (hb₀ : 0 < 3 * lam₀ + 2 * mu₀)
    (hμ₁ : 0 < mu₁) (hb₁ : 0 < 3 * lam₁ + 2 * mu₁)
    (U : WholeSpaceDisplacement)
    (hU : IsInhomogeneousEquilibrium e lam₀ mu₀ lam₁ mu₁ 0 0 U) : U = 0 := by
  let W (lam mu : ℝ) (x : Vector 3) :=
    LinearElasticity.energyDensity lam mu (weakStrainTensor U x)
  let W₀ := W lam₀ mu₀
  let W₁ := W lam₁ mu₁
  have h₀ : Integrable W₀ := integrable_energyDensity_weakStrainTensor lam₀ mu₀ U
  have h₁ : Integrable W₁ := integrable_energyDensity_weakStrainTensor lam₁ mu₁ U
  have hsplit := integral_add_compl e.isOpen_interior.measurableSet h₀
  have he := hU U
  have hcon (A B T : Tensor 3) :
      contract (A - B) T = contract A T - contract B T := by
    rw [sub_eq_add_neg, ← neg_one_smul ℝ B, contract_add_left, contract_smul_left]
    simp [sub_eq_add_neg]
  simp only [zero_add, sub_zero, hcon] at he
  have hpoint (lam mu : ℝ) (x : Vector 3) :
      contract (LinearElasticity.stress lam mu (weakStrainTensor U x)) (weakStrainTensor U x) =
        2 * W lam mu x := by
    unfold W
    rw [LinearElasticity.energyDensity_eq_half_stress_contract]
    ring
  simp only [hpoint] at he
  have hdiff : (∫ x in e.interior, 2 * W₀ x - 2 * W₁ x) =
      2 * (∫ x in e.interior, W₀ x) - 2 * (∫ x in e.interior, W₁ x) := by
    rw [integral_sub (h₀.integrableOn.const_mul 2) (h₁.integrableOn.const_mul 2)]
    simp only [integral_const_mul]
  change _ = (∫ x in e.interior, 2 * W₀ x - 2 * W₁ x) at he
  rw [hdiff] at he
  have hw : (∫ x, W₀ x) = lameForm strain div mu₀ lam₀ (U : G 3) U / 2 :=
    integral_energyDensity_weakStrainTensor lam₀ mu₀ U
  have hn₀ : 0 ≤ W₀ := fun _ => energyDensity_nonneg_of_physical lam₀ mu₀ hμ₀ hb₀ _
  have hn₁ : 0 ≤ W₁ := fun _ => energyDensity_nonneg_of_physical lam₁ mu₁ hμ₁ hb₁ _
  have ha : 0 ≤ ∫ x in e.interiorᶜ, W₀ x := integral_nonneg hn₀
  have hb : 0 ≤ ∫ x in e.interior, W₁ x := integral_nonneg hn₁
  have hza : (∫ x in e.interiorᶜ, W₀ x) = 0 := by linarith
  have hzb : (∫ x in e.interior, W₁ x) = 0 := by linarith
  have ha' := (integral_eq_zero_iff_of_nonneg hn₀ h₀.integrableOn).1 hza
  have hb' := (integral_eq_zero_iff_of_nonneg hn₁ h₁.integrableOn).1 hzb
  have hsym (x : Vector 3) : (weakStrainTensor U x).transpose = weakStrainTensor U x := by
    -- The equality of L² components supplies the same representative on both indices.
    ext i j
    change strain (U : G 3) j i x = strain (U : G 3) i j x
    rw [strain_apply, strain_apply, add_comm]
  have hzero : ∀ᵐ x ∂volume, weakStrainTensor U x = 0 := by
    filter_upwards [(ae_restrict_iff' e.isOpen_interior.measurableSet.compl).mp ha',
      (ae_restrict_iff' e.isOpen_interior.measurableSet).mp hb'] with x hx hy
    by_contra hne
    by_cases hin : x ∈ e.interior
    · exact ((LinearElasticity.energyPosDef3_iff lam₁ mu₁).mpr ⟨hμ₁, hb₁⟩
        _ (hsym x) hne).ne' (hy hin)
    · exact ((LinearElasticity.energyPosDef3_iff lam₀ mu₀).mpr ⟨hμ₀, hb₀⟩
        _ (hsym x) hne).ne' (hx hin)
  have hs : strain (U : G 3) = 0 := by
    apply WithLp.ofLp_injective
    funext i
    apply WithLp.ofLp_injective
    funext j
    apply Lp.ext
    filter_upwards [hzero, Lp.coeFn_zero ℝ 2 (volume : Measure (Vector 3))] with x hx hz
    exact (congrFun (congrFun hx i) j).trans hz.symm
  have hk := korn_first U.property
  rw [hs, norm_zero] at hk
  have hg : grad (U : G 3) = 0 := by
    have hn : ‖grad (U : G 3)‖ = 0 := by nlinarith
    exact norm_eq_zero.mp hn
  exact Subtype.ext (eq_zero_of_grad_eq_zero_wholeSpace U.property hg)

theorem integrableOn_stress_contract (e : Ellipsoid) (lam mu : ℝ)
    (A : Tensor 3) (U V : G 3) :
    IntegrableOn (fun x => contract (LinearElasticity.stress lam mu (A + weakStrainTensor U x))
      (weakStrainTensor V x)) e.interior := by
  let m := (volume : Measure (Vector 3)).restrict e.interior
  let : IsFiniteMeasure m := ⟨by
    change volume.restrict e.interior Set.univ < ⊤
    rw [Measure.restrict_apply_univ]
    exact e.volume_interior_lt_top⟩
  have hs (W : G 3) (i j : Fin 3) : MemLp (fun x => strain W i j x) 2 m :=
    (Lp.memLp _).mono_measure Measure.restrict_le_self
  have ha (i j : Fin 3) : MemLp (fun x => A i j + strain U i j x) 2 m :=
    (memLp_const _).add (hs U i j)
  have htr : MemLp (fun x => (A + weakStrainTensor U x).trace) 2 m :=
    memLp_finsetSum Finset.univ fun i _ => ha i i
  have hstress (i j : Fin 3) :
      MemLp (fun x => LinearElasticity.stress lam mu (A + weakStrainTensor U x) i j) 2 m := by
    have h : MemLp (fun x => (lam * (1 : Tensor 3) i j) *
        (A + weakStrainTensor U x).trace + (2 * mu) * (A i j + strain U i j x)) 2 m :=
      (htr.const_smul (lam * (1 : Tensor 3) i j)).add ((ha i j).const_smul (2 * mu))
    refine (memLp_congr_ae ?_).mp h
    filter_upwards [] with x
    change (lam * (1 : Tensor 3) i j) * (A + weakStrainTensor U x).trace +
      (2 * mu) * (A i j + strain U i j x) = _
    simp only [LinearElasticity.stress, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      weakStrainTensor, Matrix.of_apply]
    ring
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    (hstress i j).integrable_mul (hs V i j)

private theorem weakStrainTensor_sub_ae (U V : G 3) :
    weakStrainTensor (U - V) =ᵐ[volume] fun x => weakStrainTensor U x - weakStrainTensor V x := by
  have h (i j : Fin 3) :
      (strain (U - V) i j : Vector 3 → ℝ) =ᵐ[volume]
        fun x => strain U i j x - strain V i j x := by
    have he : strain (U - V) i j = strain U i j - strain V i j := by
      simpa only [strainComponent_apply] using map_sub (strainComponent i j) U V
    rw [he]
    exact Lp.coeFn_sub _ _
  filter_upwards [ae_all_iff.mpr (fun i => ae_all_iff.mpr (h i))] with x hx
  funext i j
  exact hx i j

/-- The full weak solution is unique under positive phase moduli. -/
theorem eq_of_inhomogeneousEquilibrium (e : Ellipsoid) (lam₀ mu₀ lam₁ mu₁ : ℝ)
    (hμ₀ : 0 < mu₀) (hb₀ : 0 < 3 * lam₀ + 2 * mu₀)
    (hμ₁ : 0 < mu₁) (hb₁ : 0 < 3 * lam₁ + 2 * mu₁)
    {remote transformation : Tensor 3} {U V : WholeSpaceDisplacement}
    (hU : IsInhomogeneousEquilibrium e lam₀ mu₀ lam₁ mu₁ remote transformation U)
    (hV : IsInhomogeneousEquilibrium e lam₀ mu₀ lam₁ mu₁ remote transformation V) : U = V := by
  let C := LinearElasticity.stiffness 3 lam₀ mu₀
  let D := LinearElasticity.stiffness 3 lam₁ mu₁
  let Δ (a b A : Tensor 3) := C (a + A) - D (a + A - b)
  have hΔ (a b A B : Tensor 3) : Δ a b A - Δ a b B = Δ 0 0 (A - B) := by
    simp only [Δ, map_zero, map_add, map_sub]
    abel
  have hcon (A B T : Tensor 3) :
      contract (A - B) T = contract A T - contract B T := by
    rw [sub_eq_add_neg, ← neg_one_smul ℝ B, contract_add_left, contract_smul_left]
    simp [sub_eq_add_neg]
  let Z : WholeSpaceDisplacement := U - V
  have hZ : IsInhomogeneousEquilibrium e lam₀ mu₀ lam₁ mu₁ 0 0 Z := by
    intro W
    let g (X : G 3) (x : Vector 3) :=
      contract (Δ remote transformation (weakStrainTensor X x)) (weakStrainTensor W x)
    have hg (X : G 3) : IntegrableOn (g X) e.interior := by
      have he (x : Vector 3) : g X x =
          contract (C (remote + weakStrainTensor X x)) (weakStrainTensor W x) -
            contract (D ((remote - transformation) + weakStrainTensor X x))
              (weakStrainTensor W x) := by
        dsimp only [g, Δ]
        rw [hcon, show remote + weakStrainTensor X x - transformation =
          (remote - transformation) + weakStrainTensor X x by abel]
      exact ((integrableOn_stress_contract e lam₀ mu₀ remote X W).sub
        (integrableOn_stress_contract e lam₁ mu₁ (remote - transformation) X W)).congr_fun
          (fun x _ => (he x).symm) e.isOpen_interior.measurableSet
    change lameForm strain div mu₀ lam₀ ((U : G 3) - (V : G 3)) W =
      ∫ x in e.interior, contract (Δ 0 0 (weakStrainTensor ((U : G 3) - (V : G 3)) x))
        (weakStrainTensor W x)
    rw [map_sub, sub_apply, hU W, hV W]
    change (∫ x in e.interior, g U x) - (∫ x in e.interior, g V x) = _
    rw [← integral_sub (hg U) (hg V)]
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae (weakStrainTensor_sub_ae (U : G 3) V)] with x hx
    change g U x - g V x = _
    rw [hx, ← hΔ, hcon]
  exact sub_eq_zero.mp (eq_zero_of_inhomogeneousEquilibrium_zero e lam₀ mu₀ lam₁ mu₁
    hμ₀ hb₀ hμ₁ hb₁ Z hZ)

/-- The total strain includes the prescribed affine far-field displacement. -/
noncomputable def inhomogeneousTotalStrain (remote : Tensor 3)
    (U : WholeSpaceDisplacement) (x : Vector 3) : Tensor 3 :=
  remote + weakStrainTensor U x

/-- Piecewise constitutive stress, including transformation strain in the
inclusion and the uniform background in both phases. -/
noncomputable def inhomogeneousStress (e : Ellipsoid) (lam₀ mu₀ lam₁ mu₁ : ℝ)
    (remote transformation : Tensor 3) (U : WholeSpaceDisplacement)
    (x : Vector 3) : Tensor 3 := by
  classical
  exact if x ∈ e.interior then LinearElasticity.stress lam₁ mu₁
    (inhomogeneousTotalStrain remote U x - transformation)
  else LinearElasticity.stress lam₀ mu₀ (inhomogeneousTotalStrain remote U x)

/-- An ellipsoidal inhomogeneity in a uniform far field has a unique
whole-space weak perturbation. The equivalent eigenstrain gives uniform
total strain and stress inside the inclusion. -/
theorem inhomogeneousInclusion (e : Ellipsoid) (lam₀ mu₀ lam₁ mu₁ : ℝ)
    (hμ₀ : 0 < mu₀) (hb₀ : 0 < 3 * lam₀ + 2 * mu₀)
    (hμ₁ : 0 < mu₁) (hb₁ : 0 < 3 * lam₁ + 2 * mu₁)
    (remote transformation : Tensor 3) (hr : remote.transpose = remote)
    (ht : transformation.transpose = transformation) :
    ∃ (Q : symmetricTensors) (U : WholeSpaceDisplacement),
      MatchesInteriorStress e lam₀ mu₀ lam₁ mu₁ remote transformation Q ∧
      (∀ P : symmetricTensors,
        MatchesInteriorStress e lam₀ mu₀ lam₁ mu₁ remote transformation P → P = Q) ∧
      IsInhomogeneousEquilibrium e lam₀ mu₀ lam₁ mu₁ remote transformation U ∧
      (∀ V, IsInhomogeneousEquilibrium e lam₀ mu₀ lam₁ mu₁ remote transformation V → V = U) ∧
      (inhomogeneousTotalStrain remote U =ᵐ[volume.restrict e.interior]
        fun _ => remote + angularEshelby e lam₀ mu₀ Q) ∧
      (inhomogeneousStress e lam₀ mu₀ lam₁ mu₁ remote transformation U =ᵐ[
        volume.restrict e.interior] fun _ =>
          LinearElasticity.stress lam₁ mu₁ (remote + angularEshelby e lam₀ mu₀ Q - transformation)) := by
  obtain ⟨Q, hQ, hQu⟩ := existsUnique_matchesInteriorStress e lam₀ mu₀ lam₁ mu₁
    hμ₀ hb₀ hμ₁ hb₁ remote transformation hr ht
  have hLong : lam₀ + 2 * mu₀ ≠ 0 := by linarith
  let U := fourierEigenstrainDisplacement e lam₀ mu₀ Q hμ₀.ne' hLong
  have hU : IsInhomogeneousEquilibrium e lam₀ mu₀ lam₁ mu₁ remote transformation U :=
    isInhomogeneousEquilibrium_of_matchesInteriorStress e lam₀ mu₀ lam₁ mu₁
      remote transformation Q Q.property hμ₀ hb₀ hQ
  refine ⟨Q, U, hQ, hQu, hU, fun V hV => eq_of_inhomogeneousEquilibrium e lam₀ mu₀ lam₁ mu₁
    hμ₀ hb₀ hμ₁ hb₁ hV hU, ?_, ?_⟩
  · have h (i j : Fin 3) := strain_fourierEigenstrainDisplacement_ae e lam₀ mu₀ Q hμ₀ hb₀ i j
    filter_upwards [ae_all_iff.mpr (fun i => ae_all_iff.mpr (h i))] with x hx
    have he : weakStrainTensor U x = angularEshelby e lam₀ mu₀ Q := by
      funext i j
      exact hx i j
    rw [inhomogeneousTotalStrain, he]
  · have h (i j : Fin 3) := strain_fourierEigenstrainDisplacement_ae e lam₀ mu₀ Q hμ₀ hb₀ i j
    filter_upwards [ae_all_iff.mpr (fun i => ae_all_iff.mpr (h i)),
      ae_restrict_mem e.isOpen_interior.measurableSet] with x hx hm
    have he : weakStrainTensor U x = angularEshelby e lam₀ mu₀ Q := by
      funext i j
      exact hx i j
    rw [inhomogeneousStress, ite_eq_left hm, inhomogeneousTotalStrain, he]

/-- A prescribed uniform remote stress determines the symmetric background
strain through the matrix compliance, and then a unique localized weak
perturbation through the equivalent inclusion equation. -/
theorem inhomogeneousInclusion_of_remoteStress (e : Ellipsoid) (lam₀ mu₀ lam₁ mu₁ : ℝ)
    (hμ₀ : 0 < mu₀) (hb₀ : 0 < 3 * lam₀ + 2 * mu₀)
    (hμ₁ : 0 < mu₁) (hb₁ : 0 < 3 * lam₁ + 2 * mu₁)
    (σ transformation : Tensor 3) (hσ : σ.transpose = σ)
    (ht : transformation.transpose = transformation) :
    let remote := LinearElasticity.compliance lam₀ mu₀ σ
    LinearElasticity.stress lam₀ mu₀ remote = σ ∧
    ∃ (Q : symmetricTensors) (U : WholeSpaceDisplacement),
      MatchesInteriorStress e lam₀ mu₀ lam₁ mu₁ remote transformation Q ∧
      IsInhomogeneousEquilibrium e lam₀ mu₀ lam₁ mu₁ remote transformation U ∧
      (∀ V, IsInhomogeneousEquilibrium e lam₀ mu₀ lam₁ mu₁ remote transformation V → V = U) ∧
      (inhomogeneousStress e lam₀ mu₀ lam₁ mu₁ remote transformation U =ᵐ[
        volume.restrict e.interior] fun _ =>
          LinearElasticity.stress lam₁ mu₁
            (remote + angularEshelby e lam₀ mu₀ Q - transformation)) := by
  intro remote
  have hr : remote.transpose = remote := by
    simp only [remote, LinearElasticity.compliance, Matrix.transpose_smul, Matrix.transpose_sub,
      Matrix.transpose_one, hσ]
  refine ⟨LinearElasticity.stress_compliance lam₀ mu₀ σ hμ₀.ne' (by simpa using hb₀.ne'), ?_⟩
  obtain ⟨Q, U, hQ, _, hU, huniq, _, hstress⟩ := inhomogeneousInclusion
    e lam₀ mu₀ lam₁ mu₁ hμ₀ hb₀ hμ₁ hb₁ remote transformation hr ht
  exact ⟨Q, U, hQ, hU, huniq, hstress⟩

end LeanSolid.Elastostatics.Eshelby
