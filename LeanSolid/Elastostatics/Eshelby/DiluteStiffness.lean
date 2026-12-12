module

public import LeanSolid.Elastostatics.Eshelby.InhomogeneousEnergy

/-! # Single-inclusion coefficient for dilute stiffness -/

@[expose] public section

namespace LeanSolid.Elastostatics.Eshelby

open LeanSolid.Math MeasureTheory Sobolev Filter
open scoped Topology

/-- Isotropic stiffness acting on the symmetric strain space. -/
noncomputable def symmetricStiffness (lam mu : ℝ) : symmetricTensors →ₗ[ℝ] symmetricTensors :=
  ((LinearElasticity.stiffness 3 lam mu).comp symmetricTensors.subtype).codRestrict
    symmetricTensors (fun P => LinearElasticity.stress_transpose _ _ _ P.property)

/-- Linear equivalent-strain response to a remote strain with no
prescribed transformation strain. -/
noncomputable def equivalentStrainResponse (e : Ellipsoid) (lam₀ mu₀ lam₁ mu₁ : ℝ)
    (hμ₀ : 0 < mu₀) (hb₀ : 0 < 3 * lam₀ + 2 * mu₀)
    (hμ₁ : 0 < mu₁) (hb₁ : 0 < 3 * lam₁ + 2 * mu₁) :
    symmetricTensors →ₗ[ℝ] symmetricTensors :=
  (LinearEquiv.ofBijective _ (bijective_symmetricMatchingOperator e lam₀ mu₀ lam₁ mu₁
    hμ₀ hb₀ hμ₁ hb₁)).symm.toLinearMap.comp
      (symmetricStiffness lam₀ mu₀ - symmetricStiffness lam₁ mu₁)

theorem equivalentStrainResponse_matches (e : Ellipsoid) (lam₀ mu₀ lam₁ mu₁ : ℝ)
    (hμ₀ : 0 < mu₀) (hb₀ : 0 < 3 * lam₀ + 2 * mu₀)
    (hμ₁ : 0 < mu₁) (hb₁ : 0 < 3 * lam₁ + 2 * mu₁) (P : symmetricTensors) :
    MatchesInteriorStress e lam₀ mu₀ lam₁ mu₁ P 0
      (equivalentStrainResponse e lam₀ mu₀ lam₁ mu₁ hμ₀ hb₀ hμ₁ hb₁ P) := by
  apply (matchesInteriorStress_iff_matchingOperator ..).mpr
  rw [sub_zero]
  let E := LinearEquiv.ofBijective _ (bijective_symmetricMatchingOperator e lam₀ mu₀ lam₁ mu₁
    hμ₀ hb₀ hμ₁ hb₁)
  exact congrArg Subtype.val
    (E.apply_symm_apply ((symmetricStiffness lam₀ mu₀ - symmetricStiffness lam₁ mu₁) P))

/-- The stress contrast per unit inclusion volume for the isolated
ellipsoid, used as the coefficient in the dilute stiffness law. -/
noncomputable def diluteStiffnessIncrement (e : Ellipsoid) (lam₀ mu₀ lam₁ mu₁ : ℝ)
    (hμ₀ : 0 < mu₀) (hb₀ : 0 < 3 * lam₀ + 2 * mu₀)
    (hμ₁ : 0 < mu₁) (hb₁ : 0 < 3 * lam₁ + 2 * mu₁) :
    symmetricTensors →ₗ[ℝ] symmetricTensors :=
  -(symmetricStiffness lam₀ mu₀).comp
    (equivalentStrainResponse e lam₀ mu₀ lam₁ mu₁ hμ₀ hb₀ hμ₁ hb₁)

/-- The coefficient is the difference between inclusion and matrix
stress evaluated at the same total interior strain. -/
theorem diluteStiffnessIncrement_eq_stressContrast (e : Ellipsoid) (lam₀ mu₀ lam₁ mu₁ : ℝ)
    (hμ₀ : 0 < mu₀) (hb₀ : 0 < 3 * lam₀ + 2 * mu₀)
    (hμ₁ : 0 < mu₁) (hb₁ : 0 < 3 * lam₁ + 2 * mu₁) (P : symmetricTensors) :
    let Q := equivalentStrainResponse e lam₀ mu₀ lam₁ mu₁ hμ₀ hb₀ hμ₁ hb₁ P
    let A := (P : Tensor 3) + angularEshelby e lam₀ mu₀ Q
    (diluteStiffnessIncrement e lam₀ mu₀ lam₁ mu₁ hμ₀ hb₀ hμ₁ hb₁ P : Tensor 3) =
      LinearElasticity.stress lam₁ mu₁ A - LinearElasticity.stress lam₀ mu₀ A := by
  intro Q A
  have h := equivalentStrainResponse_matches e lam₀ mu₀ lam₁ mu₁ hμ₀ hb₀ hμ₁ hb₁ P
  change LinearElasticity.stiffness 3 lam₀ mu₀ (A - (Q : Tensor 3)) =
    LinearElasticity.stiffness 3 lam₁ mu₁ (A - 0) at h
  rw [sub_zero, map_sub] at h
  change -(LinearElasticity.stiffness 3 lam₀ mu₀) Q =
    (LinearElasticity.stiffness 3 lam₁ mu₁) A - (LinearElasticity.stiffness 3 lam₀ mu₀) A
  rw [← h]
  abel

theorem diluteStiffnessIncrement_apply (e : Ellipsoid) (lam₀ mu₀ lam₁ mu₁ : ℝ)
    (hμ₀ : 0 < mu₀) (hb₀ : 0 < 3 * lam₀ + 2 * mu₀)
    (hμ₁ : 0 < mu₁) (hb₁ : 0 < 3 * lam₁ + 2 * mu₁) (P : symmetricTensors) :
    (diluteStiffnessIncrement e lam₀ mu₀ lam₁ mu₁ hμ₀ hb₀ hμ₁ hb₁ P : Tensor 3) =
      -LinearElasticity.stress lam₀ mu₀
        (equivalentStrainResponse e lam₀ mu₀ lam₁ mu₁ hμ₀ hb₀ hμ₁ hb₁ P : Tensor 3) := rfl

/-- The isolated-inclusion energy per unit inclusion volume is the
quadratic energy associated with the dilute stiffness increment. -/
theorem inhomogeneousInteractionEnergy_eq_diluteStiffness (e : Ellipsoid) (lam₀ mu₀ lam₁ mu₁ : ℝ)
    (hμ₀ : 0 < mu₀) (hb₀ : 0 < 3 * lam₀ + 2 * mu₀)
    (hμ₁ : 0 < mu₁) (hb₁ : 0 < 3 * lam₁ + 2 * mu₁) (P : symmetricTensors) :
    let Q := equivalentStrainResponse e lam₀ mu₀ lam₁ mu₁ hμ₀ hb₀ hμ₁ hb₁ P
    inhomogeneousRemoteStressPotential e lam₀ mu₀ lam₁ mu₁ P 0
        (fourierEigenstrainDisplacement e lam₀ mu₀ Q hμ₀.ne' (by linarith)) =
      volume.real e.interior / 2 *
        contract (diluteStiffnessIncrement e lam₀ mu₀ lam₁ mu₁ hμ₀ hb₀ hμ₁ hb₁ P : Tensor 3)
          (P : Tensor 3) := by
  intro Q
  calc
    _ = -volume.real e.interior / 2 *
        contract (LinearElasticity.stress lam₀ mu₀ (P : Tensor 3)) (Q : Tensor 3) :=
      inhomogeneousInteractionEnergy_fourier e lam₀ mu₀ lam₁ mu₁ P Q Q.property hμ₀ hb₀
        (equivalentStrainResponse_matches e lam₀ mu₀ lam₁ mu₁ hμ₀ hb₀ hμ₁ hb₁ P)
    _ = _ := by
      rw [diluteStiffnessIncrement_apply]
      change _ = volume.real e.interior / 2 *
        contract (-LinearElasticity.stress lam₀ mu₀ (Q : Tensor 3)) (P : Tensor 3)
      rw [← neg_one_smul ℝ (LinearElasticity.stress lam₀ mu₀ (Q : Tensor 3)), contract_smul_left,
        LinearElasticity.stress_contract_comm lam₀ mu₀ (Q : Tensor 3) (P : Tensor 3)]
      ring

/-- With one ellipsoid in an expanding body and affine boundary data,
the change in average stored energy divided by inclusion volume
fraction converges to the quadratic pairing of the dilute stiffness
increment with the prescribed strain. -/
theorem tendsto_singleInclusion_diluteEnergy (e : Ellipsoid) (lam₀ mu₀ lam₁ mu₁ : ℝ)
    (hμ₀ : 0 < mu₀) (hb₀ : 0 < 3 * lam₀ + 2 * mu₀)
    (hμ₁ : 0 < mu₁) (hb₁ : 0 < 3 * lam₁ + 2 * mu₁) (P : symmetricTensors)
    (u : ∀ r : ℝ, H10 (Metric.ball (0 : Vector 3) r))
    (hu : ∀ r (V : H10 (Metric.ball (0 : Vector 3) r)),
      inhomogeneousLameForm e lam₀ mu₀ lam₁ mu₁ (u r : G 3) V =
        inhomogeneousLoad e lam₀ mu₀ lam₁ mu₁ P 0 V) :
    let embed (r : ℝ) : WholeSpaceDisplacement :=
      ⟨u r, H10_mono (Set.subset_univ _) (u r).property⟩
    Tendsto (fun r =>
      let body := Metric.ball (0 : Vector 3) r
      ((∫ x in body, inhomogeneousStoredEnergyIncrement e lam₀ mu₀ lam₁ mu₁ P 0 (embed r) x) /
        volume.real body) / (volume.real e.interior / volume.real body)) atTop
      (𝓝 (contract
        (diluteStiffnessIncrement e lam₀ mu₀ lam₁ mu₁ hμ₀ hb₀ hμ₁ hb₁ P : Tensor 3) (P : Tensor 3) / 2)) := by
  intro embed
  let Q := equivalentStrainResponse e lam₀ mu₀ lam₁ mu₁ hμ₀ hb₀ hμ₁ hb₁ P
  let U := fourierEigenstrainDisplacement e lam₀ mu₀ Q hμ₀.ne'
    (show lam₀ + 2 * mu₀ ≠ 0 by linarith)
  let v := volume.real e.interior
  let increment := contract
    (diluteStiffnessIncrement e lam₀ mu₀ lam₁ mu₁ hμ₀ hb₀ hμ₁ hb₁ P : Tensor 3) (P : Tensor 3)
  let energy (r : ℝ) := ∫ x in Metric.ball (0 : Vector 3) r,
    inhomogeneousStoredEnergyIncrement e lam₀ mu₀ lam₁ mu₁ P 0 (embed r) x
  have hv : v ≠ 0 :=
    (ENNReal.toReal_pos
      (e.isOpen_interior.measure_pos volume ⟨e.center, e.center_mem_interior⟩).ne'
      e.volume_interior_lt_top.ne).ne'
  have hmatch : MatchesInteriorStress e lam₀ mu₀ lam₁ mu₁ P 0 Q :=
    equivalentStrainResponse_matches e lam₀ mu₀ lam₁ mu₁ hμ₀ hb₀ hμ₁ hb₁ P
  have henergy : Tendsto energy atTop (𝓝 (inhomogeneousRemoteStressPotential e lam₀ mu₀ lam₁ mu₁ P 0 U)) := by
    have h := tendsto_inhomogeneousDirichletStoredEnergy e lam₀ mu₀ lam₁ mu₁
      P 0 Q hμ₀ hb₀ hμ₁ hb₁ Q.property hmatch u hu
    have he := inhomogeneousRemoteStressPotential_fourier e lam₀ mu₀ lam₁ mu₁
      P 0 Q Q.property hμ₀ hb₀ hmatch
    exact he.symm ▸ h
  have heq : inhomogeneousRemoteStressPotential e lam₀ mu₀ lam₁ mu₁ P 0 U =
      v / 2 * increment :=
    inhomogeneousInteractionEnergy_eq_diluteStiffness e lam₀ mu₀ lam₁ mu₁ hμ₀ hb₀ hμ₁ hb₁ P
  have hlimit := henergy.div_const v
  rw [heq, show v / 2 * increment / v = increment / 2 by field_simp] at hlimit
  apply hlimit.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  let body := Metric.ball (0 : Vector 3) r
  have hn : volume.real body ≠ 0 :=
    (ENNReal.toReal_pos (Metric.isOpen_ball.measure_pos volume
      ⟨0, Metric.mem_ball_self hr⟩).ne' Metric.isBounded_ball.measure_lt_top.ne).ne'
  change energy r / v = (energy r / volume.real body) / (v / volume.real body)
  field_simp

/-- The volume fraction in the single-inclusion exhaustion tends to zero. -/
theorem tendsto_singleInclusion_volumeFraction (e : Ellipsoid) :
    Tendsto (fun r : ℝ => volume.real e.interior /
      volume.real (Metric.ball (0 : Vector 3) r)) atTop (𝓝 0) := by
  let v := volume.real e.interior
  have hi : Tendsto (fun r : ℝ => r⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have ht : Tendsto (fun r : ℝ => (v / 8) * (r⁻¹) ^ 3) atTop (𝓝 0) := by
    simpa only [zero_pow (by decide : (3 : ℕ) ≠ 0), mul_zero] using (hi.pow 3).const_mul (v / 8)
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  have hv : volume.real (Metric.ball (0 : Vector 3) r) = (2 * r) ^ 3 := by
    unfold Measure.real
    rw [volume_pi_ball _ hr]
    simp [Real.volume_ball, hr.le]
  rw [hv]
  change (v / 8) * (r⁻¹) ^ 3 = v / (2 * r) ^ 3
  field_simp [hr.ne']
  ring

/-- Testing the finite-body stress increment against a constant tensor
leaves only the constitutive contrast on the inclusion. The matrix
strain increment integrates to zero by the prescribed displacement. -/
theorem integral_inhomogeneousStress_sub_background (e : Ellipsoid)
    (lam₀ mu₀ lam₁ mu₁ : ℝ) (remote transformation T : Tensor 3)
    {Ω : Set (Vector 3)} (hΩ : MeasurableSet Ω) (hbounded : Bornology.IsBounded Ω)
    (hsub : e.interior ⊆ Ω) (u : H10 Ω) :
    let U : WholeSpaceDisplacement := ⟨u, H10_mono (Set.subset_univ _) u.property⟩
    (∫ x in Ω, contract (inhomogeneousStress e lam₀ mu₀ lam₁ mu₁ remote transformation U x -
      LinearElasticity.stress lam₀ mu₀ remote) T) =
    ∫ x in e.interior, contract
      (LinearElasticity.stress lam₁ mu₁ (inhomogeneousTotalStrain remote U x - transformation) -
        LinearElasticity.stress lam₀ mu₀ (inhomogeneousTotalStrain remote U x)) T := by
  classical
  intro U
  let C := LinearElasticity.stiffness 3 lam₀ mu₀
  let D := LinearElasticity.stiffness 3 lam₁ mu₁
  let S (x : Vector 3) := weakStrainTensor U x
  let f (x : Vector 3) := contract (C T) (S x)
  let g (x : Vector 3) := contract (D (remote + S x - transformation) - C (remote + S x)) T
  have hC (A : Tensor 3) : contract (C A) T = contract (C T) A :=
    LinearElasticity.stress_contract_comm lam₀ mu₀ A T
  have hD (A : Tensor 3) : contract (D A) T = contract (D T) A :=
    LinearElasticity.stress_contract_comm lam₁ mu₁ A T
  have hsubcon (A B : Tensor 3) : contract (A - B) T = contract A T - contract B T := by
    rw [sub_eq_add_neg, ← neg_one_smul ℝ B, contract_add_left, contract_smul_left]
    ring
  have hp (x : Vector 3) :
      contract (inhomogeneousStress e lam₀ mu₀ lam₁ mu₁ remote transformation U x -
        LinearElasticity.stress lam₀ mu₀ remote) T =
      f x + e.interior.indicator g x := by
    unfold inhomogeneousStress inhomogeneousTotalStrain
    by_cases hx : x ∈ e.interior
    · rw [ite_eq_left hx, Set.indicator_of_mem hx]
      change contract (D (remote + S x - transformation) - C remote) T = _
      rw [hsubcon]
      unfold f g
      rw [hsubcon, map_add C, contract_add_left, hC (S x)]
      ring
    · rw [ite_eq_right hx, Set.indicator_of_notMem hx, add_zero]
      change contract (C (remote + S x) - C remote) T = _
      rw [map_add, add_sub_cancel_left]
      exact LinearElasticity.stress_contract_comm lam₀ mu₀ _ _
  have hi (s : Set (Vector 3)) (hs : volume s ≠ ⊤) (σ : Tensor 3) :
      IntegrableOn (fun x => contract σ (S x)) s := by
    unfold contract S weakStrainTensor
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      (integrableOn_Lp_of_measure_ne_top (strain (U : G 3) i j) (by norm_num) hs).const_mul _
  have hf : IntegrableOn f Ω := hi Ω hbounded.measure_lt_top.ne _
  have hg : IntegrableOn g e.interior := by
    have hshift (X : Tensor 3) : remote + X - transformation = (remote - transformation) + X := by
      abel
    have hconst (A : Tensor 3) :
        IntegrableOn (fun _ : Vector 3 => contract A T) e.interior :=
      integrableOn_const (hs := e.volume_interior_lt_top.ne)
    unfold g
    simp only [hshift, map_add, hsubcon, contract_add_left]
    simp_rw [fun x => hD (S x), fun x => hC (S x)]
    exact ((hconst _).add (hi e.interior e.volume_interior_lt_top.ne (D T))).sub
      ((hconst _).add (hi e.interior e.volume_interior_lt_top.ne (C T)))
  have hgΩ : IntegrableOn (e.interior.indicator g) Ω :=
    (hg.integrable_indicator e.isOpen_interior.measurableSet).integrableOn
  have hfzero : (∫ x in Ω, f x) = 0 :=
    integral_constantStress_work_H10 hΩ hbounded (C T) u
  simp_rw [hp]
  rw [integral_add hf hgΩ, hfzero, zero_add,
    integral_indicator e.isOpen_interior.measurableSet, Measure.restrict_restrict
      e.isOpen_interior.measurableSet, Set.inter_eq_left.mpr hsub]
  rfl

/-- In affine displacement control, the finite-body average stress
increment divided by inclusion volume fraction converges to the
single-inclusion stiffness increment, paired with any constant tensor. -/
theorem tendsto_singleInclusion_diluteStress (e : Ellipsoid) (lam₀ mu₀ lam₁ mu₁ : ℝ)
    (hμ₀ : 0 < mu₀) (hb₀ : 0 < 3 * lam₀ + 2 * mu₀)
    (hμ₁ : 0 < mu₁) (hb₁ : 0 < 3 * lam₁ + 2 * mu₁) (P : symmetricTensors) (T : Tensor 3)
    (u : ∀ r : ℝ, H10 (Metric.ball (0 : Vector 3) r))
    (hu : ∀ r (V : H10 (Metric.ball (0 : Vector 3) r)),
      inhomogeneousLameForm e lam₀ mu₀ lam₁ mu₁ (u r : G 3) V =
        inhomogeneousLoad e lam₀ mu₀ lam₁ mu₁ P 0 V) :
    let embed (r : ℝ) : WholeSpaceDisplacement :=
      ⟨u r, H10_mono (Set.subset_univ _) (u r).property⟩
    Tendsto (fun r =>
      let body := Metric.ball (0 : Vector 3) r
      ((∫ x in body, contract (inhomogeneousStress e lam₀ mu₀ lam₁ mu₁ P 0 (embed r) x -
        LinearElasticity.stress lam₀ mu₀ P) T) / volume.real body) /
          (volume.real e.interior / volume.real body)) atTop
      (𝓝 (contract
        (diluteStiffnessIncrement e lam₀ mu₀ lam₁ mu₁ hμ₀ hb₀ hμ₁ hb₁ P : Tensor 3) T)) := by
  intro embed
  let Q := equivalentStrainResponse e lam₀ mu₀ lam₁ mu₁ hμ₀ hb₀ hμ₁ hb₁ P
  let S := angularEshelby e lam₀ mu₀ (Q : Tensor 3)
  let v := volume.real e.interior
  let C := LinearElasticity.stiffness 3 lam₀ mu₀
  let D := LinearElasticity.stiffness 3 lam₁ mu₁
  let a := contract (D P - C P) T
  let σ := D T - C T
  have hmatch : MatchesInteriorStress e lam₀ mu₀ lam₁ mu₁ P 0 Q :=
    equivalentStrainResponse_matches e lam₀ mu₀ lam₁ mu₁ hμ₀ hb₀ hμ₁ hb₁ P
  have hcomponents (i j : Fin 3) :=
    tendsto_inhomogeneousDirichletInteriorStrainIntegral e lam₀ mu₀ lam₁ mu₁
      P 0 Q hμ₀ hb₀ hμ₁ hb₁ Q.property hmatch u hu i j
  have hsum : Tendsto (fun r => polarizationLoad e σ (u r : G 3)) atTop
      (𝓝 (v * contract σ S)) := by
    simp_rw [polarizationLoad_eq_contract_integral]
    unfold contract
    have h := tendsto_finsetSum (Finset.univ : Finset (Fin 3)) fun i _ =>
      tendsto_finsetSum (Finset.univ : Finset (Fin 3)) fun j _ =>
        (hcomponents i j).const_mul (σ i j)
    change Tendsto (fun r => ∑ i, ∑ j, σ i j * ∫ x in e.interior, strain (u r : G 3) i j x)
      atTop (𝓝 (∑ i, ∑ j, σ i j * (v * S i j))) at h
    simpa only [Finset.mul_sum, mul_left_comm] using h
  have hvol : v ≠ 0 :=
    (ENNReal.toReal_pos
      (e.isOpen_interior.measure_pos volume ⟨e.center, e.center_mem_interior⟩).ne'
      e.volume_interior_lt_top.ne).ne'
  have hsubcon (A B R : Tensor 3) : contract (A - B) R = contract A R - contract B R := by
    rw [sub_eq_add_neg, ← neg_one_smul ℝ B, contract_add_left, contract_smul_left]
    ring
  have hpoint (X : Tensor 3) :
      contract (D ((P : Tensor 3) + X) - C ((P : Tensor 3) + X)) T = a + contract σ X := by
    unfold a σ
    rw [map_add D, map_add C, hsubcon, hsubcon, hsubcon, contract_add_left, contract_add_left]
    have hc : contract (C X) T = contract (C T) X :=
      LinearElasticity.stress_contract_comm lam₀ mu₀ X T
    have hd : contract (D X) T = contract (D T) X :=
      LinearElasticity.stress_contract_comm lam₁ mu₁ X T
    rw [hc, hd]
    ring
  have hval : contract
      (diluteStiffnessIncrement e lam₀ mu₀ lam₁ mu₁ hμ₀ hb₀ hμ₁ hb₁ P : Tensor 3) T =
      a + contract σ S := by
    rw [diluteStiffnessIncrement_eq_stressContrast]
    exact hpoint S
  have hlimit := (tendsto_const_nhds (x := v * a) (f := atTop)).add hsum |>.div_const v
  rw [show (v * a + v * contract σ S) / v = a + contract σ S by field_simp, ← hval] at hlimit
  apply hlimit.congr'
  obtain ⟨R, _, hR⟩ := e.isBounded_interior.subset_ball_lt 0 (0 : Vector 3)
  filter_upwards [eventually_ge_atTop R, eventually_gt_atTop (0 : ℝ)] with r hr hrpos
  let body := Metric.ball (0 : Vector 3) r
  have hn : volume.real body ≠ 0 :=
    (ENNReal.toReal_pos (Metric.isOpen_ball.measure_pos volume
      ⟨0, Metric.mem_ball_self hrpos⟩).ne' Metric.isBounded_ball.measure_lt_top.ne).ne'
  have hI := integral_inhomogeneousStress_sub_background e lam₀ mu₀ lam₁ mu₁ P 0 T
    Metric.isOpen_ball.measurableSet Metric.isBounded_ball (hR.trans (Metric.ball_subset_ball hr)) (u r)
  change (∫ x in body, contract (inhomogeneousStress e lam₀ mu₀ lam₁ mu₁ P 0 (embed r) x -
    C P) T) = ∫ x in e.interior, contract
      (D (inhomogeneousTotalStrain P (embed r) x - 0) -
        C (inhomogeneousTotalStrain P (embed r) x)) T at hI
  change (v * a + polarizationLoad e σ (u r : G 3)) / v =
    ((∫ x in body, contract (inhomogeneousStress e lam₀ mu₀ lam₁ mu₁ P 0 (embed r) x - C P) T) /
      volume.real body) / (v / volume.real body)
  rw [hI]
  simp only [inhomogeneousTotalStrain, sub_zero]
  change _ = ((∫ x in e.interior, contract (D ((P : Tensor 3) + weakStrainTensor (embed r) x) -
    C ((P : Tensor 3) + weakStrainTensor (embed r) x)) T) / volume.real body) /
      (v / volume.real body)
  simp_rw [hpoint]
  have hi : IntegrableOn (fun x => contract σ (weakStrainTensor (embed r) x)) e.interior := by
    unfold contract weakStrainTensor
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      (integrableOn_Lp_of_measure_ne_top (strain (u r : G 3) i j) (by norm_num)
        e.volume_interior_lt_top.ne).const_mul _
  rw [integral_add (integrableOn_const (hs := e.volume_interior_lt_top.ne)) hi,
    integral_const, measureReal_restrict_apply_univ, smul_eq_mul]
  have hwork : (∫ x in e.interior, contract σ (weakStrainTensor (embed r) x)) =
      polarizationLoad e σ (u r : G 3) := (polarizationLoad_apply _ _ _).symm
  rw [hwork]
  field_simp
  change v * a + polarizationLoad e σ (u r : G 3) =
    a * v + polarizationLoad e σ (u r : G 3)
  rw [mul_comm v a]

end LeanSolid.Elastostatics.Eshelby
