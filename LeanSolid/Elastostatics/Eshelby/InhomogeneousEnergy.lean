module

public import LeanSolid.Elastostatics.Eshelby.EquivalentInclusion
public import LeanSolid.Elastostatics.Sobolev.SchwartzGraph
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Tactic.Ring

/-! # Energy of an ellipsoidal inhomogeneity under prescribed remote stress -/

@[expose] public section

namespace LeanSolid.Elastostatics.Eshelby

open LeanSolid.Math MeasureTheory Sobolev
open scoped SchwartzMap LineDeriv Topology

/-- The finite potential under prescribed remote stress. In the matrix, subtracting
the background energy and the external work leaves the energy of the strain
increment. The inclusion contributes the local change in constitutive energy. -/
noncomputable def inhomogeneousRemoteStressPotential (e : Ellipsoid)
    (lam₀ mu₀ lam₁ mu₁ : ℝ) (remote transformation : Tensor 3)
    (U : WholeSpaceDisplacement) : ℝ :=
  (∫ x, LinearElasticity.energyDensity lam₀ mu₀ (weakStrainTensor U x)) +
  ∫ x in e.interior,
    LinearElasticity.energyDensity lam₁ mu₁ (inhomogeneousTotalStrain remote U x - transformation) -
      LinearElasticity.energyDensity lam₀ mu₀ (inhomogeneousTotalStrain remote U x)

/-- The loading potential for the equivalent-inclusion solution, with both a
stiffness contrast and a prescribed stress-free strain. For zero transformation
strain this gives the interaction energy of the inhomogeneity and remote stress. -/
theorem inhomogeneousRemoteStressPotential_fourier (e : Ellipsoid)
    (lam₀ mu₀ lam₁ mu₁ : ℝ) (remote transformation Q : Tensor 3)
    (hQ : Q.transpose = Q) (hμ : 0 < mu₀) (hb : 0 < 3 * lam₀ + 2 * mu₀)
    (hm : MatchesInteriorStress e lam₀ mu₀ lam₁ mu₁ remote transformation Q) :
    let hLong : lam₀ + 2 * mu₀ ≠ 0 := by linarith
    let U := fourierEigenstrainDisplacement e lam₀ mu₀ Q hμ.ne' hLong
    let A := remote + angularEshelby e lam₀ mu₀ Q
    inhomogeneousRemoteStressPotential e lam₀ mu₀ lam₁ mu₁ remote transformation U =
      -volume.real e.interior / 2 *
        (contract (LinearElasticity.stress lam₀ mu₀ remote) Q +
          contract (LinearElasticity.stress lam₁ mu₁ (A - transformation)) transformation) := by
  intro hLong U A
  let S := angularEshelby e lam₀ mu₀ Q
  let W₀ := LinearElasticity.energyDensity (n := 3) lam₀ mu₀
  let W₁ := LinearElasticity.energyDensity (n := 3) lam₁ mu₁
  have hA : inhomogeneousTotalStrain remote U =ᵐ[volume.restrict e.interior] fun _ => A := by
    have h (i j : Fin 3) := strain_fourierEigenstrainDisplacement_ae e lam₀ mu₀ Q hμ hb i j
    filter_upwards [ae_all_iff.mpr (fun i => ae_all_iff.mpr (h i))] with x hx
    have he : weakStrainTensor U x = S := by
      funext i j
      exact hx i j
    rw [inhomogeneousTotalStrain, he]
  have hlocal : (∫ x in e.interior,
      W₁ (inhomogeneousTotalStrain remote U x - transformation) -
        W₀ (inhomogeneousTotalStrain remote U x)) =
      volume.real e.interior * (W₁ (A - transformation) - W₀ A) := by
    rw [integral_congr_ae (hA.mono fun _ hx => by rw [hx]), integral_const,
      measureReal_restrict_apply_univ, smul_eq_mul]
  unfold inhomogeneousRemoteStressPotential
  change (∫ x, W₀ (weakStrainTensor U x)) + (∫ x in e.interior,
    W₁ (inhomogeneousTotalStrain remote U x - transformation) -
      W₀ (inhomogeneousTotalStrain remote U x)) = _
  rw [hlocal, show (∫ x, W₀ (weakStrainTensor U x)) = _ from
    integral_energyDensity_weakStrainTensor lam₀ mu₀ U,
    lameForm_fourierEigenstrainDisplacement_self e lam₀ mu₀ Q hQ hμ hb]
  have hmatch : LinearElasticity.stress lam₀ mu₀ (A - Q) =
      LinearElasticity.stress lam₁ mu₁ (A - transformation) := hm
  have hstress : LinearElasticity.stress lam₀ mu₀ (A - Q) =
      LinearElasticity.stress lam₀ mu₀ A - LinearElasticity.stress lam₀ mu₀ Q := by
    rw [sub_eq_add_neg, ← neg_one_smul ℝ Q, LinearElasticity.stress_add,
      LinearElasticity.stress_smul, neg_one_smul, ← sub_eq_add_neg]
  have hc : contract (LinearElasticity.stress lam₀ mu₀ (A - Q)) A =
      contract (LinearElasticity.stress lam₀ mu₀ A) A -
        (contract (LinearElasticity.stress lam₀ mu₀ remote) Q +
          contract (LinearElasticity.stress lam₀ mu₀ Q) S) := by
    rw [hstress, sub_eq_add_neg, ← neg_one_smul ℝ (LinearElasticity.stress lam₀ mu₀ Q),
      contract_add_left, contract_smul_left]
    have hsplit : contract (LinearElasticity.stress lam₀ mu₀ Q) A =
        contract (LinearElasticity.stress lam₀ mu₀ remote) Q +
          contract (LinearElasticity.stress lam₀ mu₀ Q) S := by
      change contract (LinearElasticity.stress lam₀ mu₀ Q) (remote + S) = _
      rw [contract_add_right, LinearElasticity.stress_contract_comm lam₀ mu₀ Q remote]
    rw [hsplit]
    ring
  have he : W₁ (A - transformation) - W₀ A =
      -(contract (LinearElasticity.stress lam₀ mu₀ remote) Q +
        contract (LinearElasticity.stress lam₀ mu₀ Q) S +
        contract (LinearElasticity.stress lam₁ mu₁ (A - transformation)) transformation) / 2 := by
    dsimp only [W₁, W₀]
    rw [LinearElasticity.energyDensity_eq_half_stress_contract,
      LinearElasticity.energyDensity_eq_half_stress_contract]
    rw [show contract (LinearElasticity.stress lam₁ mu₁ (A - transformation)) (A - transformation) =
      contract (LinearElasticity.stress lam₁ mu₁ (A - transformation)) A -
        contract (LinearElasticity.stress lam₁ mu₁ (A - transformation)) transformation by
      generalize LinearElasticity.stress lam₁ mu₁ (A - transformation) = σ
      rw [sub_eq_add_neg, ← neg_one_smul ℝ transformation, contract_add_right, contract_smul_right]
      ring]
    rw [← hmatch, hc, hmatch]
    ring
  rw [he]
  change volume.real e.interior * contract (LinearElasticity.stress lam₀ mu₀ Q) S / 2 + _ = _
  ring

/-- Eshelby's inhomogeneity interaction energy for an inclusion without
prescribed transformation strain. -/
theorem inhomogeneousInteractionEnergy_fourier (e : Ellipsoid)
    (lam₀ mu₀ lam₁ mu₁ : ℝ) (remote Q : Tensor 3)
    (hQ : Q.transpose = Q) (hμ : 0 < mu₀) (hb : 0 < 3 * lam₀ + 2 * mu₀)
    (hm : MatchesInteriorStress e lam₀ mu₀ lam₁ mu₁ remote 0 Q) :
    let hLong : lam₀ + 2 * mu₀ ≠ 0 := by linarith
    let U := fourierEigenstrainDisplacement e lam₀ mu₀ Q hμ.ne' hLong
    inhomogeneousRemoteStressPotential e lam₀ mu₀ lam₁ mu₁ remote 0 U =
      -volume.real e.interior / 2 * contract (LinearElasticity.stress lam₀ mu₀ remote) Q := by
  simpa [contract] using
    inhomogeneousRemoteStressPotential_fourier e lam₀ mu₀ lam₁ mu₁ remote 0 Q hQ hμ hb hm

/-- Pointwise stored-energy increment relative to the defect-free body
under the same affine displacement. -/
noncomputable def inhomogeneousStoredEnergyIncrement (e : Ellipsoid)
    (lam₀ mu₀ lam₁ mu₁ : ℝ) (remote transformation : Tensor 3)
    (U : WholeSpaceDisplacement) (x : Vector 3) : ℝ := by
  classical
  exact (if x ∈ e.interior then
    LinearElasticity.energyDensity lam₁ mu₁ (inhomogeneousTotalStrain remote U x - transformation)
  else LinearElasticity.energyDensity lam₀ mu₀ (inhomogeneousTotalStrain remote U x)) -
    LinearElasticity.energyDensity lam₀ mu₀ remote

/-- Stored energy at prescribed displacement differs from the stress
potential by the work of the background stress on the perturbation.
The identity applies whenever this work and the local contrast are integrable. -/
theorem integral_inhomogeneousStoredEnergyIncrement (e : Ellipsoid)
    (lam₀ mu₀ lam₁ mu₁ : ℝ) (remote transformation : Tensor 3)
    (U : WholeSpaceDisplacement)
    (hw : Integrable (fun x => contract (LinearElasticity.stress lam₀ mu₀ remote) (weakStrainTensor U x)))
    (hc : IntegrableOn (fun x =>
      LinearElasticity.energyDensity lam₁ mu₁ (inhomogeneousTotalStrain remote U x - transformation) -
        LinearElasticity.energyDensity lam₀ mu₀ (inhomogeneousTotalStrain remote U x)) e.interior) :
    (∫ x, inhomogeneousStoredEnergyIncrement e lam₀ mu₀ lam₁ mu₁ remote transformation U x) =
      inhomogeneousRemoteStressPotential e lam₀ mu₀ lam₁ mu₁ remote transformation U +
        ∫ x, contract (LinearElasticity.stress lam₀ mu₀ remote) (weakStrainTensor U x) := by
  let W := LinearElasticity.energyDensity (n := 3) lam₀ mu₀
  let work (x : Vector 3) := contract (LinearElasticity.stress lam₀ mu₀ remote) (weakStrainTensor U x)
  let contrast (x : Vector 3) :=
    LinearElasticity.energyDensity lam₁ mu₁ (inhomogeneousTotalStrain remote U x - transformation) -
      W (inhomogeneousTotalStrain remote U x)
  have hp (x : Vector 3) :
      inhomogeneousStoredEnergyIncrement e lam₀ mu₀ lam₁ mu₁ remote transformation U x =
        W (weakStrainTensor U x) + work x + e.interior.indicator contrast x := by
    have h := LinearElasticity.energyDensity_add_smul lam₀ mu₀ 1 remote (weakStrainTensor U x)
    simp only [one_smul, one_mul, one_pow] at h
    change W (inhomogeneousTotalStrain remote U x) = W remote + work x + W (weakStrainTensor U x) at h
    unfold inhomogeneousStoredEnergyIncrement
    by_cases hx : x ∈ e.interior
    · rw [ite_eq_left hx, Set.indicator_of_mem hx]
      change _ = _ + (_ - W (inhomogeneousTotalStrain remote U x))
      rw [h]
      ring
    · rw [ite_eq_right hx, Set.indicator_of_notMem hx]
      change W (inhomogeneousTotalStrain remote U x) - W remote = _
      rw [h]
      ring
  simp_rw [hp]
  let quadratic (x : Vector 3) := W (weakStrainTensor U x)
  have hW : Integrable quadratic := integrable_energyDensity_weakStrainTensor lam₀ mu₀ (U : G 3)
  have hwork : Integrable work := hw
  have hcontrast : Integrable (e.interior.indicator contrast) :=
    hc.integrable_indicator e.isOpen_interior.measurableSet
  calc
    _ = (∫ x, quadratic x + work x) + (∫ x, e.interior.indicator contrast x) :=
      integral_add (hW.add hwork) hcontrast
    _ = (∫ x, quadratic x) + (∫ x, work x) + (∫ x in e.interior, contrast x) := by
      rw [integral_add hW hwork, integral_indicator e.isOpen_interior.measurableSet]
    _ = _ := by
      unfold inhomogeneousRemoteStressPotential
      change _ + _ + (∫ x in e.interior, contrast x) =
        _ + (∫ x in e.interior, contrast x) + (∫ x, work x)
      ring

private theorem integral_schwartz_partialDeriv (f : 𝓢(Vector 3, ℝ)) (j : Fin 3) :
    (∫ x, partialDeriv f j x) = 0 := by
  let v : Vector 3 := Pi.single j 1
  let d := ∂_{v} f
  have hd : (d : Vector 3 → ℝ) = fun x => fderiv ℝ f x v :=
    funext fun x => SchwartzMap.lineDerivOp_apply_eq_fderiv _ _ _
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := volume) (f := fun _ : Vector 3 => (1 : ℝ)) (g := f) (v := v)
    (by simp) (by simpa only [one_mul, ← hd] using d.integrable)
    (by simpa only [one_mul] using f.integrable)
    (fun _ _ => differentiableAt_const 1) (fun _ _ => f.differentiable.differentiableAt)
  simpa [partialDeriv, v] using h

/-- A constant stress does zero virtual work on a Schwartz displacement.
This includes smooth compactly supported perturbations of an affine
Dirichlet displacement. -/
theorem schwartzGraph_constantStress_work (u : Fin 3 → 𝓢(Vector 3, ℝ)) (σ : Tensor 3) :
    let U := schwartzGraph u
    Integrable (fun x => contract σ (weakStrainTensor U x)) ∧
      (∫ x, contract σ (weakStrainTensor U x)) = 0 := by
  intro U
  have hg (i j : Fin 3) : (grad U i j : Vector 3 → ℝ) =ᵐ[volume]
      partialDeriv (u i) j := by
    let d := ∂_{(Pi.single j (1 : ℝ) : Vector 3)} (u i)
    change ((d.toLp 2 volume : Lp ℝ 2 volume) : Vector 3 → ℝ) =ᵐ[volume] _
    exact (d.coeFn_toLp 2 volume).mono fun x hx =>
      hx.trans (SchwartzMap.lineDerivOp_apply_eq_fderiv _ _ _)
  have hp (i j : Fin 3) : Integrable (partialDeriv (u i) j) := by
    let d := ∂_{(Pi.single j (1 : ℝ) : Vector 3)} (u i)
    exact d.integrable.congr (Filter.Eventually.of_forall fun x =>
      SchwartzMap.lineDerivOp_apply_eq_fderiv _ _ _)
  let s (i j : Fin 3) (x : Vector 3) :=
    (1 / 2 : ℝ) * (partialDeriv (u i) j x + partialDeriv (u j) i x)
  have hs (i j : Fin 3) : (strain U i j : Vector 3 → ℝ) =ᵐ[volume] s i j := by
    rw [strain_apply]
    filter_upwards [Lp.coeFn_smul (1 / 2 : ℝ) (grad U i j + grad U j i),
      Lp.coeFn_add (grad U i j) (grad U j i), hg i j, hg j i] with x ha hb hij hji
    rw [ha]
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul] at hb ⊢
    rw [hb, hij, hji]
  have hsi (i j : Fin 3) : Integrable (fun x => σ i j * s i j x) :=
    (((hp i j).add (hp j i)).const_mul _).const_mul _
  have he : (fun x => contract σ (weakStrainTensor U x)) =ᵐ[volume]
      fun x => ∑ i, ∑ j, σ i j * s i j x := by
    filter_upwards [ae_all_iff.mpr (fun i => ae_all_iff.mpr (hs i))] with x hx
    unfold contract weakStrainTensor
    simp only [Matrix.of_apply, hx]
  refine ⟨(integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hsi i j).congr he.symm, ?_⟩
  rw [integral_congr_ae he, integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hsi i j)]
  apply Finset.sum_eq_zero
  intro i _
  rw [integral_finsetSum _ (fun j _ => hsi i j)]
  apply Finset.sum_eq_zero
  intro j _
  dsimp only [s]
  rw [integral_const_mul, integral_const_mul, integral_add (hp i j) (hp j i),
    integral_schwartz_partialDeriv, integral_schwartz_partialDeriv]
  simp

/-- The inclusion-restricted energy of a compatible strain is half the
diagonal of the existing body Lamé form with constant coefficients. -/
theorem integral_interiorEnergyDensity_eq_bodyLameForm (e : Ellipsoid)
    (lam mu : ℝ) (U : G 3) :
    (∫ x in e.interior, LinearElasticity.energyDensity lam mu (weakStrainTensor U x)) =
      bodyLameForm e.isOpen_interior e.isBounded_interior
        (continuousOn_const (c := lam)) (continuousOn_const (c := mu)) U U / 2 := by
  have hd : Integrable (fun x => div U x ^ 2) :=
    (memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable _)).mp (Lp.memLp _)
  have hs (i j : Fin 3) : Integrable (fun x => strain U i j x ^ 2) :=
    (memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable _)).mp (Lp.memLp _)
  have he : (fun x => LinearElasticity.energyDensity lam mu (weakStrainTensor U x)) =ᵐ[
      volume.restrict e.interior]
      fun x => lam / 2 * div U x ^ 2 + mu * ∑ i, ∑ j, strain U i j x ^ 2 := by
    filter_upwards [ae_restrict_of_ae (trace_weakStrainTensor_ae U)] with x hx
    unfold LinearElasticity.energyDensity
    rw [hx]
    simp only [contract, weakStrainTensor, Matrix.of_apply, pow_two]
    ring
  have hi : Integrable (fun x => ∑ i, ∑ j, strain U i j x ^ 2) :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hs i j
  rw [integral_congr_ae he, integral_add (hd.const_mul _).integrableOn (hi.const_mul _).integrableOn,
    integral_const_mul, integral_const_mul,
    integral_finsetSum _ (fun i _ => (integrable_finsetSum _ fun j _ => hs i j).integrableOn)]
  simp_rw [integral_finsetSum _ (fun j _ => (hs _ j).integrableOn)]
  rw [bodyLameForm_apply]
  simp only [mul_assoc, ← pow_two, integral_const_mul, ← Finset.mul_sum]
  ring

/-- The strain energy integrated over the fixed inclusion is continuous
in the displacement-gradient graph norm. -/
theorem continuous_integral_interiorEnergyDensity (e : Ellipsoid) (lam mu : ℝ) :
    Continuous (fun U : G 3 =>
      ∫ x in e.interior, LinearElasticity.energyDensity lam mu (weakStrainTensor U x)) := by
  simp_rw [integral_interiorEnergyDensity_eq_bodyLameForm]
  exact ((bodyLameForm e.isOpen_interior e.isBounded_interior
    (continuousOn_const (c := lam)) (continuousOn_const (c := mu))).continuous.clm_apply
      continuous_id).div_const 2

private theorem integral_interiorEnergyDensity_add (e : Ellipsoid) (lam mu : ℝ)
    (A : Tensor 3) (U : G 3) :
    (∫ x in e.interior, LinearElasticity.energyDensity lam mu (A + weakStrainTensor U x)) =
      (volume.real e.interior * LinearElasticity.energyDensity lam mu A +
        polarizationLoad e (LinearElasticity.stress lam mu A) U) +
      ∫ x in e.interior, LinearElasticity.energyDensity lam mu (weakStrainTensor U x) := by
  have hw : IntegrableOn (fun x =>
      contract (LinearElasticity.stress lam mu A) (weakStrainTensor U x)) e.interior := by
    unfold contract weakStrainTensor
    apply integrable_finsetSum
    intro i _
    apply integrable_finsetSum
    intro j _
    exact (integrableOn_Lp_of_measure_ne_top (strain U i j) (by norm_num)
      e.volume_interior_lt_top.ne).const_mul _
  have h₀ : IntegrableOn (fun _ : Vector 3 => LinearElasticity.energyDensity lam mu A)
      e.interior := integrableOn_const (hs := e.volume_interior_lt_top.ne)
  have he (x : Vector 3) := LinearElasticity.energyDensity_add_smul lam mu 1 A (weakStrainTensor U x)
  simp only [one_smul, one_mul, one_pow] at he
  simp_rw [he]
  calc
    _ = (∫ x in e.interior, LinearElasticity.energyDensity lam mu A +
          contract (LinearElasticity.stress lam mu A) (weakStrainTensor U x)) +
        ∫ x in e.interior, LinearElasticity.energyDensity lam mu (weakStrainTensor U x) :=
      integral_add (h₀.add hw) (integrable_energyDensity_weakStrainTensor lam mu U).integrableOn
    _ = _ := by
      rw [integral_add h₀ hw, integral_const, measureReal_restrict_apply_univ, smul_eq_mul,
        polarizationLoad_apply]
      rfl

/-- The matrix bilinear form corrected by the inclusion stiffness contrast. -/
noncomputable def inhomogeneousLameForm (e : Ellipsoid) (lam₀ mu₀ lam₁ mu₁ : ℝ) :
    G 3 →L[ℝ] G 3 →L[ℝ] ℝ :=
  lameForm strain div mu₀ lam₀ +
    (bodyLameForm e.isOpen_interior e.isBounded_interior
        (continuousOn_const (c := lam₁)) (continuousOn_const (c := mu₁)) -
      bodyLameForm e.isOpen_interior e.isBounded_interior
        (continuousOn_const (c := lam₀)) (continuousOn_const (c := mu₀)))

/-- Load generated by the prescribed affine strain and the transformation strain. -/
noncomputable def inhomogeneousLoad (e : Ellipsoid) (lam₀ mu₀ lam₁ mu₁ : ℝ)
    (remote transformation : Tensor 3) : G 3 →L[ℝ] ℝ :=
  polarizationLoad e (LinearElasticity.stress lam₀ mu₀ remote) -
    polarizationLoad e (LinearElasticity.stress lam₁ mu₁ (remote - transformation))

private theorem inhomogeneousRemoteStressPotential_split (e : Ellipsoid)
    (lam₀ mu₀ lam₁ mu₁ : ℝ) (remote transformation : Tensor 3) (U : WholeSpaceDisplacement) :
      inhomogeneousRemoteStressPotential e lam₀ mu₀ lam₁ mu₁ remote transformation U =
      lameForm strain div mu₀ lam₀ (U : G 3) U / 2 +
        ((∫ x in e.interior, LinearElasticity.energyDensity lam₁ mu₁
          ((remote - transformation) + weakStrainTensor U x)) -
         (∫ x in e.interior, LinearElasticity.energyDensity lam₀ mu₀
          (remote + weakStrainTensor U x))) := by
    have hint (lam mu : ℝ) (A : Tensor 3) :
        IntegrableOn (fun x => LinearElasticity.energyDensity lam mu (A + weakStrainTensor U x))
          e.interior := by
      have hc : IntegrableOn (fun _ : Vector 3 => LinearElasticity.energyDensity lam mu A) e.interior :=
        integrableOn_const (hs := e.volume_interior_lt_top.ne)
      have hw : IntegrableOn (fun x =>
          contract (LinearElasticity.stress lam mu A) (weakStrainTensor U x)) e.interior := by
        unfold contract weakStrainTensor
        apply integrable_finsetSum
        intro i _
        apply integrable_finsetSum
        intro j _
        exact (integrableOn_Lp_of_measure_ne_top (strain (U : G 3) i j) (by norm_num)
          e.volume_interior_lt_top.ne).const_mul _
      have he (x : Vector 3) := LinearElasticity.energyDensity_add_smul lam mu 1 A (weakStrainTensor U x)
      simp only [one_smul, one_mul, one_pow] at he
      simp_rw [he]
      exact (hc.add hw).add (integrable_energyDensity_weakStrainTensor lam mu U).integrableOn
    unfold inhomogeneousRemoteStressPotential inhomogeneousTotalStrain
    have hshift (B : Tensor 3) : remote + B - transformation = (remote - transformation) + B := by
      abel
    simp_rw [hshift]
    rw [integral_energyDensity_weakStrainTensor, integral_sub (hint _ _ _) (hint _ _ _)]

/-- The energy is the sum of a quadratic form, a linear load term, and
the constitutive energy contrast at the unperturbed remote strain. -/
theorem inhomogeneousRemoteStressPotential_eq_quadratic (e : Ellipsoid)
    (lam₀ mu₀ lam₁ mu₁ : ℝ) (remote transformation : Tensor 3)
    (U : WholeSpaceDisplacement) :
    inhomogeneousRemoteStressPotential e lam₀ mu₀ lam₁ mu₁ remote transformation U =
      inhomogeneousLameForm e lam₀ mu₀ lam₁ mu₁ (U : G 3) U / 2 -
        inhomogeneousLoad e lam₀ mu₀ lam₁ mu₁ remote transformation U +
        volume.real e.interior *
          (LinearElasticity.energyDensity lam₁ mu₁ (remote - transformation) -
            LinearElasticity.energyDensity lam₀ mu₀ remote) := by
  rw [inhomogeneousRemoteStressPotential_split]
  simp only [integral_interiorEnergyDensity_add, integral_interiorEnergyDensity_eq_bodyLameForm,
    inhomogeneousLameForm, inhomogeneousLoad, add_apply, sub_apply]
  ring

/-- The finite stress potential is continuous in the whole-space
displacement-gradient graph norm, including both the stiffness contrast
and the prescribed stress-free strain. -/
theorem continuous_inhomogeneousRemoteStressPotential (e : Ellipsoid)
    (lam₀ mu₀ lam₁ mu₁ : ℝ) (remote transformation : Tensor 3) :
    Continuous (inhomogeneousRemoteStressPotential e lam₀ mu₀ lam₁ mu₁ remote transformation) := by
  rw [funext (inhomogeneousRemoteStressPotential_eq_quadratic e lam₀ mu₀ lam₁ mu₁ remote transformation)]
  exact (((((inhomogeneousLameForm e lam₀ mu₀ lam₁ mu₁).continuous.comp
    continuous_subtype_val).clm_apply continuous_subtype_val).div_const 2).sub
    ((inhomogeneousLoad e lam₀ mu₀ lam₁ mu₁ remote transformation).continuous.comp
      continuous_subtype_val)).add continuous_const

/-- The two-phase Lamé form preserves reciprocity. -/
theorem inhomogeneousLameForm_comm (e : Ellipsoid) (lam₀ mu₀ lam₁ mu₁ : ℝ) (U V : G 3) :
    inhomogeneousLameForm e lam₀ mu₀ lam₁ mu₁ U V =
      inhomogeneousLameForm e lam₀ mu₀ lam₁ mu₁ V U := by
  simp only [inhomogeneousLameForm, add_apply, sub_apply]
  rw [lameForm_comm _ _ _ _ U V]
  simp only [bodyLameForm_apply, mul_assoc, mul_comm (div U _), mul_comm (strain U _ _ _)]

/-- For positive phase bulk and shear moduli, the diagonal is the sum of
nonnegative energies in the matrix and inclusion. -/
theorem inhomogeneousLameForm_self_nonneg (e : Ellipsoid) (lam₀ mu₀ lam₁ mu₁ : ℝ)
    (hμ₀ : 0 < mu₀) (hb₀ : 0 < 3 * lam₀ + 2 * mu₀)
    (hμ₁ : 0 < mu₁) (hb₁ : 0 < 3 * lam₁ + 2 * mu₁) (U : G 3) :
    0 ≤ inhomogeneousLameForm e lam₀ mu₀ lam₁ mu₁ U U := by
  have hsplit := integral_add_compl e.isOpen_interior.measurableSet
    (integrable_energyDensity_weakStrainTensor lam₀ mu₀ U)
  rw [integral_energyDensity_weakStrainTensor, integral_interiorEnergyDensity_eq_bodyLameForm] at hsplit
  have hout : 0 ≤ ∫ x in e.interiorᶜ,
      LinearElasticity.energyDensity lam₀ mu₀ (weakStrainTensor U x) :=
    integral_nonneg fun x => energyDensity_nonneg_of_physical lam₀ mu₀ hμ₀ hb₀ _
  have hin : 0 ≤ ∫ x in e.interior,
      LinearElasticity.energyDensity lam₁ mu₁ (weakStrainTensor U x) :=
    integral_nonneg fun x => energyDensity_nonneg_of_physical lam₁ mu₁ hμ₁ hb₁ _
  rw [integral_interiorEnergyDensity_eq_bodyLameForm] at hin
  simp only [inhomogeneousLameForm, add_apply, sub_apply]
  linarith

/-- On any linear space of admissible perturbations, the two-phase weak
balance minimizes the normalized energy. This applies to both the
whole-space graph and zero-trace spaces of finite bodies. -/
theorem isMinOn_inhomogeneousRemoteStressPotential (e : Ellipsoid)
    (lam₀ mu₀ lam₁ mu₁ : ℝ) (remote transformation : Tensor 3)
    (hμ₀ : 0 < mu₀) (hb₀ : 0 < 3 * lam₀ + 2 * mu₀)
    (hμ₁ : 0 < mu₁) (hb₁ : 0 < 3 * lam₁ + 2 * mu₁)
    (N : Submodule ℝ WholeSpaceDisplacement) (U : WholeSpaceDisplacement) (hU : U ∈ N)
    (he : ∀ W ∈ N, inhomogeneousLameForm e lam₀ mu₀ lam₁ mu₁ (U : G 3) W =
      inhomogeneousLoad e lam₀ mu₀ lam₁ mu₁ remote transformation W) :
    IsMinOn (inhomogeneousRemoteStressPotential e lam₀ mu₀ lam₁ mu₁ remote transformation) N U := by
  intro V hV
  let B := inhomogeneousLameForm e lam₀ mu₀ lam₁ mu₁
  let L := inhomogeneousLoad e lam₀ mu₀ lam₁ mu₁ remote transformation
  have hn := inhomogeneousLameForm_self_nonneg e lam₀ mu₀ lam₁ mu₁ hμ₀ hb₀ hμ₁ hb₁
    ((V : G 3) - (U : G 3))
  have hw : B U ((V : G 3) - (U : G 3)) = L ((V : G 3) - (U : G 3)) :=
    he (V - U) (N.sub_mem hV hU)
  have hc : B V U = B U V := inhomogeneousLameForm_comm e lam₀ mu₀ lam₁ mu₁ V U
  change 0 ≤ B ((V : G 3) - (U : G 3)) ((V : G 3) - (U : G 3)) at hn
  simp only [map_sub, sub_apply] at hn hw
  rw [hc] at hn
  simp only [inhomogeneousRemoteStressPotential_eq_quadratic]
  change B U U / 2 - L U + _ ≤ B V V / 2 - L V + _
  linarith

/-- The inclusion part of the Lamé form is the constitutive stress paired
with the test strain over the inclusion. -/
theorem bodyLameForm_eq_interiorStressWork (e : Ellipsoid) (lam mu : ℝ) (U V : G 3) :
    bodyLameForm e.isOpen_interior e.isBounded_interior
        (continuousOn_const (c := lam)) (continuousOn_const (c := mu)) U V =
      ∫ x in e.interior, contract (LinearElasticity.stress lam mu (weakStrainTensor U x))
        (weakStrainTensor V x) := by
  have hs (i j : Fin 3) : Integrable (fun x => strain U i j x * strain V i j x) :=
    (Lp.memLp _).integrable_mul (Lp.memLp _)
  have hd : Integrable (fun x => div U x * div V x) :=
    (Lp.memLp _).integrable_mul (Lp.memLp _)
  have he : (fun x => contract (LinearElasticity.stress lam mu (weakStrainTensor U x))
      (weakStrainTensor V x)) =ᵐ[volume.restrict e.interior]
      fun x => lam * (div U x * div V x) +
        (2 * mu) * ∑ i, ∑ j, strain U i j x * strain V i j x := by
    filter_upwards [ae_restrict_of_ae (trace_weakStrainTensor_ae U),
      ae_restrict_of_ae (trace_weakStrainTensor_ae V)] with x hU hV
    rw [LinearElasticity.stress, contract_add_left, contract_smul_left, contract_smul_left,
      contract_one_left, hU, hV]
    simp only [contract, weakStrainTensor, Matrix.of_apply]
    ring
  rw [bodyLameForm_apply, integral_congr_ae he,
    integral_add (hd.const_mul _).integrableOn
      ((integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hs i j).const_mul _).integrableOn,
    integral_const_mul, integral_const_mul,
    integral_finsetSum _ (fun i _ => (integrable_finsetSum _ fun j _ => hs i j).integrableOn)]
  simp_rw [integral_finsetSum _ (fun j _ => (hs _ j).integrableOn)]
  simp only [mul_assoc, integral_const_mul, ← Finset.mul_sum]

/-- The two-phase bilinear balance is equivalent to the whole-space
equilibrium defined by constitutive stress and virtual work. -/
theorem isInhomogeneousEquilibrium_iff_lameForm (e : Ellipsoid)
    (lam₀ mu₀ lam₁ mu₁ : ℝ) (remote transformation : Tensor 3) (U : WholeSpaceDisplacement) :
    IsInhomogeneousEquilibrium e lam₀ mu₀ lam₁ mu₁ remote transformation U ↔
      ∀ V : WholeSpaceDisplacement,
        inhomogeneousLameForm e lam₀ mu₀ lam₁ mu₁ (U : G 3) V =
          inhomogeneousLoad e lam₀ mu₀ lam₁ mu₁ remote transformation V := by
  unfold IsInhomogeneousEquilibrium
  apply forall_congr'
  intro V
  let T (x : Vector 3) := weakStrainTensor U x
  let test (x : Vector 3) := weakStrainTensor V x
  let C := LinearElasticity.stiffness 3 lam₀ mu₀
  let D := LinearElasticity.stiffness 3 lam₁ mu₁
  let A := remote - transformation
  let c (x : Vector 3) := contract (C remote) (test x)
  let d (x : Vector 3) := contract (D A) (test x)
  let p (x : Vector 3) := contract (C (T x)) (test x)
  let q (x : Vector 3) := contract (D (T x)) (test x)
  have hcon (B₁ B₂ B₃ : Tensor 3) : contract (B₁ - B₂) B₃ =
      contract B₁ B₃ - contract B₂ B₃ := by
    rw [sub_eq_add_neg, ← neg_one_smul ℝ B₂, contract_add_left, contract_smul_left]
    ring
  have hp : IntegrableOn p e.interior := by
    simpa only [p, C, T, test, LinearElasticity.stiffness_apply, zero_add] using
      integrableOn_stress_contract e lam₀ mu₀ 0 U V
  have hq : IntegrableOn q e.interior := by
    simpa only [q, D, T, test, LinearElasticity.stiffness_apply, zero_add] using
      integrableOn_stress_contract e lam₁ mu₁ 0 U V
  have hload (σ : Tensor 3) : IntegrableOn (fun x => contract σ (test x)) e.interior := by
    unfold contract test weakStrainTensor
    apply integrable_finsetSum
    intro i _
    apply integrable_finsetSum
    intro j _
    exact (integrableOn_Lp_of_measure_ne_top (strain (V : G 3) i j) (by norm_num)
      e.volume_interior_lt_top.ne).const_mul _
  have hc : IntegrableOn c e.interior := hload _
  have hd : IntegrableOn d e.interior := hload _
  have hpoint (x : Vector 3) :
      contract (C (remote + T x) - D (remote + T x - transformation)) (test x) =
        (c x + p x) - (d x + q x) := by
    rw [show remote + T x - transformation = A + T x from by dsimp [A]; abel,
      hcon, map_add C, map_add D, contract_add_left, contract_add_left]
  change (lameForm strain div mu₀ lam₀ (U : G 3) V =
    ∫ x in e.interior, contract (C (remote + T x) - D (remote + T x - transformation)) (test x)) ↔ _
  simp_rw [hpoint]
  have hint : (∫ x in e.interior, (c x + p x) - (d x + q x)) =
      ((∫ x in e.interior, c x) + (∫ x in e.interior, p x)) -
      ((∫ x in e.interior, d x) + (∫ x in e.interior, q x)) := calc
    _ = (∫ x in e.interior, c x + p x) - (∫ x in e.interior, d x + q x) :=
      integral_sub (hc.add hp) (hd.add hq)
    _ = _ := by rw [integral_add hc hp, integral_add hd hq]
  rw [hint]
  simp only [inhomogeneousLameForm, inhomogeneousLoad, add_apply, sub_apply,
    bodyLameForm_eq_interiorStressWork, polarizationLoad_apply]
  change (lameForm strain div mu₀ lam₀ (U : G 3) V =
    (∫ x in e.interior, c x) + (∫ x in e.interior, p x) -
    ((∫ x in e.interior, d x) + (∫ x in e.interior, q x))) ↔
      lameForm strain div mu₀ lam₀ (U : G 3) V +
        ((∫ x in e.interior, q x) - (∫ x in e.interior, p x)) =
      (∫ x in e.interior, c x) - (∫ x in e.interior, d x)
  constructor <;> intro h <;> linarith

/-- The matched whole-space Fourier solution minimizes the actual
inhomogeneous potential over all compatible whole-space perturbations. -/
theorem isMinOn_inhomogeneousRemoteStressPotential_fourier (e : Ellipsoid)
    (lam₀ mu₀ lam₁ mu₁ : ℝ) (remote transformation Q : Tensor 3)
    (hμ₀ : 0 < mu₀) (hb₀ : 0 < 3 * lam₀ + 2 * mu₀)
    (hμ₁ : 0 < mu₁) (hb₁ : 0 < 3 * lam₁ + 2 * mu₁)
    (hQ : Q.transpose = Q)
    (hm : MatchesInteriorStress e lam₀ mu₀ lam₁ mu₁ remote transformation Q) :
    IsMinOn (inhomogeneousRemoteStressPotential e lam₀ mu₀ lam₁ mu₁ remote transformation)
      Set.univ (fourierEigenstrainDisplacement e lam₀ mu₀ Q hμ₀.ne' (by linarith)) := by
  have he := isInhomogeneousEquilibrium_of_matchesInteriorStress e lam₀ mu₀ lam₁ mu₁
    remote transformation Q hQ hμ₀ hb₀ hm
  exact isMinOn_inhomogeneousRemoteStressPotential e lam₀ mu₀ lam₁ mu₁ remote transformation
    hμ₀ hb₀ hμ₁ hb₁ ⊤ _ (Submodule.mem_top)
    (fun V _ => (isInhomogeneousEquilibrium_iff_lameForm ..).mp he V)

theorem integrable_strainSq (U : G 3) :
    Integrable (fun x => ∑ i, ∑ j, strain U i j x ^ 2) :=
  integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    (memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable (strain U i j))).mp (Lp.memLp _)

theorem integral_strainSq (U : G 3) :
    (∫ x, ∑ i, ∑ j, strain U i j x ^ 2) = ‖strain U‖ ^ 2 := by
  have hs (i j : Fin 3) : Integrable (fun x => strain U i j x ^ 2) :=
    (memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable _)).mp (Lp.memLp _)
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hs i j), norm_mat_sq]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => hs i j)]
  apply Finset.sum_congr rfl
  intro j _
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [Real.inner_apply, pow_two]

/-- The shear and bulk margins bound the energy on any observation set. -/
theorem integral_energyDensity_strain_lower (s : Set (Vector 3)) (lam mu c : ℝ)
    (hc : 0 ≤ c) (hm : c ≤ mu) (hk : c ≤ 3 * lam + 2 * mu) (U : G 3) :
    c * (∫ x in s, ∑ i, ∑ j, strain U i j x ^ 2) ≤
      2 * (∫ x in s, LinearElasticity.energyDensity lam mu (weakStrainTensor U x)) := by
  let F (x : Vector 3) := ∑ i, ∑ j, strain U i j x ^ 2
  let W (lam mu : ℝ) (x : Vector 3) := LinearElasticity.energyDensity lam mu (weakStrainTensor U x)
  have hpoint (lam mu : ℝ) (hm : c ≤ mu) (hk : c ≤ 3 * lam + 2 * mu) (x : Vector 3) :
      c * F x ≤ 2 * W lam mu x := by
    have h := lame_density_lower lam mu c hc hm hk (fun i j => strain U i j x)
    unfold F W LinearElasticity.energyDensity weakStrainTensor contract Matrix.trace
    simp only [Matrix.diag_apply, Matrix.of_apply, pow_two] at h ⊢
    linarith
  rw [← integral_const_mul, ← integral_const_mul]
  exact integral_mono ((integrable_strainSq U).const_mul c).integrableOn
    ((integrable_energyDensity_weakStrainTensor lam mu U).const_mul 2).integrableOn
    (hpoint lam mu hm hk)

/-- A common positive lower bound for the two shear and two bulk margins
is also a lower bound for the full two-phase strain form. -/
theorem inhomogeneousLameForm_strain_lower (e : Ellipsoid) (lam₀ mu₀ lam₁ mu₁ c : ℝ)
    (hc : 0 ≤ c) (hm₀ : c ≤ mu₀) (hk₀ : c ≤ 3 * lam₀ + 2 * mu₀)
    (hm₁ : c ≤ mu₁) (hk₁ : c ≤ 3 * lam₁ + 2 * mu₁) (U : G 3) :
    c * ‖strain U‖ ^ 2 ≤ inhomogeneousLameForm e lam₀ mu₀ lam₁ mu₁ U U := by
  let W (lam mu : ℝ) (x : Vector 3) := LinearElasticity.energyDensity lam mu (weakStrainTensor U x)
  have hF := integrable_strainSq U
  have hsplit := integral_add_compl e.isOpen_interior.measurableSet hF
  rw [integral_strainSq] at hsplit
  have hW := integral_add_compl e.isOpen_interior.measurableSet
    (integrable_energyDensity_weakStrainTensor lam₀ mu₀ U)
  change (∫ x in e.interior, W lam₀ mu₀ x) + (∫ x in e.interiorᶜ, W lam₀ mu₀ x) =
    ∫ x, LinearElasticity.energyDensity lam₀ mu₀ (weakStrainTensor U x) at hW
  rw [integral_energyDensity_weakStrainTensor] at hW
  have hb (lam mu : ℝ) : (∫ x in e.interior, W lam mu x) =
      bodyLameForm e.isOpen_interior e.isBounded_interior
        (continuousOn_const (c := lam)) (continuousOn_const (c := mu)) U U / 2 :=
    integral_interiorEnergyDensity_eq_bodyLameForm e lam mu U
  simp only [inhomogeneousLameForm, add_apply, sub_apply]
  linarith only [congrArg (c * ·) hsplit, hW, hb lam₀ mu₀, hb lam₁ mu₁,
    integral_energyDensity_strain_lower e.interiorᶜ lam₀ mu₀ c hc hm₀ hk₀ U,
    integral_energyDensity_strain_lower e.interior lam₁ mu₁ c hc hm₁ hk₁ U]

/-- The restricted two-phase weak balance has a unique solution on a
bounded body with the prescribed affine boundary displacement. -/
theorem existsUnique_inhomogeneousDirichlet (e : Ellipsoid) (lam₀ mu₀ lam₁ mu₁ : ℝ)
    (hμ₀ : 0 < mu₀) (hb₀ : 0 < 3 * lam₀ + 2 * mu₀)
    (hμ₁ : 0 < mu₁) (hb₁ : 0 < 3 * lam₁ + 2 * mu₁)
    (remote transformation : Tensor 3) {Ω : Set (Vector 3)} (hΩ : Bornology.IsBounded Ω) :
    ∃! U : H10 Ω, ∀ V : H10 Ω,
      inhomogeneousLameForm e lam₀ mu₀ lam₁ mu₁ (U : G 3) V =
        inhomogeneousLoad e lam₀ mu₀ lam₁ mu₁ remote transformation V := by
  let c := min (min mu₀ (3 * lam₀ + 2 * mu₀)) (min mu₁ (3 * lam₁ + 2 * mu₁))
  have hc : 0 < c := lt_min (lt_min hμ₀ hb₀) (lt_min hμ₁ hb₁)
  have hc₀ : c ≤ min mu₀ (3 * lam₀ + 2 * mu₀) := min_le_left _ _
  have hc₁ : c ≤ min mu₁ (3 * lam₁ + 2 * mu₁) := min_le_right _ _
  let B := inhomogeneousLameForm e lam₀ mu₀ lam₁ mu₁
  let L := inhomogeneousLoad e lam₀ mu₀ lam₁ mu₁ remote transformation
  have hlower (U : H10 Ω) : c * ‖strain (U : G 3)‖ ^ 2 ≤ B U U :=
    inhomogeneousLameForm_strain_lower e lam₀ mu₀ lam₁ mu₁ c hc.le
      (hc₀.trans (min_le_left _ _)) (hc₀.trans (min_le_right _ _))
      (hc₁.trans (min_le_left _ _)) (hc₁.trans (min_le_right _ _)) U
  exact existsUnique_weakSolution_of_strain_lower (n := 3) (Ω := Ω) hΩ B L hc hlower

/-- The normalized energies of finite-ball equilibria converge to the
energy of the matched whole-space Fourier equilibrium as the radius grows. -/
theorem tendsto_inhomogeneousDirichletPotential (e : Ellipsoid)
    (lam₀ mu₀ lam₁ mu₁ : ℝ) (remote transformation Q : Tensor 3)
    (hμ₀ : 0 < mu₀) (hb₀ : 0 < 3 * lam₀ + 2 * mu₀)
    (hμ₁ : 0 < mu₁) (hb₁ : 0 < 3 * lam₁ + 2 * mu₁)
    (hQ : Q.transpose = Q)
    (hm : MatchesInteriorStress e lam₀ mu₀ lam₁ mu₁ remote transformation Q)
    (u : ∀ r : ℝ, H10 (Metric.ball (0 : Vector 3) r))
    (hu : ∀ r (V : H10 (Metric.ball (0 : Vector 3) r)),
      inhomogeneousLameForm e lam₀ mu₀ lam₁ mu₁ (u r : G 3) V =
        inhomogeneousLoad e lam₀ mu₀ lam₁ mu₁ remote transformation V) :
    let embed (r : ℝ) : WholeSpaceDisplacement :=
      ⟨u r, H10_mono (Set.subset_univ _) (u r).property⟩
    Filter.Tendsto (fun r =>
        inhomogeneousRemoteStressPotential e lam₀ mu₀ lam₁ mu₁ remote transformation (embed r))
      Filter.atTop (𝓝 (inhomogeneousRemoteStressPotential e lam₀ mu₀ lam₁ mu₁ remote transformation
        (fourierEigenstrainDisplacement e lam₀ mu₀ Q hμ₀.ne' (by linarith)))) := by
  intro embed
  let P := inhomogeneousRemoteStressPotential e lam₀ mu₀ lam₁ mu₁ remote transformation
  let B := inhomogeneousLameForm e lam₀ mu₀ lam₁ mu₁
  let L := inhomogeneousLoad e lam₀ mu₀ lam₁ mu₁ remote transformation
  let k := volume.real e.interior *
    (LinearElasticity.energyDensity lam₁ mu₁ (remote - transformation) -
      LinearElasticity.energyDensity lam₀ mu₀ remote)
  let F (V : G 3) := B V V / 2 - L V + k
  let U := fourierEigenstrainDisplacement e lam₀ mu₀ Q hμ₀.ne' (show lam₀ + 2 * mu₀ ≠ 0 by linarith)
  have hF (V : WholeSpaceDisplacement) : P V = F V :=
    inhomogeneousRemoteStressPotential_eq_quadratic e lam₀ mu₀ lam₁ mu₁ remote transformation V
  have hc : Continuous F :=
    (((B.continuous.clm_apply continuous_id).div_const 2).sub L.continuous).add continuous_const
  change Filter.Tendsto (fun r => P (embed r)) Filter.atTop (𝓝 (P U))
  simp_rw [hF]
  apply tendsto_minimum_largeBalls F (U := (U : G 3)) hc.continuousAt U.property
    (u := fun r => (u r : G 3))
  · intro V hV
    let V' : WholeSpaceDisplacement := ⟨V, hV⟩
    have hm' : P U ≤ P V' := isMinOn_inhomogeneousRemoteStressPotential_fourier e lam₀ mu₀ lam₁ mu₁
      remote transformation Q hμ₀ hb₀ hμ₁ hb₁ hQ hm (Set.mem_univ V')
    exact (hF U).symm.trans_le (hm'.trans_eq (hF V'))
  · apply Filter.Eventually.of_forall
    intro r
    refine ⟨(u r).property, ?_⟩
    let N := (H10 (Metric.ball (0 : Vector 3) r)).comap WholeSpaceDisplacement.subtype
    have hmin := isMinOn_inhomogeneousRemoteStressPotential e lam₀ mu₀ lam₁ mu₁
      remote transformation hμ₀ hb₀ hμ₁ hb₁ N (embed r) (u r).property
      (fun V hV => hu r ⟨V, hV⟩)
    intro V hV
    let V' : WholeSpaceDisplacement := ⟨V, H10_mono (Set.subset_univ _) hV⟩
    have hvalue : P (embed r) ≤ P V' := hmin (show V' ∈ N from hV)
    exact (hF (embed r)).symm.trans_le (hvalue.trans_eq (hF V'))

private theorem graph_eq_schwartzGraph_test {Ω : Set (Vector 3)} (v : testFields Ω) :
    let w (i : Fin 3) := ((v.property i).2.1).toSchwartzMap ((v.property i).1)
    graph Ω v = schwartzGraph w := by
  intro w
  change WithLp.toLp 2 (_, _) = WithLp.toLp 2 (_, _)
  congr 2
  · apply congrArg (WithLp.toLp 2)
    funext i
    exact toL2_of_memLp ((w i).memLp 2 volume)
  · apply congrArg (WithLp.toLp 2)
    funext i
    apply congrArg (WithLp.toLp 2)
    funext j
    let d := ∂_{(Pi.single j (1 : ℝ) : Vector 3)} (w i)
    have hd : (d : Vector 3 → ℝ) = partialDeriv (v.val i) j := by
      funext x
      exact SchwartzMap.lineDerivOp_apply_eq_fderiv _ _ _
    change toL2 (partialDeriv (v.val i) j) = d.toLp 2 volume
    rw [← hd, toL2_of_memLp (d.memLp 2 volume)]
    rfl

private theorem weakStrainTensor_ae_zero_compl {Ω : Set (Vector 3)} (hΩ : MeasurableSet Ω)
    {U : G 3} (hU : U ∈ H10 Ω) :
    weakStrainTensor U =ᵐ[volume.restrict Ωᶜ] fun _ => 0 := by
  filter_upwards [ae_all_iff.mpr (fun i => ae_all_iff.mpr (strain_ae_zero_compl hΩ hU i))] with x hx
  funext i j
  exact hx i j

/-- Constant background stress does zero virtual work on any zero-trace
perturbation of a bounded body. -/
theorem integral_constantStress_work_H10 {Ω : Set (Vector 3)} (hΩ : MeasurableSet Ω)
    (hbounded : Bornology.IsBounded Ω) (σ : Tensor 3) (U : H10 Ω) :
    (∫ x in Ω, contract σ (weakStrainTensor U x)) = 0 := by
  let L := constantStressWorkOn Ω hΩ hbounded.measure_lt_top.ne σ
  have he (V : G 3) : L V = ∫ x in Ω, contract σ (weakStrainTensor V x) :=
    constantStressWorkOn_apply _ _ _ _ _
  have hs : Set.range (graph Ω) ⊆ {V | L V = 0} := by
    rintro _ ⟨v, rfl⟩
    let w (i : Fin 3) := ((v.property i).2.1).toSchwartzMap ((v.property i).1)
    have hw : graph Ω v = schwartzGraph w := graph_eq_schwartzGraph_test v
    have h := schwartzGraph_constantStress_work w σ
    rw [← hw] at h
    change L (graph Ω v) = 0
    rw [he]
    have hzero : (∫ x in Ωᶜ, contract σ (weakStrainTensor (graph Ω v) x)) = 0 := by
      calc
        _ = ∫ _ in Ωᶜ, (0 : ℝ) := by
          apply integral_congr_ae
          filter_upwards [weakStrainTensor_ae_zero_compl hΩ (graph_mem_H10 v)] with x hx
          simp [hx, contract]
        _ = 0 := by simp
    have hsplit := integral_add_compl hΩ h.1
    rw [hzero, add_zero, h.2] at hsplit
    exact hsplit
  have hz : L (U : G 3) = 0 :=
    closure_minimal hs (isClosed_eq L.continuous continuous_const) U.property
  exact (he U).symm.trans hz

/-- The actual stored-energy difference in a bounded body containing the
inclusion equals the normalized potential for an affine boundary
displacement with a zero-trace perturbation. -/
theorem integral_inhomogeneousStoredEnergyIncrement_H10 (e : Ellipsoid)
    (lam₀ mu₀ lam₁ mu₁ : ℝ) (remote transformation : Tensor 3)
    {Ω : Set (Vector 3)} (hΩ : MeasurableSet Ω) (hbounded : Bornology.IsBounded Ω)
    (hsub : e.interior ⊆ Ω) (u : H10 Ω) :
    let U : WholeSpaceDisplacement := ⟨u, H10_mono (Set.subset_univ _) u.property⟩
    (∫ x in Ω, inhomogeneousStoredEnergyIncrement e lam₀ mu₀ lam₁ mu₁ remote transformation U x) =
      inhomogeneousRemoteStressPotential e lam₀ mu₀ lam₁ mu₁ remote transformation U := by
  intro U
  let work (x : Vector 3) := contract (LinearElasticity.stress lam₀ mu₀ remote) (weakStrainTensor U x)
  have hs : weakStrainTensor (U : G 3) =ᵐ[volume.restrict Ωᶜ] fun _ => 0 :=
    weakStrainTensor_ae_zero_compl hΩ u.property
  have hwOn : IntegrableOn work Ω := by
    unfold work contract weakStrainTensor
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      (integrableOn_Lp_of_measure_ne_top (strain (U : G 3) i j) (by norm_num)
        hbounded.measure_lt_top.ne).const_mul _
  have hwOff : work =ᵐ[volume.restrict Ωᶜ] fun _ => 0 :=
    hs.mono fun x hx => by simp [work, hx, contract]
  have hw : Integrable work :=
    (integrableOn_union.mpr ⟨hwOn, (integrable_zero (Vector 3) ℝ
      (volume.restrict Ωᶜ)).congr hwOff.symm⟩).mono_set
      (by simp : Set.univ ⊆ Ω ∪ Ωᶜ)
    |> fun h => integrableOn_univ.mp h
  have hwzero : (∫ x, work x) = 0 := by
    rw [← integral_add_compl hΩ hw, integral_congr_ae hwOff, integral_zero, add_zero]
    exact integral_constantStress_work_H10 hΩ hbounded _ u
  have hi (lam mu : ℝ) (A : Tensor 3) :
      IntegrableOn (fun x => LinearElasticity.energyDensity lam mu (A + weakStrainTensor U x))
        e.interior := by
    have hconst : IntegrableOn (fun _ : Vector 3 => LinearElasticity.energyDensity lam mu A)
        e.interior := integrableOn_const (hs := e.volume_interior_lt_top.ne)
    have hwork : IntegrableOn (fun x =>
        contract (LinearElasticity.stress lam mu A) (weakStrainTensor U x)) e.interior := by
      unfold contract weakStrainTensor
      exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
        (integrableOn_Lp_of_measure_ne_top (strain (U : G 3) i j) (by norm_num)
          e.volume_interior_lt_top.ne).const_mul _
    have he (x : Vector 3) := LinearElasticity.energyDensity_add_smul lam mu 1 A (weakStrainTensor U x)
    simp only [one_smul, one_mul, one_pow] at he
    simp_rw [he]
    exact (hconst.add hwork).add (integrable_energyDensity_weakStrainTensor lam mu U).integrableOn
  have hc : IntegrableOn (fun x =>
      LinearElasticity.energyDensity lam₁ mu₁ (inhomogeneousTotalStrain remote U x - transformation) -
        LinearElasticity.energyDensity lam₀ mu₀ (inhomogeneousTotalStrain remote U x)) e.interior := by
    have hshift (B : Tensor 3) : remote + B - transformation = (remote - transformation) + B := by abel
    simp only [inhomogeneousTotalStrain, hshift]
    exact (hi lam₁ mu₁ (remote - transformation)).sub (hi lam₀ mu₀ remote)
  let f := inhomogeneousStoredEnergyIncrement e lam₀ mu₀ lam₁ mu₁ remote transformation U
  have hoff : f =ᵐ[volume.restrict Ωᶜ] fun _ => 0 := by
    filter_upwards [hs, ae_restrict_mem hΩ.compl] with x hx hxΩ
    have hxin : x ∉ e.interior := fun h => hxΩ (hsub h)
    simp only [f, inhomogeneousStoredEnergyIncrement, ite_eq_right hxin, inhomogeneousTotalStrain,
      hx, add_zero, sub_self]
  have hambient : (∫ x, f x) = ∫ x in Ω, f x := by
    rw [← integral_indicator hΩ]
    apply integral_congr_ae
    filter_upwards [(ae_restrict_iff' hΩ.compl).mp hoff] with x hx
    by_cases hm : x ∈ Ω
    · rw [Set.indicator_of_mem hm]
    · rw [Set.indicator_of_notMem hm]
      exact hx hm
  rw [← hambient, integral_inhomogeneousStoredEnergyIncrement e lam₀ mu₀ lam₁ mu₁
    remote transformation U hw hc, show (∫ x, contract (LinearElasticity.stress lam₀ mu₀ remote)
      (weakStrainTensor U x)) = 0 from hwzero, add_zero]

/-- Under prescribed affine boundary displacement on expanding balls,
the stored-energy difference from the homogeneous reference converges
to Eshelby's interaction energy, including a prescribed transformation strain. -/
theorem tendsto_inhomogeneousDirichletStoredEnergy (e : Ellipsoid)
    (lam₀ mu₀ lam₁ mu₁ : ℝ) (remote transformation Q : Tensor 3)
    (hμ₀ : 0 < mu₀) (hb₀ : 0 < 3 * lam₀ + 2 * mu₀)
    (hμ₁ : 0 < mu₁) (hb₁ : 0 < 3 * lam₁ + 2 * mu₁)
    (hQ : Q.transpose = Q)
    (hm : MatchesInteriorStress e lam₀ mu₀ lam₁ mu₁ remote transformation Q)
    (u : ∀ r : ℝ, H10 (Metric.ball (0 : Vector 3) r))
    (hu : ∀ r (V : H10 (Metric.ball (0 : Vector 3) r)),
      inhomogeneousLameForm e lam₀ mu₀ lam₁ mu₁ (u r : G 3) V =
        inhomogeneousLoad e lam₀ mu₀ lam₁ mu₁ remote transformation V) :
    let A := remote + angularEshelby e lam₀ mu₀ Q
    let embed (r : ℝ) : WholeSpaceDisplacement :=
      ⟨u r, H10_mono (Set.subset_univ _) (u r).property⟩
    Filter.Tendsto (fun r => ∫ x in Metric.ball (0 : Vector 3) r,
        inhomogeneousStoredEnergyIncrement e lam₀ mu₀ lam₁ mu₁ remote transformation (embed r) x)
      Filter.atTop (𝓝 (-volume.real e.interior / 2 *
        (contract (LinearElasticity.stress lam₀ mu₀ remote) Q +
          contract (LinearElasticity.stress lam₁ mu₁ (A - transformation)) transformation))) := by
  intro A embed
  have ht := tendsto_inhomogeneousDirichletPotential e lam₀ mu₀ lam₁ mu₁ remote transformation
    Q hμ₀ hb₀ hμ₁ hb₁ hQ hm u hu
  dsimp only at ht
  rw [inhomogeneousRemoteStressPotential_fourier e lam₀ mu₀ lam₁ mu₁
    remote transformation Q hQ hμ₀ hb₀ hm] at ht
  apply ht.congr'
  obtain ⟨R, _, hR⟩ := e.isBounded_interior.subset_ball_lt 0 (0 : Vector 3)
  filter_upwards [Filter.eventually_ge_atTop R] with r hr
  exact (integral_inhomogeneousStoredEnergyIncrement_H10 e lam₀ mu₀ lam₁ mu₁ remote transformation
    Metric.isOpen_ball.measurableSet Metric.isBounded_ball
    (hR.trans (Metric.ball_subset_ball hr)) (u r)).symm

/-- At a whole-space equilibrium, the energy gap to a trial displacement
is exactly half the strain energy of the error. -/
theorem inhomogeneousPotential_sub_eq_errorEnergy (e : Ellipsoid)
    (lam₀ mu₀ lam₁ mu₁ : ℝ) (remote transformation : Tensor 3)
    (U V : WholeSpaceDisplacement)
    (he : IsInhomogeneousEquilibrium e lam₀ mu₀ lam₁ mu₁ remote transformation U) :
    inhomogeneousRemoteStressPotential e lam₀ mu₀ lam₁ mu₁ remote transformation V -
      inhomogeneousRemoteStressPotential e lam₀ mu₀ lam₁ mu₁ remote transformation U =
      inhomogeneousLameForm e lam₀ mu₀ lam₁ mu₁
        ((V : G 3) - (U : G 3)) ((V : G 3) - (U : G 3)) / 2 := by
  let B := inhomogeneousLameForm e lam₀ mu₀ lam₁ mu₁
  let L := inhomogeneousLoad e lam₀ mu₀ lam₁ mu₁ remote transformation
  have hb := (isInhomogeneousEquilibrium_iff_lameForm ..).mp he (V - U)
  change B U ((V : G 3) - (U : G 3)) = L ((V : G 3) - (U : G 3)) at hb
  have hc : B V U = B U V := inhomogeneousLameForm_comm e lam₀ mu₀ lam₁ mu₁ V U
  simp only [inhomogeneousRemoteStressPotential_eq_quadratic]
  change (B V V / 2 - L V + _) - (B U U / 2 - L U + _) =
    B ((V : G 3) - (U : G 3)) ((V : G 3) - (U : G 3)) / 2
  simp only [map_sub, sub_apply] at hb ⊢
  rw [hc]
  linarith

/-- The finite-ball equilibria converge strongly in strain to the
matched whole-space Fourier solution. -/
theorem tendsto_inhomogeneousDirichletStrain (e : Ellipsoid)
    (lam₀ mu₀ lam₁ mu₁ : ℝ) (remote transformation Q : Tensor 3)
    (hμ₀ : 0 < mu₀) (hb₀ : 0 < 3 * lam₀ + 2 * mu₀)
    (hμ₁ : 0 < mu₁) (hb₁ : 0 < 3 * lam₁ + 2 * mu₁)
    (hQ : Q.transpose = Q)
    (hm : MatchesInteriorStress e lam₀ mu₀ lam₁ mu₁ remote transformation Q)
    (u : ∀ r : ℝ, H10 (Metric.ball (0 : Vector 3) r))
    (hu : ∀ r (V : H10 (Metric.ball (0 : Vector 3) r)),
      inhomogeneousLameForm e lam₀ mu₀ lam₁ mu₁ (u r : G 3) V =
        inhomogeneousLoad e lam₀ mu₀ lam₁ mu₁ remote transformation V) :
    Filter.Tendsto (fun r => strain (u r : G 3)) Filter.atTop
      (𝓝 (strain (fourierEigenstrainDisplacement e lam₀ mu₀ Q hμ₀.ne' (by linarith)))) := by
  let U := fourierEigenstrainDisplacement e lam₀ mu₀ Q hμ₀.ne'
    (show lam₀ + 2 * mu₀ ≠ 0 by linarith)
  let embed (r : ℝ) : WholeSpaceDisplacement :=
    ⟨u r, H10_mono (Set.subset_univ _) (u r).property⟩
  let P := inhomogeneousRemoteStressPotential e lam₀ mu₀ lam₁ mu₁ remote transformation
  let c := min (min mu₀ (3 * lam₀ + 2 * mu₀)) (min mu₁ (3 * lam₁ + 2 * mu₁))
  have hc : 0 < c := lt_min (lt_min hμ₀ hb₀) (lt_min hμ₁ hb₁)
  have hc₀ : c ≤ min mu₀ (3 * lam₀ + 2 * mu₀) := min_le_left _ _
  have hc₁ : c ≤ min mu₁ (3 * lam₁ + 2 * mu₁) := min_le_right _ _
  have he : IsInhomogeneousEquilibrium e lam₀ mu₀ lam₁ mu₁ remote transformation U :=
    isInhomogeneousEquilibrium_of_matchesInteriorStress e lam₀ mu₀ lam₁ mu₁
      remote transformation Q hQ hμ₀ hb₀ hm
  have ht : Filter.Tendsto (fun r => P (embed r)) Filter.atTop (𝓝 (P U)) :=
    tendsto_inhomogeneousDirichletPotential e lam₀ mu₀ lam₁ mu₁ remote transformation
      Q hμ₀ hb₀ hμ₁ hb₁ hQ hm u hu
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have htol : 0 < c * ε ^ 2 / 2 := by positivity
  filter_upwards [Metric.tendsto_nhds.mp ht _ htol] with r hr
  have hl := inhomogeneousLameForm_strain_lower e lam₀ mu₀ lam₁ mu₁ c hc.le
    (hc₀.trans (min_le_left _ _)) (hc₀.trans (min_le_right _ _))
    (hc₁.trans (min_le_left _ _)) (hc₁.trans (min_le_right _ _)) ((u r : G 3) - (U : G 3))
  have hgap : P (embed r) - P U = inhomogeneousLameForm e lam₀ mu₀ lam₁ mu₁
      ((u r : G 3) - (U : G 3)) ((u r : G 3) - (U : G 3)) / 2 :=
    inhomogeneousPotential_sub_eq_errorEnergy e lam₀ mu₀ lam₁ mu₁ remote transformation U (embed r) he
  have hg : P (embed r) - P U < c * ε ^ 2 / 2 :=
    (le_abs_self _).trans_lt (by simpa only [Real.dist_eq] using hr)
  have hs : c * ‖strain ((u r : G 3) - (U : G 3))‖ ^ 2 < c * ε ^ 2 := by linarith
  have hsq : ‖strain ((u r : G 3) - (U : G 3))‖ ^ 2 < ε ^ 2 := by
    by_contra! h
    exact (not_lt_of_ge (mul_le_mul_of_nonneg_left h hc.le)) hs
  have hn : ‖strain ((u r : G 3) - (U : G 3))‖ < ε := by
    nlinarith [norm_nonneg (strain ((u r : G 3) - (U : G 3)))]
  simpa only [dist_eq_norm, map_sub] using hn

/-- The integral of each strain component over the inclusion converges
to its uniform whole-space value times the inclusion volume. -/
theorem tendsto_inhomogeneousDirichletInteriorStrainIntegral (e : Ellipsoid)
    (lam₀ mu₀ lam₁ mu₁ : ℝ) (remote transformation Q : Tensor 3)
    (hμ₀ : 0 < mu₀) (hb₀ : 0 < 3 * lam₀ + 2 * mu₀)
    (hμ₁ : 0 < mu₁) (hb₁ : 0 < 3 * lam₁ + 2 * mu₁)
    (hQ : Q.transpose = Q)
    (hm : MatchesInteriorStress e lam₀ mu₀ lam₁ mu₁ remote transformation Q)
    (u : ∀ r : ℝ, H10 (Metric.ball (0 : Vector 3) r))
    (hu : ∀ r (V : H10 (Metric.ball (0 : Vector 3) r)),
      inhomogeneousLameForm e lam₀ mu₀ lam₁ mu₁ (u r : G 3) V =
        inhomogeneousLoad e lam₀ mu₀ lam₁ mu₁ remote transformation V)
    (i j : Fin 3) :
    Filter.Tendsto (fun r => ∫ x in e.interior, strain (u r : G 3) i j x)
      Filter.atTop (𝓝 (volume.real e.interior * angularEshelby e lam₀ mu₀ Q i j)) := by
  let U := fourierEigenstrainDisplacement e lam₀ mu₀ Q hμ₀.ne'
    (show lam₀ + 2 * mu₀ ≠ 0 by linarith)
  let L : L2 3 →L[ℝ] ℝ :=
    innerSL ℝ (E := L2 3)
      (indicatorConstLp 2 e.isOpen_interior.measurableSet e.volume_interior_lt_top.ne 1)
  let projection : Mat 3 →L[ℝ] L2 3 :=
    (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 => L2 3) j).comp
      (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 => Vec 3) i)
  have he (W : Mat 3) : L (projection W) = ∫ x in e.interior, W i j x := by
    change inner ℝ (indicatorConstLp 2 e.isOpen_interior.measurableSet e.volume_interior_lt_top.ne 1)
      (W i j) = _
    simp only [L2.inner_indicatorConstLp_eq_setIntegral_inner, Real.inner_apply, one_mul]
  have ht : Filter.Tendsto (fun r => strain (u r : G 3)) Filter.atTop (𝓝 (strain U)) :=
    tendsto_inhomogeneousDirichletStrain e lam₀ mu₀ lam₁ mu₁ remote transformation Q
      hμ₀ hb₀ hμ₁ hb₁ hQ hm u hu
  have h := (L.comp projection).continuous.continuousAt.tendsto.comp ht
  change Filter.Tendsto (fun r => L (projection (strain (u r : G 3)))) Filter.atTop
    (𝓝 (L (projection (strain U)))) at h
  simp_rw [he] at h
  rw [integral_congr_ae (strain_fourierEigenstrainDisplacement_ae e lam₀ mu₀ Q hμ₀ hb₀ i j),
    integral_const, measureReal_restrict_apply_univ, smul_eq_mul] at h
  exact h

end LeanSolid.Elastostatics.Eshelby
