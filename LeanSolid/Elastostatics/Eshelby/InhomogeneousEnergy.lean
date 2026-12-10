module

public import LeanSolid.Elastostatics.Eshelby.EquivalentInclusion
import Mathlib.Tactic.Ring

/-! # Energy of an ellipsoidal inhomogeneity under prescribed remote stress -/

@[expose] public section

namespace LeanSolid.Elastostatics.Eshelby

open LeanSolid.Math MeasureTheory Sobolev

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

end LeanSolid.Elastostatics.Eshelby
