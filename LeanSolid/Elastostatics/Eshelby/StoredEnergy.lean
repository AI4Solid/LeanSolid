module

public import LeanSolid.Elastostatics.Eshelby.RegionEnergy
import Mathlib.Tactic.Ring

/-! # Whole-space elastic energy of the homogeneous inclusion -/

@[expose] public section

namespace LeanSolid.Elastostatics.Eshelby

open LeanSolid.Math MeasureTheory Sobolev

/-- Elastic energy integrated over both the inclusion and the matrix. -/
noncomputable def wholeSpaceStoredEnergy (e : Ellipsoid) (lam mu : ℝ)
    (εstar : Tensor 3) (U : WholeSpaceDisplacement) : ℝ :=
  ∫ x, LinearElasticity.energyDensity lam mu
    (weakStrainTensor U x - e.interior.indicator (fun _ => εstar) x)

theorem wholeSpaceStoredEnergy_eq (e : Ellipsoid) (lam mu : ℝ) (εstar : Tensor 3)
    (U : WholeSpaceDisplacement) :
    wholeSpaceStoredEnergy e lam mu εstar U =
      lameForm strain div mu lam (U : G 3) U / 2 -
        polarizationLoad e (LinearElasticity.stress lam mu εstar) U +
        volume.real e.interior * LinearElasticity.energyDensity lam mu εstar := by
  exact regionStoredEnergy_eq e.interior e.isOpen_interior.measurableSet
    e.volume_interior_lt_top.ne lam mu εstar U

/-- The total elastic energy equals minus half the uniform interior stress
contracted with the transformation strain and multiplied by the volume. -/
theorem wholeSpaceStoredEnergy_fourier (e : Ellipsoid) (lam mu : ℝ) (εstar : Tensor 3)
    (hε : εstar.transpose = εstar) (hμ : 0 < mu) (hbulk : 0 < 3 * lam + 2 * mu) :
    let hLong : lam + 2 * mu ≠ 0 := by linarith
    let U := fourierEigenstrainDisplacement e lam mu εstar hμ.ne' hLong
    wholeSpaceStoredEnergy e lam mu εstar U =
      -(volume.real e.interior *
        contract (LinearElasticity.stress lam mu (angularEshelby e lam mu εstar - εstar))
          εstar) / 2 := by
  intro hLong U
  have hU := fourierEigenstrainDisplacement_equilibrium e lam mu εstar hε hμ.ne' hLong
  have he := (isEigenstrainEquilibrium_iff_polarizationLoad e lam mu εstar U).mp hU U
  rw [wholeSpaceStoredEnergy_eq, ← he,
    lameForm_fourierEigenstrainDisplacement_self e lam mu εstar hε hμ hbulk,
    LinearElasticity.energyDensity_eq_half_stress_contract,
    sub_eq_add_neg (angularEshelby e lam mu εstar) εstar,
    ← neg_one_smul ℝ εstar, LinearElasticity.stress_add, LinearElasticity.stress_smul,
    contract_add_left, contract_smul_left,
    LinearElasticity.stress_contract_comm lam mu (angularEshelby e lam mu εstar) εstar]
  ring

theorem integrable_adjustedEnergyDensity (e : Ellipsoid) (lam mu : ℝ)
    (εstar : Tensor 3) (U : WholeSpaceDisplacement) :
    Integrable (fun x => LinearElasticity.energyDensity lam mu
      (weakStrainTensor U x - e.interior.indicator (fun _ => εstar) x)) := by
  exact integrable_regionAdjustedEnergyDensity e.interior e.isOpen_interior.measurableSet
    e.volume_interior_lt_top.ne lam mu εstar U

/-- Renormalized whole-space potential in a prescribed background strain
field. Subtract the background density and the work of its Cauchy stress
on the compatible strain increment pointwise before integrating. -/
noncomputable def backgroundStressPotential (e : Ellipsoid) (lam mu : ℝ)
    (εstar : Tensor 3) (background : Vector 3 → Tensor 3) (U : WholeSpaceDisplacement) : ℝ :=
  ∫ x, LinearElasticity.energyDensity lam mu
      (background x + (weakStrainTensor U x - e.interior.indicator (fun _ => εstar) x)) -
    LinearElasticity.energyDensity lam mu (background x) -
    contract (LinearElasticity.stress lam mu (background x)) (weakStrainTensor U x)

/-- The residual coupling with a nonuniform background stress is its
volume pairing with the transformation strain over the inclusion. Only
this local stress pairing needs to be integrable. -/
theorem backgroundStressPotential_eq (e : Ellipsoid) (lam mu : ℝ)
    (εstar : Tensor 3) (background : Vector 3 → Tensor 3) (U : WholeSpaceDisplacement)
    (hbackground : IntegrableOn (fun x =>
      contract (LinearElasticity.stress lam mu (background x)) εstar) e.interior) :
    backgroundStressPotential e lam mu εstar background U =
      wholeSpaceStoredEnergy e lam mu εstar U -
        ∫ x in e.interior, contract (LinearElasticity.stress lam mu (background x)) εstar := by
  exact regionBackgroundStressPotential_eq e.interior e.isOpen_interior.measurableSet
    e.volume_interior_lt_top.ne lam mu εstar background U hbackground

/-- At the whole-space equilibrium, the renormalized potential in a prescribed
background is the sum of the isolated inclusion self-energy and the local
interaction with the background Cauchy stress. -/
theorem backgroundStressPotential_fourier (e : Ellipsoid) (lam mu : ℝ)
    (εstar : Tensor 3) (background : Vector 3 → Tensor 3)
    (hε : εstar.transpose = εstar) (hμ : 0 < mu) (hbulk : 0 < 3 * lam + 2 * mu)
    (hbackground : IntegrableOn (fun x =>
      contract (LinearElasticity.stress lam mu (background x)) εstar) e.interior) :
    let hLong : lam + 2 * mu ≠ 0 := by linarith
    let U := fourierEigenstrainDisplacement e lam mu εstar hμ.ne' hLong
    backgroundStressPotential e lam mu εstar background U =
      -(volume.real e.interior *
        contract (LinearElasticity.stress lam mu (angularEshelby e lam mu εstar - εstar))
          εstar) / 2 -
        ∫ x in e.interior, contract (LinearElasticity.stress lam mu (background x)) εstar := by
  intro hLong U
  rw [backgroundStressPotential_eq e lam mu εstar background U hbackground]
  exact congrArg (fun W : ℝ => W - ∫ x in e.interior,
    contract (LinearElasticity.stress lam mu (background x)) εstar)
    (wholeSpaceStoredEnergy_fourier e lam mu εstar hε hμ hbulk)

/-- The finite whole-space potential under prescribed uniform remote stress. The
background energy and the work of the remote stress on the compatible strain
increment are subtracted pointwise before integration. -/
noncomputable def remoteStressPotential (e : Ellipsoid) (lam mu : ℝ)
    (εstar εRemote : Tensor 3) (U : WholeSpaceDisplacement) : ℝ :=
  ∫ x, LinearElasticity.energyDensity lam mu
      (εRemote + (weakStrainTensor U x - e.interior.indicator (fun _ => εstar) x)) -
    LinearElasticity.energyDensity lam mu εRemote -
    contract (LinearElasticity.stress lam mu εRemote) (weakStrainTensor U x)

/-- The load-controlled interaction term is minus the prescribed remote stress
contracted with the stress-free strain and multiplied by the inclusion volume. -/
theorem remoteStressPotential_eq (e : Ellipsoid) (lam mu : ℝ)
    (εstar εRemote : Tensor 3) (U : WholeSpaceDisplacement) :
    remoteStressPotential e lam mu εstar εRemote U = wholeSpaceStoredEnergy e lam mu εstar U -
      volume.real e.interior * contract (LinearElasticity.stress lam mu εRemote) εstar := by
  let c := contract (LinearElasticity.stress lam mu εRemote) εstar
  have hc : IntegrableOn (fun _ : Vector 3 => c) e.interior :=
    integrableOn_const (hs := e.volume_interior_lt_top.ne)
  change backgroundStressPotential e lam mu εstar (fun _ => εRemote) U =
    wholeSpaceStoredEnergy e lam mu εstar U - volume.real e.interior * c
  rw [backgroundStressPotential_eq e lam mu εstar (fun _ => εRemote) U hc]
  change wholeSpaceStoredEnergy e lam mu εstar U - (∫ _ in e.interior, c) = _
  rw [integral_const, measureReal_restrict_apply_univ, smul_eq_mul]

end LeanSolid.Elastostatics.Eshelby
