module

public import LeanSolid.Elastostatics.Eshelby.RadialInversion

/-! # Weak interior strain and constitutive stress of the ellipsoid -/

@[expose] public section

namespace LeanSolid.Elastostatics.Eshelby

open LeanSolid.Math MeasureTheory Sobolev

/-- The Sobolev gradient equals the constant gradient of the affine
interior displacement. -/
theorem grad_fourierEigenstrainDisplacement_ae (e : Ellipsoid) (lam mu : ℝ)
    (εstar : Tensor 3) (hμ : mu ≠ 0) (hLong : lam + 2 * mu ≠ 0) (i j : Fin 3) :
    let U := fourierEigenstrainDisplacement e lam mu εstar hμ hLong
    (grad (U : G 3) i j : Vector 3 → ℝ) =ᵐ[volume.restrict e.interior]
      fun _ => angularGradient e lam mu (LinearElasticity.stress lam mu εstar) i j := by
  intro U
  let τ := LinearElasticity.stress lam mu εstar
  let M := angularGradient e lam mu τ
  let L : Vector 3 →L[ℝ] Vector 3 := M.toLin'.toContinuousLinearMap
  let Li : Vector 3 →L[ℝ] ℝ := (ContinuousLinearMap.proj i).comp L
  let f (x : Vector 3) := Li (x - e.center)
  have hf : ContDiff ℝ 1 f := Li.contDiff.comp (contDiff_id.sub contDiff_const)
  have hrep : (disp (U : G 3) i : Vector 3 → ℝ) =ᵐ[volume.restrict e.interior] f := by
    filter_upwards [(angularDisplacement_ae_eq_fourierEigenstrainDisplacement
      e lam mu εstar hμ hLong i).symm, ae_restrict_mem e.isOpen_interior.measurableSet]
      with x hx hm
    exact hx.trans (congrFun (angularDisplacement_eq_mulVec e lam mu τ hμ hLong hm) i)
  have h := grad_ae_eq_partialDeriv U.property e.isOpen_interior i j hf hrep
  filter_upwards [h] with x hx
  rw [hx]
  have hd : HasFDerivAt f Li x := by
    have he : f = fun y => Li y - Li e.center := funext fun y => map_sub Li y e.center
    rw [he]
    exact Li.hasFDerivAt.sub_const _
  rw [partialDeriv, hd.fderiv]
  change (M.mulVec (Pi.single j 1)) i = M i j
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

/-- The weak strain in the inclusion is the angular Eshelby tensor applied
to the eigenstrain. -/
theorem strain_fourierEigenstrainDisplacement_ae (e : Ellipsoid) (lam mu : ℝ)
    (εstar : Tensor 3) (hμ : 0 < mu) (hbulk : 0 < 3 * lam + 2 * mu) (i j : Fin 3) :
    let hLong : lam + 2 * mu ≠ 0 := by linarith
    let U := fourierEigenstrainDisplacement e lam mu εstar hμ.ne' hLong
    (strain (U : G 3) i j : Vector 3 → ℝ) =ᵐ[volume.restrict e.interior]
      fun _ => angularEshelby e lam mu εstar i j := by
  intro hLong U
  let G := grad (U : Sobolev.G 3)
  rw [strain_apply]
  filter_upwards [ae_restrict_of_ae (Lp.coeFn_smul (1 / 2 : ℝ) (G i j + G j i)),
    ae_restrict_of_ae (Lp.coeFn_add (G i j) (G j i)),
    grad_fourierEigenstrainDisplacement_ae e lam mu εstar hμ.ne' hLong i j,
    grad_fourierEigenstrainDisplacement_ae e lam mu εstar hμ.ne' hLong j i,
    ae_restrict_mem e.isOpen_interior.measurableSet] with x hs ha hij hji hx
  change ((1 / 2 : ℝ) • (G i j + G j i)) x = _
  rw [hs]
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul] at ha ⊢
  rw [ha, hij, hji]
  have h := strainField_angularEigenstrain e lam mu εstar hμ hbulk hx
  unfold LinearElasticity.strainField LinearElasticity.strain at h
  rw [displacementGradient_angularDisplacement e lam mu _ hμ.ne' hLong hx] at h
  exact congrFun (congrFun h i) j

/-- Constitutive stress of a whole-space eigenstrain displacement, using
the prescribed strain on the inclusion and zero eigenstrain outside. -/
noncomputable def eigenstrainStress (e : Ellipsoid) (lam mu : ℝ) (εstar : Tensor 3)
    (U : WholeSpaceDisplacement) (x : Vector 3) : Tensor 3 :=
  LinearElasticity.stress lam mu
    (Matrix.of (fun i j => strain (U : G 3) i j x) - e.interior.indicator (fun _ => εstar) x)

/-- The constrained ellipsoid has uniform interior constitutive stress. -/
theorem eigenstrainStress_fourierInterior_ae (e : Ellipsoid) (lam mu : ℝ)
    (εstar : Tensor 3) (hμ : 0 < mu) (hbulk : 0 < 3 * lam + 2 * mu) :
    let hLong : lam + 2 * mu ≠ 0 := by linarith
    let U := fourierEigenstrainDisplacement e lam mu εstar hμ.ne' hLong
    eigenstrainStress e lam mu εstar U =ᵐ[volume.restrict e.interior]
      fun _ => LinearElasticity.stress lam mu (angularEshelby e lam mu εstar - εstar) := by
  intro hLong U
  have h (i j : Fin 3) := strain_fourierEigenstrainDisplacement_ae e lam mu εstar hμ hbulk i j
  filter_upwards [ae_all_iff.mpr (fun i => ae_all_iff.mpr (h i)),
    ae_restrict_mem e.isOpen_interior.measurableSet] with x hx hm
  have he : Matrix.of (fun i j => strain (U : G 3) i j x) = angularEshelby e lam mu εstar := by
    funext i j
    exact hx i j
  rw [eigenstrainStress, he, Set.indicator_of_mem hm]

/-- The polarization work of a displacement with constant interior strain
is the corresponding tensor contraction times the inclusion volume. -/
theorem polarizationLoad_eq_volume_mul_contract (e : Ellipsoid) (τ A : Tensor 3) (U : G 3)
    (hA : ∀ i j, (strain U i j : Vector 3 → ℝ) =ᵐ[volume.restrict e.interior] fun _ => A i j) :
    polarizationLoad e τ U = volume.real e.interior * contract τ A := by
  rw [polarizationLoad_apply]
  calc
    _ = ∫ _ in e.interior, contract τ A := by
      apply integral_congr_ae
      filter_upwards [ae_all_iff.mpr (fun i => ae_all_iff.mpr (hA i))] with x hx
      congr 1
      funext i j
      exact hx i j
    _ = _ := by rw [integral_const, measureReal_restrict_apply_univ, smul_eq_mul]

/-- The homogeneous solution's Lamé quadratic form equals the work of the
prescribed polarization on the uniform constrained strain. -/
theorem lameForm_fourierEigenstrainDisplacement_self (e : Ellipsoid) (lam mu : ℝ)
    (εstar : Tensor 3) (hε : εstar.transpose = εstar)
    (hμ : 0 < mu) (hbulk : 0 < 3 * lam + 2 * mu) :
    let hLong : lam + 2 * mu ≠ 0 := by linarith
    let U := fourierEigenstrainDisplacement e lam mu εstar hμ.ne' hLong
    lameForm strain div mu lam (U : G 3) (U : G 3) =
      volume.real e.interior *
        contract (LinearElasticity.stress lam mu εstar) (angularEshelby e lam mu εstar) := by
  intro hLong U
  have hU := fourierEigenstrainDisplacement_equilibrium e lam mu εstar hε hμ.ne' hLong
  calc
    _ = polarizationLoad e (LinearElasticity.stress lam mu εstar) (U : G 3) :=
      (isEigenstrainEquilibrium_iff_polarizationLoad e lam mu εstar U).mp hU U
    _ = _ := polarizationLoad_eq_volume_mul_contract e _ _ _
      (strain_fourierEigenstrainDisplacement_ae e lam mu εstar hμ hbulk)

/-- The energy stored inside the inclusion is its volume times the
uniform elastic energy density. -/
theorem integral_interiorStoredEnergy_fourier (e : Ellipsoid) (lam mu : ℝ)
    (εstar : Tensor 3) (hμ : 0 < mu) (hbulk : 0 < 3 * lam + 2 * mu) :
    let hLong : lam + 2 * mu ≠ 0 := by linarith
    let U := fourierEigenstrainDisplacement e lam mu εstar hμ.ne' hLong
    let A := angularEshelby e lam mu εstar - εstar
    (∫ x in e.interior, contract (eigenstrainStress e lam mu εstar U x)
      (Matrix.of (fun i j => strain (U : G 3) i j x) - εstar) / 2) =
      volume.real e.interior * (contract (LinearElasticity.stress lam mu A) A / 2) := by
  intro hLong U A
  have hs := eigenstrainStress_fourierInterior_ae e lam mu εstar hμ hbulk
  have h (i j : Fin 3) := strain_fourierEigenstrainDisplacement_ae e lam mu εstar hμ hbulk i j
  calc
    _ = ∫ _ in e.interior, contract (LinearElasticity.stress lam mu A) A / 2 := by
      apply integral_congr_ae
      filter_upwards [hs, ae_all_iff.mpr (fun i => ae_all_iff.mpr (h i))] with x hx he
      have hmat : Matrix.of (fun i j => strain (U : G 3) i j x) =
          angularEshelby e lam mu εstar := by
        funext i j
        exact he i j
      rw [hx, hmat]
    _ = _ := by rw [integral_const, measureReal_restrict_apply_univ, smul_eq_mul]

end LeanSolid.Elastostatics.Eshelby
