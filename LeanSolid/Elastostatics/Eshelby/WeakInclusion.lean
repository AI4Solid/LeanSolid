module

public import LeanSolid.Elastostatics.Eshelby.AngularTensor
public import LeanSolid.Elastostatics.Sobolev.Existence
public import LeanSolid.Elastostatics.Sobolev.VariableLamé
public import LeanSolid.Elastostatics.Sobolev.WholeSpaceGradient
public import LeanSolid.LinearElasticity.SmallStrain
import Mathlib.Tactic.Linarith

/-! # Whole-space eigenstrain equilibrium for an ellipsoid

The principal frame is Cartesian and the inclusion has the same Lamé
stiffness as the matrix. The polarization stress is supported on the
ellipsoid. Weak equilibrium uses the whole-space displacement-gradient
graph, with the far-field rigid displacement fixed by square integrability.
-/

@[expose] public section

namespace LeanSolid.Elastostatics.Eshelby

open LeanSolid.Math MeasureTheory Sobolev
open scoped ContDiff

/-- The whole-space Sobolev graph for a localized displacement perturbation. -/
noncomputable abbrev WholeSpaceDisplacement := H10 (Set.univ : Set (Vector 3))

theorem Ellipsoid.volume_interior_lt_top (e : Ellipsoid) : volume e.interior < ⊤ :=
  e.isBounded_interior.measure_lt_top

/-- The work of a constant stress on a finite-measure region is a
continuous linear functional of the whole-space strain graph. -/
noncomputable def constantStressWorkOn (s : Set (Vector 3)) (hs : MeasurableSet s)
    (hf : volume s ≠ ⊤) (τ : Tensor 3) : G 3 →L[ℝ] ℝ :=
  ∑ i, ∑ j, ((innerSL ℝ (E := L2 3))
    (indicatorConstLp 2 hs hf (τ i j))).comp
      (strainComponent i j)

theorem constantStressWorkOn_apply (s : Set (Vector 3)) (hs : MeasurableSet s)
    (hf : volume s ≠ ⊤) (τ : Tensor 3) (U : G 3) :
    constantStressWorkOn s hs hf τ U = ∫ x in s, contract τ (fun i j => strain U i j x) := by
  have hi (i j : Fin 3) : IntegrableOn (fun x => τ i j * strain U i j x) s :=
    (integrableOn_Lp_of_measure_ne_top (strain U i j) (by norm_num) hf).const_mul _
  unfold constantStressWorkOn contract
  simp only [sum_apply, ContinuousLinearMap.comp_apply, strainComponent_apply,
    innerSL_apply_apply, L2.inner_indicatorConstLp_eq_setIntegral_inner, Real.inner_apply]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => hi i j)]

/-- Polarization work supported on the ellipsoid. -/
noncomputable def polarizationLoad (e : Ellipsoid) (τ : Tensor 3) : G 3 →L[ℝ] ℝ :=
  constantStressWorkOn e.interior e.isOpen_interior.measurableSet e.volume_interior_lt_top.ne τ

theorem polarizationLoad_apply (e : Ellipsoid) (τ : Tensor 3) (U : G 3) :
    polarizationLoad e τ U = ∫ x in e.interior, contract τ (fun i j => strain U i j x) :=
  constantStressWorkOn_apply _ _ _ τ U

/-- Polarization work is linear in the constant stress, with coefficients
given by the integrals of the test strain components over the inclusion. -/
theorem polarizationLoad_eq_contract_integral (e : Ellipsoid) (τ : Tensor 3) (U : G 3) :
    polarizationLoad e τ U = contract τ (fun i j => ∫ x in e.interior, strain U i j x) := by
  unfold polarizationLoad constantStressWorkOn contract
  simp only [sum_apply, ContinuousLinearMap.comp_apply, strainComponent_apply,
    innerSL_apply_apply, L2.inner_indicatorConstLp_eq_setIntegral_inner, Real.inner_apply,
    integral_const_mul]

/-- Weak equilibrium for a constant transformation strain prescribed inside
the ellipsoid, with no applied load. The right-hand side is the virtual
work of the polarization stress on the strain of the test displacement. -/
noncomputable def IsEigenstrainEquilibrium (e : Ellipsoid) (lam mu : ℝ)
    (εstar : Tensor 3) (U : WholeSpaceDisplacement) : Prop :=
  ∀ V : WholeSpaceDisplacement,
    lameForm strain div mu lam (U : G 3) (V : G 3) =
      ∫ x in e.interior, contract (LinearElasticity.stress lam mu εstar)
        (fun i j => strain (V : G 3) i j x)

theorem isEigenstrainEquilibrium_iff_polarizationLoad (e : Ellipsoid) (lam mu : ℝ)
    (εstar : Tensor 3) (U : WholeSpaceDisplacement) :
    IsEigenstrainEquilibrium e lam mu εstar U ↔
      ∀ V : WholeSpaceDisplacement,
        lameForm strain div mu lam (U : G 3) (V : G 3) =
          polarizationLoad e (LinearElasticity.stress lam mu εstar) (V : G 3) := by
  simp only [IsEigenstrainEquilibrium, polarizationLoad_apply]

/-- Any two equilibria for the same inclusion have identical weak gradients.
The whole-space Korn identity puts the zero energy of their difference
in terms of the gradient and divergence norms. -/
theorem grad_eq_of_eigenstrainEquilibrium {e : Ellipsoid} {lam mu : ℝ} {εstar : Tensor 3}
    {U V : WholeSpaceDisplacement} (hμ : 0 < mu) (hbulk : 0 < 3 * lam + 2 * mu)
    (hU : IsEigenstrainEquilibrium e lam mu εstar U)
    (hV : IsEigenstrainEquilibrium e lam mu εstar V) :
    grad (U : G 3) = grad (V : G 3) := by
  let W : WholeSpaceDisplacement := U - V
  have hzero : lameForm strain div mu lam (W : G 3) (W : G 3) = 0 := by
    change lameForm strain div mu lam ((U : G 3) - (V : G 3)) (W : G 3) = 0
    rw [map_sub, sub_apply, hU W, hV W, sub_self]
  rw [lameForm_self] at hzero
  have hk := congrArg (fun t : ℝ => mu * t) (korn_identity W.property)
  have hlam : 0 ≤ lam + mu := by linarith
  have hprod : mu * ‖grad (W : G 3)‖ ^ 2 = 0 := by
    nlinarith only [hzero, hk, mul_nonneg hlam (sq_nonneg ‖div (W : G 3)‖),
      mul_nonneg hμ.le (sq_nonneg ‖grad (W : G 3)‖)]
  have hg : grad (W : G 3) = 0 := by
    simpa [hμ.ne'] using hprod
  change grad ((U : G 3) - (V : G 3)) = 0 at hg
  exact sub_eq_zero.mp (by simpa only [map_sub] using hg)

/-- Any two whole-space equilibria for the same eigenstrain coincide. -/
theorem eq_of_eigenstrainEquilibrium {e : Ellipsoid} {lam mu : ℝ} {εstar : Tensor 3}
    {U V : WholeSpaceDisplacement} (hμ : 0 < mu) (hbulk : 0 < 3 * lam + 2 * mu)
    (hU : IsEigenstrainEquilibrium e lam mu εstar U)
    (hV : IsEigenstrainEquilibrium e lam mu εstar V) : U = V := by
  have hdiff : (U : G 3) - (V : G 3) = 0 :=
    eq_zero_of_grad_eq_zero_wholeSpace
      (WholeSpaceDisplacement.sub_mem U.property V.property)
      (by rw [map_sub, grad_eq_of_eigenstrainEquilibrium hμ hbulk hU hV, sub_self])
  exact Subtype.ext (sub_eq_zero.mp hdiff)

/-- Statement of the three-dimensional homogeneous inclusion theorem.
The weak solution is unique in the whole-space graph. In the open ellipsoid
its displacement has a classical representative whose total infinitesimal
strain equals the angular Eshelby integral pointwise. -/
def UniformInteriorTheorem : Prop :=
  ∀ (e : Ellipsoid) (lam mu : ℝ), 0 < mu → 0 < 3 * lam + 2 * mu →
    ∀ εstar : Tensor 3, εstar.transpose = εstar →
    ∃ U : WholeSpaceDisplacement,
      IsEigenstrainEquilibrium e lam mu εstar U ∧
      (∀ V, IsEigenstrainEquilibrium e lam mu εstar V → V = U) ∧
      ∃ u : Vector 3 → Vector 3,
        ContDiffOn ℝ 1 u e.interior ∧
        (∀ i, (fun x => u x i) =ᵐ[volume.restrict e.interior]
          ((U : G 3).ofLp.1 i : Vector 3 → ℝ)) ∧
        ∀ x ∈ e.interior, LinearElasticity.strainField u x = angularEshelby e lam mu εstar

end LeanSolid.Elastostatics.Eshelby
