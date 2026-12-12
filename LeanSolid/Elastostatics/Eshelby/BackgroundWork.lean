module

public import LeanSolid.Elastostatics.Eshelby.StoredEnergy
public import LeanSolid.Elastostatics.Eshelby.EllipsoidSlices
public import LeanSolid.ContinuumMechanics.EnergyBalance
import LeanSolid.ContinuumMechanics.Theorems
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! # Traction work of a background stress on the transformation displacement -/

@[expose] public section

namespace LeanSolid.Elastostatics.Eshelby

open LeanSolid.Math LeanSolid.ContinuumMechanics MeasureTheory
open scoped Matrix

/-- The affine displacement with gradient equal to the prescribed uniform
transformation strain in Cartesian principal coordinates. -/
noncomputable def transformationDisplacement (e : Ellipsoid) (εstar : Tensor 3)
    (x : Vector 3) : Vector 3 := εstar *ᵥ (x - e.center)

theorem hasFDerivAt_transformationDisplacement (e : Ellipsoid) (εstar : Tensor 3)
    (x : Vector 3) : HasFDerivAt (transformationDisplacement e εstar)
      (Matrix.toLin' εstar).toContinuousLinearMap x := by
  let L := (Matrix.toLin' εstar).toContinuousLinearMap
  have h := (L.hasFDerivAt (x := x)).sub_const (L e.center)
  have he : transformationDisplacement e εstar = fun y => L y - L e.center := by
    funext y
    change L (y - e.center) = L y - L e.center
    exact L.map_sub y e.center
  rw [he]
  exact h

theorem deformationGradient_transformationDisplacement (e : Ellipsoid) (εstar : Tensor 3)
    (x : Vector 3) : deformationGradient (transformationDisplacement e εstar) x = εstar := by
  have h := hasFDerivAt_transformationDisplacement e εstar x
  rw [deformationGradient_eq_toMatrix h.differentiableAt, h.fderiv]
  exact LinearMap.toMatrix'_toLin' εstar

/-- In a body-force-free background, the interaction density is the
divergence of the traction-work flux of the affine transformation field. -/
theorem spatialDivergence_transformationWork (e : Ellipsoid) (εstar : Tensor 3)
    (σ : Vector 3 → Tensor 3) (hσ : ∀ i j, Differentiable ℝ (fun x => σ x i j))
    (x : Vector 3) (hdiv : tensorDivergence σ x = 0) :
    spatialDivergence (stressPowerFlux σ (transformationDisplacement e εstar)) x =
      contract (σ x) εstar := by
  have hv : Differentiable ℝ (transformationDisplacement e εstar) :=
    fun x => (hasFDerivAt_transformationDisplacement e εstar x).differentiableAt
  have hcomp (i : Fin 3) : Differentiable ℝ (fun y => transformationDisplacement e εstar y i) := by
    change Differentiable ℝ ((fun z : Vector 3 => z i) ∘ transformationDisplacement e εstar)
    exact (differentiable_apply i).comp hv
  rw [spatialDivergence_stressPowerFlux σ (transformationDisplacement e εstar) hσ
      hcomp,
    hdiv, dotProduct_zero, zero_add, deformationGradient_transformationDisplacement]

/-- Outward flux in coordinate-graph form. For each Cartesian component,
the two graphs carry opposite projected area orientations. The integral
in that summand uses Lebesgue area in the two transverse coordinates. -/
noncomputable def ellipsoidGraphFlux (e : Ellipsoid) (w : Vector 3 → Vector 3) : ℝ :=
  ∑ i, let b := fun y : Vector 2 => e.sliceBudget i (i.insertNth (e.center i) y)
    let r := fun y => e.semiaxis i * Real.sqrt (b y)
    ∫ y in {y | 0 < b y},
      w (i.insertNth (e.center i + r y) y) i - w (i.insertNth (e.center i - r y) y) i

theorem integral_spatialDivergence_ellipsoidGraph (e : Ellipsoid) (w : Vector 3 → Vector 3)
    (hw : ∀ i, ContDiff ℝ 1 (fun x => w x i)) :
    (∫ x in e.interior, spatialDivergence w x) = ellipsoidGraphFlux e w := by
  let f (i : Fin 3) := partialDeriv (fun x => w x i) i
  have hi (i : Fin 3) : IntegrableOn (f i) e.interior := by
    have hc : Continuous (f i) :=
      ((hw i).continuous_fderiv one_ne_zero).clm_apply continuous_const
    exact (hc.continuousOn.integrableOn_compact e.isBounded_interior.isCompact_closure).mono_set
      subset_closure
  change (∫ x in e.interior, ∑ i, f i x) = _
  rw [integral_finsetSum _ (fun i _ => hi i)]
  apply Finset.sum_congr rfl
  intro i _
  exact e.integral_partialDeriv_eq_graphDifference i _ (hw i) (hi i)

/-- Integration by parts for the background stress paired with the affine
transformation. The stress divergence is taken in the physical coordinates. -/
theorem integral_backgroundStress_eq_graphWork_sub_divergence (e : Ellipsoid) (εstar : Tensor 3)
    (σ : Vector 3 → Tensor 3) (hσ : ∀ i j, ContDiff ℝ 1 (fun x => σ x i j)) :
    (∫ x in e.interior, contract (σ x) εstar) =
      ellipsoidGraphFlux e (stressPowerFlux σ (transformationDisplacement e εstar)) -
        ∫ x in e.interior, transformationDisplacement e εstar x ⬝ᵥ tensorDivergence σ x := by
  let v := transformationDisplacement e εstar
  have hv : ContDiff ℝ 1 v := by
    let L := (Matrix.toLin' εstar).toContinuousLinearMap
    change ContDiff ℝ 1 (fun x => L (x - e.center))
    exact L.contDiff.comp (contDiff_id.sub contDiff_const)
  have hcomp (i : Fin 3) : ContDiff ℝ 1 (fun x => v x i) := by
    change ContDiff ℝ 1 ((fun z : Vector 3 => z i) ∘ v)
    exact (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) i).comp hv
  have hw (j : Fin 3) : ContDiff ℝ 1 (fun x => stressPowerFlux σ v x j) := by
    change ContDiff ℝ 1 (fun x => ∑ i, σ x i j * v x i)
    exact ContDiff.sum fun i _ => (hσ i j).mul (hcomp i)
  have hcont (g : Vector 3 → ℝ) (hg : Continuous g) : IntegrableOn g e.interior :=
    (hg.continuousOn.integrableOn_compact e.isBounded_interior.isCompact_closure).mono_set
      subset_closure
  have hwork : IntegrableOn (fun x => v x ⬝ᵥ tensorDivergence σ x) e.interior := by
    apply hcont
    change Continuous (fun x => ∑ i, v x i * ∑ j, partialDeriv (fun y => σ y i j) j x)
    exact continuous_finsetSum _ fun i _ => (hcomp i).continuous.mul
      (continuous_finsetSum _ fun j _ =>
        ((hσ i j).continuous_fderiv one_ne_zero).clm_apply continuous_const)
  have hcoupling : IntegrableOn (fun x => contract (σ x) εstar) e.interior := by
    apply hcont
    change Continuous (fun x => ∑ i, ∑ j, σ x i j * εstar i j)
    exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      (hσ i j).continuous.mul continuous_const
  apply eq_sub_of_add_eq
  rw [← integral_add hcoupling hwork, ← integral_spatialDivergence_ellipsoidGraph e _ hw]
  apply setIntegral_congr_fun e.isOpen_interior.measurableSet
  intro x _
  change contract (σ x) εstar + v x ⬝ᵥ tensorDivergence σ x = _
  rw [add_comm]
  have hg : deformationGradient v x = εstar := deformationGradient_transformationDisplacement e εstar x
  rw [spatialDivergence_stressPowerFlux σ v
    (fun i j => (hσ i j).differentiable one_ne_zero)
    (fun i => (hcomp i).differentiable one_ne_zero) x, hg]

/-- The ellipsoid's volume coupling with a divergence-free background stress
equals its outward traction work in coordinate-graph form. -/
theorem integral_backgroundStress_eq_graphWork (e : Ellipsoid) (εstar : Tensor 3)
    (σ : Vector 3 → Tensor 3) (hσ : ∀ i j, ContDiff ℝ 1 (fun x => σ x i j))
    (hdiv : ∀ x ∈ e.interior, tensorDivergence σ x = 0) :
    (∫ x in e.interior, contract (σ x) εstar) =
      ellipsoidGraphFlux e (stressPowerFlux σ (transformationDisplacement e εstar)) := by
  rw [integral_backgroundStress_eq_graphWork_sub_divergence e εstar σ hσ]
  have hz : (∫ x in e.interior, transformationDisplacement e εstar x ⬝ᵥ tensorDivergence σ x) = 0 := by
    calc
      _ = ∫ _ in e.interior, (0 : ℝ) :=
        setIntegral_congr_fun e.isOpen_interior.measurableSet fun x hx => by
          rw [hdiv x hx, dotProduct_zero]
      _ = 0 := by simp
  rw [hz, sub_zero]

/-- If the background stress balances a body force per unit volume, its
volume coupling equals outward traction work plus body-force work. -/
theorem integral_backgroundStress_eq_graphWork_add_body (e : Ellipsoid) (εstar : Tensor 3)
    (σ : Vector 3 → Tensor 3) (body : Vector 3 → Vector 3)
    (hσ : ∀ i j, ContDiff ℝ 1 (fun x => σ x i j))
    (hbalance : ∀ x ∈ e.interior, tensorDivergence σ x + body x = 0) :
    (∫ x in e.interior, contract (σ x) εstar) =
      ellipsoidGraphFlux e (stressPowerFlux σ (transformationDisplacement e εstar)) +
        ∫ x in e.interior, transformationDisplacement e εstar x ⬝ᵥ body x := by
  rw [integral_backgroundStress_eq_graphWork_sub_divergence e εstar σ hσ]
  have h : (∫ x in e.interior, transformationDisplacement e εstar x ⬝ᵥ tensorDivergence σ x) =
      ∫ x in e.interior, -(transformationDisplacement e εstar x ⬝ᵥ body x) := by
    apply setIntegral_congr_fun e.isOpen_interior.measurableSet
    intro x hx
    dsimp only
    rw [eq_neg_of_add_eq_zero_left (hbalance x hx), dotProduct_neg]
  rw [h, integral_neg, sub_neg_eq_add]

/-- With zero background body force in the ellipsoid, the load-controlled
potential is the isolated energy minus the outward traction work. -/
theorem backgroundStressPotential_eq_graphWork (e : Ellipsoid) (lam mu : ℝ)
    (εstar : Tensor 3) (background : Vector 3 → Tensor 3) (U : WholeSpaceDisplacement)
    (hσ : ∀ i j, ContDiff ℝ 1 (fun x => LinearElasticity.stress lam mu (background x) i j))
    (hdiv : ∀ x ∈ e.interior,
      tensorDivergence (fun y => LinearElasticity.stress lam mu (background y)) x = 0) :
    backgroundStressPotential e lam mu εstar background U =
      wholeSpaceStoredEnergy e lam mu εstar U - ellipsoidGraphFlux e
        (stressPowerFlux (fun x => LinearElasticity.stress lam mu (background x))
          (transformationDisplacement e εstar)) := by
  let σ (x : Vector 3) := LinearElasticity.stress lam mu (background x)
  have hc : Continuous (fun x => contract (σ x) εstar) := by
    change Continuous (fun x => ∑ i, ∑ j, σ x i j * εstar i j)
    exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      (hσ i j).continuous.mul continuous_const
  have hi : IntegrableOn (fun x => contract (σ x) εstar) e.interior :=
    (hc.continuousOn.integrableOn_compact e.isBounded_interior.isCompact_closure).mono_set
      subset_closure
  rw [backgroundStressPotential_eq e lam mu εstar background U hi]
  exact congrArg (wholeSpaceStoredEnergy e lam mu εstar U - ·)
    (integral_backgroundStress_eq_graphWork e εstar σ hσ hdiv)

end LeanSolid.Elastostatics.Eshelby
