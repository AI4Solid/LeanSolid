module

public import LeanSolid.Elastostatics.Eshelby.SectionFlux
import LeanSolid.ContinuumMechanics.Theorems
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! # Classical transformation work on multiply intersected regions -/

@[expose] public section
namespace LeanSolid.Elastostatics.Eshelby
open LeanSolid.Math LeanSolid.ContinuumMechanics MeasureTheory
open scoped Matrix

/-- The affine displacement with gradient equal to the prescribed uniform
transformation strain in Cartesian principal coordinates. -/
noncomputable def affineTransformation (a : Vector 3) (εstar : Tensor 3)
    (x : Vector 3) : Vector 3 := εstar *ᵥ (x - a)

theorem hasFDerivAt_affineTransformation (a : Vector 3) (εstar : Tensor 3)
    (x : Vector 3) : HasFDerivAt (affineTransformation a εstar)
      (Matrix.toLin' εstar).toContinuousLinearMap x := by
  let L := (Matrix.toLin' εstar).toContinuousLinearMap
  have h := (L.hasFDerivAt (x := x)).sub_const (L a)
  have he : affineTransformation a εstar = fun y => L y - L a := by
    funext y
    change L (y - a) = L y - L a
    exact L.map_sub y a
  rw [he]
  exact h

theorem deformationGradient_affineTransformation (a : Vector 3) (εstar : Tensor 3)
    (x : Vector 3) : deformationGradient (affineTransformation a εstar) x = εstar := by
  have h := hasFDerivAt_affineTransformation a εstar x
  rw [deformationGradient_eq_toMatrix h.differentiableAt, h.fderiv]
  exact LinearMap.toMatrix'_toLin' εstar

variable {s : Set (Vector 3)} (S : AxialSections s) (ms : MeasurableSet s)
  (hs : Bornology.IsBounded s)

include ms hs

/-- Integration by parts for the background stress paired with the affine
transformation. The stress divergence is taken in the physical coordinates. -/
theorem integral_backgroundStress_eq_sectionWork_sub_divergence (a : Vector 3) (εstar : Tensor 3)
    (σ : Vector 3 → Tensor 3) (hσ : ∀ i j, ContDiff ℝ 1 (fun x => σ x i j)) :
    (∫ x in s, contract (σ x) εstar) =
      S.flux (stressPowerFlux σ (affineTransformation a εstar)) -
        ∫ x in s, affineTransformation a εstar x ⬝ᵥ tensorDivergence σ x := by
  let v := affineTransformation a εstar
  have hv : ContDiff ℝ 1 v := by
    let L := (Matrix.toLin' εstar).toContinuousLinearMap
    change ContDiff ℝ 1 (fun x => L (x - a))
    exact L.contDiff.comp (contDiff_id.sub contDiff_const)
  have hcomp (i : Fin 3) : ContDiff ℝ 1 (fun x => v x i) := by
    change ContDiff ℝ 1 ((fun z : Vector 3 => z i) ∘ v)
    exact (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) i).comp hv
  have hw (j : Fin 3) : ContDiff ℝ 1 (fun x => stressPowerFlux σ v x j) := by
    change ContDiff ℝ 1 (fun x => ∑ i, σ x i j * v x i)
    exact ContDiff.sum fun i _ => (hσ i j).mul (hcomp i)
  have hcont (g : Vector 3 → ℝ) (hg : Continuous g) : IntegrableOn g s :=
    (hg.continuousOn.integrableOn_compact hs.isCompact_closure).mono_set
      subset_closure
  have hwork : IntegrableOn (fun x => v x ⬝ᵥ tensorDivergence σ x) s := by
    apply hcont
    change Continuous (fun x => ∑ i, v x i * ∑ j, partialDeriv (fun y => σ y i j) j x)
    exact continuous_finsetSum _ fun i _ => (hcomp i).continuous.mul
      (continuous_finsetSum _ fun j _ =>
        ((hσ i j).continuous_fderiv one_ne_zero).clm_apply continuous_const)
  have hcoupling : IntegrableOn (fun x => contract (σ x) εstar) s := by
    apply hcont
    change Continuous (fun x => ∑ i, ∑ j, σ x i j * εstar i j)
    exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      (hσ i j).continuous.mul continuous_const
  apply eq_sub_of_add_eq
  rw [← integral_add hcoupling hwork, ← S.integral_divergence ms hs _ hw]
  apply setIntegral_congr_fun ms
  intro x _
  change contract (σ x) εstar + v x ⬝ᵥ tensorDivergence σ x = _
  rw [add_comm]
  have hg : deformationGradient v x = εstar := deformationGradient_affineTransformation a εstar x
  rw [spatialDivergence_stressPowerFlux σ v
    (fun i j => (hσ i j).differentiable one_ne_zero)
    (fun i => (hcomp i).differentiable one_ne_zero) x, hg]

/-- The region's volume coupling with a divergence-free background stress
equals its outward traction work in coordinate-graph form. -/
theorem integral_backgroundStress_eq_sectionWork (a : Vector 3) (εstar : Tensor 3)
    (σ : Vector 3 → Tensor 3) (hσ : ∀ i j, ContDiff ℝ 1 (fun x => σ x i j))
    (hdiv : ∀ x ∈ s, tensorDivergence σ x = 0) :
    (∫ x in s, contract (σ x) εstar) =
      S.flux (stressPowerFlux σ (affineTransformation a εstar)) := by
  rw [integral_backgroundStress_eq_sectionWork_sub_divergence S ms hs a εstar σ hσ]
  have hz : (∫ x in s, affineTransformation a εstar x ⬝ᵥ tensorDivergence σ x) = 0 := by
    calc
      _ = ∫ _ in s, (0 : ℝ) :=
        setIntegral_congr_fun ms fun x hx => by
          rw [hdiv x hx, dotProduct_zero]
      _ = 0 := by simp
  rw [hz, sub_zero]

/-- If the background stress balances a body force per unit volume, its
volume coupling equals outward traction work plus body-force work. -/
theorem integral_backgroundStress_eq_sectionWork_add_body (a : Vector 3) (εstar : Tensor 3)
    (σ : Vector 3 → Tensor 3) (body : Vector 3 → Vector 3)
    (hσ : ∀ i j, ContDiff ℝ 1 (fun x => σ x i j))
    (hbalance : ∀ x ∈ s, tensorDivergence σ x + body x = 0) :
    (∫ x in s, contract (σ x) εstar) =
      S.flux (stressPowerFlux σ (affineTransformation a εstar)) +
        ∫ x in s, affineTransformation a εstar x ⬝ᵥ body x := by
  rw [integral_backgroundStress_eq_sectionWork_sub_divergence S ms hs a εstar σ hσ]
  have h : (∫ x in s, affineTransformation a εstar x ⬝ᵥ tensorDivergence σ x) =
      ∫ x in s, -(affineTransformation a εstar x ⬝ᵥ body x) := by
    apply setIntegral_congr_fun ms
    intro x hx
    dsimp only
    rw [eq_neg_of_add_eq_zero_left (hbalance x hx), dotProduct_neg]
  rw [h, integral_neg, sub_neg_eq_add]

/-- With zero background body force in the region, the load-controlled
potential is the isolated energy minus the outward traction work. -/
theorem regionBackgroundStressPotential_eq_sectionWork (a : Vector 3) (lam mu : ℝ)
    (εstar : Tensor 3) (background : Vector 3 → Tensor 3) (U : WholeSpaceDisplacement)
    (hσ : ∀ i j, ContDiff ℝ 1 (fun x => LinearElasticity.stress lam mu (background x) i j))
    (hdiv : ∀ x ∈ s,
      tensorDivergence (fun y => LinearElasticity.stress lam mu (background y)) x = 0) :
    regionBackgroundStressPotential s lam mu εstar background U =
      regionStoredEnergy s lam mu εstar U - S.flux
        (stressPowerFlux (fun x => LinearElasticity.stress lam mu (background x))
          (affineTransformation a εstar)) := by
  let σ (x : Vector 3) := LinearElasticity.stress lam mu (background x)
  have hc : Continuous (fun x => contract (σ x) εstar) := by
    change Continuous (fun x => ∑ i, ∑ j, σ x i j * εstar i j)
    exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      (hσ i j).continuous.mul continuous_const
  have hi : IntegrableOn (fun x => contract (σ x) εstar) s :=
    (hc.continuousOn.integrableOn_compact hs.isCompact_closure).mono_set
      subset_closure
  have hf : volume s ≠ ⊤ := ((measure_mono subset_closure).trans_lt hs.isCompact_closure.measure_lt_top).ne
  rw [regionBackgroundStressPotential_eq s ms hf lam mu εstar background U hi]
  exact congrArg (regionStoredEnergy s lam mu εstar U - ·)
    (integral_backgroundStress_eq_sectionWork S ms hs a εstar σ hσ hdiv)

end LeanSolid.Elastostatics.Eshelby
