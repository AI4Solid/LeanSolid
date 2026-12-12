module

public import LeanSolid.Elastostatics.Eshelby.PolarTrace
public import LeanSolid.Elastostatics.Eshelby.BoundaryDisplacement
public import LeanSolid.Elastostatics.Eshelby.KelvinContact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Kelvin integral and its two classical derivatives at an ellipsoid surface -/

@[expose] public section
namespace LeanSolid.Elastostatics.Eshelby
open LeanSolid.Math MeasureTheory Filter
open scoped Topology
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "coord" => Sobolev.Domain.coordinates (n := 3)

theorem continuous_angularDisplacement (e : Ellipsoid) (lam mu : ℝ) (τ : Tensor 3)
    (hm : mu ≠ 0) (hl : lam + 2 * mu ≠ 0) :
    Continuous (angularDisplacement e lam mu τ) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  rcases lt_trichotomy (∑ i, (e.normalized x i) ^ 2) 1 with h | h | h
  · exact (contDiffOn_angularDisplacement e lam mu τ hm hl).continuousOn.continuousAt
      (e.isOpen_interior.mem_nhds h)
  · exact continuousAt_angularDisplacement_of_boundary e lam mu τ hm hl x h
  apply continuousAt_pi.mpr
  intro j
  apply (contDiffAt_angularDisplacement_exterior e lam mu τ j hm hl x ?_).continuousAt
  change 1 < ‖normalizedEuclidean e x‖
  rw [← normalizedEuclidean_norm_sq] at h
  nlinarith [norm_nonneg (normalizedEuclidean e x)]

/-- Equality of the actual integrals at every point, including the surface. -/
theorem kelvinRegionField_eq_angular (e : Ellipsoid) (lam mu : ℝ) (ε : Tensor 3)
    (hm : mu ≠ 0) (hl : lam + 2 * mu ≠ 0) :
    kelvinRegionField e.interior lam mu ε =
      angularDisplacement e lam mu (LinearElasticity.stress lam mu ε) :=
  ((fourierRegion_unique_continuous e.isOpen_interior.measurableSet
    e.isBounded_interior e.volume_interior_lt_top.ne lam mu ε hm hl _).mp
      ⟨continuous_angularDisplacement e lam mu _ hm hl,
        angularDisplacement_ae_eq_fourierEigenstrainDisplacement_wholeSpace e lam mu ε hm hl⟩).symm

noncomputable def rowDerivative (M : Tensor 3) (j : Fin 3) : E →L[ℝ] ℝ :=
  ((ContinuousLinearMap.proj j).comp M.toLin'.toContinuousLinearMap).comp
    (coord).toContinuousLinearMap

private theorem kelvin_coord (e : Ellipsoid) (lam mu : ℝ) (ε : Tensor 3)
    (hm : mu ≠ 0) (hl : lam + 2 * mu ≠ 0) (y : E) (j : Fin 3) :
    kelvinVolumeDisplacement ((coord) ⁻¹' e.interior) lam mu
      (LinearElasticity.stress lam mu ε) y j =
      angularDisplacement e lam mu (LinearElasticity.stress lam mu ε) ((coord) y) j := by
  rw [← kelvinRegionField_eq_angular e lam mu ε hm hl]
  unfold kelvinRegionField
  rw [ContinuousLinearEquiv.symm_apply_apply]

theorem hasFDerivWithinAt_kelvin_ellipsoid_inside (e : Ellipsoid) (lam mu : ℝ)
    (ε : Tensor 3) (hm : mu ≠ 0) (hl : lam + 2 * mu ≠ 0) (x : E)
    (hx : ∑ i, (e.normalized ((coord) x) i) ^ 2 = 1) (j : Fin 3) :
    let τ := LinearElasticity.stress lam mu ε
    let s := (coord) ⁻¹' e.interior
    HasFDerivWithinAt (fun y => kelvinVolumeDisplacement s lam mu τ y j)
      (rowDerivative (angularGradient e lam mu τ) j) (closure s) x := by
  intro τ s
  let L := (ContinuousLinearMap.proj j).comp (angularGradient e lam mu τ).toLin'.toContinuousLinearMap
  have ha (y : E) (hy : ∑ i, (e.normalized ((coord) y) i) ^ 2 ≤ 1) :
      kelvinVolumeDisplacement s lam mu τ y j = rowDerivative (angularGradient e lam mu τ) j y -
        L e.center := by
    rw [kelvin_coord e lam mu ε hm hl]
    have he : angularDisplacement e lam mu τ ((coord) y) =
        (angularGradient e lam mu τ).mulVec ((coord) y - e.center) := by
      rcases hy.eq_or_lt with h | h
      · exact angularDisplacement_eq_mulVec_of_boundary e lam mu τ hm hl _ h
      exact angularDisplacement_eq_mulVec e lam mu τ hm hl h
    exact (congrFun he j).trans (map_sub L _ _)
  have hc : Continuous (fun y : E => ∑ i, (e.normalized ((coord) y) i) ^ 2) := by
    unfold Ellipsoid.normalized
    fun_prop
  have hsub : closure s ⊆ {y | ∑ i, (e.normalized ((coord) y) i) ^ 2 ≤ 1} :=
    closure_minimal (fun y h => (show ∑ i, (e.normalized ((coord) y) i) ^ 2 < 1 from h).le) (isClosed_le hc continuous_const)
  exact (((rowDerivative (angularGradient e lam mu τ) j).hasFDerivAt (x := x)).sub_const
    (L e.center)).hasFDerivWithinAt.congr (fun y hy => ha y (hsub hy)) (ha x hx.le)

theorem hasFDerivWithinAt_kelvin_ellipsoid_outside (e : Ellipsoid) (lam mu : ℝ)
    (ε : Tensor 3) (hm : mu ≠ 0) (hl : lam + 2 * mu ≠ 0) (x : E)
    (hx : ∑ i, (e.normalized ((coord) x) i) ^ 2 = 1) (j : Fin 3) :
    let τ := LinearElasticity.stress lam mu ε
    let s := (coord) ⁻¹' e.interior
    HasFDerivWithinAt (fun y => kelvinVolumeDisplacement s lam mu τ y j)
      (rowDerivative (exteriorBoundaryGradient e lam mu τ (normalizedEuclidean e ((coord) x))) j)
      (closure sᶜ) x := by
  intro τ s
  have ho : IsOpen s := e.isOpen_interior.preimage (coord).continuous
  rw [ho.isClosed_compl.closure_eq]
  have hmap : Set.MapsTo (coord) sᶜ {y | 1 ≤ (cartesianPolarCoordinates e y).1} := by
    intro y hy
    have h : 1 ≤ ∑ i, (e.normalized ((coord) y) i) ^ 2 := not_lt.mp hy
    change 1 ≤ ‖normalizedEuclidean e ((coord) y)‖
    rw [← normalizedEuclidean_norm_sq] at h
    nlinarith [norm_nonneg (normalizedEuclidean e ((coord) y))]
  have hd := hasFDerivWithinAt_angular_exterior e lam mu τ j hm hl _ hx
  exact (hd.comp x (coord).toContinuousLinearMap.hasFDerivAt.hasFDerivWithinAt hmap).congr
    (fun y _ => kelvin_coord e lam mu ε hm hl y j) (kelvin_coord e lam mu ε hm hl x j)

end LeanSolid.Elastostatics.Eshelby
