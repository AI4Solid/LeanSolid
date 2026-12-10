module

public import LeanSolid.Elastostatics.Eshelby.RealFourierGraph
public import LeanSolid.Elastostatics.Eshelby.WeakInclusion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-! # Whole-space equilibrium of the Fourier displacement -/

@[expose] public section

namespace LeanSolid.Elastostatics.Eshelby

open LeanSolid.Math MeasureTheory

local notation "E" => EuclideanSpace ℝ (Fin 3)

/-- The ellipsoid characteristic function in Euclidean Fourier coordinates. -/
noncomputable def Ellipsoid.fourierIndicator (e : Ellipsoid) : E → ℂ :=
  (Sobolev.Domain.coordinates ⁻¹' e.interior).indicator (fun _ => 1)

theorem Ellipsoid.measurableSet_fourierSupport (e : Ellipsoid) :
    MeasurableSet (Sobolev.Domain.coordinates ⁻¹' e.interior) :=
  e.isOpen_interior.measurableSet.preimage Sobolev.Domain.coordinates.continuous.measurable

theorem Ellipsoid.volume_fourierSupport_ne_top (e : Ellipsoid) :
    volume (Sobolev.Domain.coordinates ⁻¹' e.interior) ≠ ⊤ := by
  rw [Sobolev.Domain.coordinates_measurePreserving.measure_preimage
    e.isOpen_interior.measurableSet.nullMeasurableSet]
  exact e.volume_interior_lt_top.ne

theorem Ellipsoid.integrable_fourierIndicator (e : Ellipsoid) : Integrable e.fourierIndicator := by
  exact (integrable_indicator_iff e.measurableSet_fourierSupport).2
    (integrableOn_const (hs := e.volume_fourierSupport_ne_top) (hC := by simp))

theorem Ellipsoid.memLp_fourierIndicator (e : Ellipsoid) : MemLp e.fourierIndicator 2 volume :=
  memLp_indicator_const 2 e.measurableSet_fourierSupport.nullMeasurableSet 1
    (Or.inr e.volume_fourierSupport_ne_top)

/-- Scaling the real part of the Fourier-coordinate indicator reproduces
the Cartesian polarization component used by the weak load. -/
theorem realCartesianL2_fourierIndicator (e : Ellipsoid) (c : ℝ) :
    c • realCartesianL2 (e.memLp_fourierIndicator.toLp e.fourierIndicator) =
      indicatorConstLp 2 e.isOpen_interior.measurableSet e.volume_interior_lt_top.ne c := by
  let u := e.memLp_fourierIndicator.toLp e.fourierIndicator
  apply Lp.ext
  filter_upwards [Lp.coeFn_smul c (realCartesianL2 u), realCartesianL2_ae u,
    (PiLp.volume_preserving_toLp (Fin 3)).quasiMeasurePreserving.ae
      e.memLp_fourierIndicator.coeFn_toLp, indicatorConstLp_coeFn (p := 2) (μ := volume)
        (hs := e.isOpen_interior.measurableSet) (hμs := e.volume_interior_lt_top.ne) (c := c)]
    with x hc hu hf hi
  simp only [Pi.smul_apply] at hc
  rw [hc, hu, hf, hi]
  have hx : Sobolev.Domain.coordinates (WithLp.toLp 2 x : E) = x :=
    Sobolev.Domain.coordinates_apply _
  by_cases hm : x ∈ e.interior
  · have he : (WithLp.toLp 2 x : E) ∈ Sobolev.Domain.coordinates ⁻¹' e.interior := by
      simpa only [Set.mem_preimage, hx] using hm
    rw [Ellipsoid.fourierIndicator, Set.indicator_of_mem he, Set.indicator_of_mem hm]
    simp
  · have he : (WithLp.toLp 2 x : E) ∉ Sobolev.Domain.coordinates ⁻¹' e.interior := by
      simpa only [Set.mem_preimage, hx] using hm
    rw [Ellipsoid.fourierIndicator, Set.indicator_of_notMem he, Set.indicator_of_notMem hm]
    simp

open Sobolev

/-- The diagonal strain coincides with the diagonal gradient, so the
identity-matrix field paired with strain yields the divergence pairing. -/
theorem sum_inner_identity_smul (V : G 3) (q : L2 3) :
    (∑ j : Fin 3, ∑ k : Fin 3, inner ℝ
      (strain V j k) ((1 : Tensor 3) j k • q)) = inner ℝ (div V) q := by
  classical
  rw [Sobolev.div_apply, sum_inner]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_eq_single j]
  · have he : strain V j j = grad V j j := by rw [strain_apply]; module
    simp [he]
  · intro k _ hkj
    simp [Ne.symm hkj]
  · simp

/-- The whole-space displacement obtained from the inclusion's Fourier
spectrum. -/
noncomputable def fourierEigenstrainDisplacement (e : Ellipsoid) (lam mu : ℝ)
    (εstar : Tensor 3) (hμ : mu ≠ 0) (hLong : lam + 2 * mu ≠ 0) :
    WholeSpaceDisplacement :=
  ⟨displacementFourierGraph lam mu (LinearElasticity.stress lam mu εstar)
    hμ hLong e.integrable_fourierIndicator e.memLp_fourierIndicator,
    displacementFourierGraph_mem_H10 lam mu (LinearElasticity.stress lam mu εstar)
      hμ hLong e.integrable_fourierIndicator e.memLp_fourierIndicator⟩

/-- The explicit Fourier displacement satisfies the ellipsoid's whole-space
weak equilibrium equation. -/
theorem fourierEigenstrainDisplacement_equilibrium (e : Ellipsoid) (lam mu : ℝ)
    (εstar : Tensor 3) (hε : εstar.transpose = εstar)
    (hμ : mu ≠ 0) (hLong : lam + 2 * mu ≠ 0) :
    IsEigenstrainEquilibrium e lam mu εstar
      (fourierEigenstrainDisplacement e lam mu εstar hμ hLong) := by
  let τ := LinearElasticity.stress lam mu εstar
  let U : G 3 := fourierEigenstrainDisplacement e lam mu εstar hμ hLong
  apply (isEigenstrainEquilibrium_iff_polarizationLoad ..).2
  intro V
  have h := realCartesianFourierStress_strain_work lam mu τ
    (LinearElasticity.stress_transpose lam mu εstar hε) hμ hLong
    e.integrable_fourierIndicator e.memLp_fourierIndicator V.property
  dsimp only at h
  simp only [PiLp.inner_apply] at h
  have hc (j k : Fin 3) :
      realCartesianFourierStress lam mu τ hμ hLong e.integrable_fourierIndicator
        e.memLp_fourierIndicator j k =
      lam • ((1 : Tensor 3) j k • div U) + (2 * mu) • strain U j k -
        indicatorConstLp 2 e.isOpen_interior.measurableSet e.volume_interior_lt_top.ne (τ j k) := by
    rw [realCartesianFourierStress_eq lam mu τ hμ hLong
      e.integrable_fourierIndicator e.memLp_fourierIndicator j k,
      realCartesianL2_fourierIndicator, Sobolev.div_apply, strain_apply]
    change (lam * (1 : Tensor 3) j k) • (∑ l, grad U l l) +
      mu • (grad U j k + grad U k j) - _ = _
    module
  simp only [hc, inner_sub_right, inner_add_right, real_inner_smul_right,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at h
  have htrace := sum_inner_identity_smul (V : G 3) (div U)
  simp only [real_inner_smul_right] at htrace
  have hshear : (∑ j : Fin 3, ∑ k : Fin 3,
      inner ℝ (strain (V : G 3) j k) (strain U j k)) =
        inner ℝ (strain (V : G 3)) (strain U) := by simp only [PiLp.inner_apply]
  rw [htrace, hshear] at h
  change lameForm strain div mu lam U V = polarizationLoad e τ V
  rw [lameForm_apply, ← real_inner_comm (strain U) (strain (V : G 3)),
    ← real_inner_comm (div U) (div (V : G 3))]
  unfold polarizationLoad
  simp only [sum_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    strainComponent_apply]
  simp_rw [← real_inner_comm (indicatorConstLp _ _ _ _)]
  nlinarith only [h]

end LeanSolid.Elastostatics.Eshelby
