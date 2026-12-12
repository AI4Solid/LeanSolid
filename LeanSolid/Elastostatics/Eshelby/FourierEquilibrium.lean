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

/-- The indicator of a Cartesian region, expressed in Euclidean Fourier coordinates. -/
noncomputable def regionFourierIndicator (s : Set (Vector 3)) : E → ℂ :=
  (Sobolev.Domain.coordinates ⁻¹' s).indicator (fun _ => 1)

private theorem measurableSet_regionFourierSupport {s : Set (Vector 3)} (hs : MeasurableSet s) :
    MeasurableSet (Sobolev.Domain.coordinates ⁻¹' s) :=
  hs.preimage Sobolev.Domain.coordinates.continuous.measurable

private theorem volume_regionFourierSupport_ne_top {s : Set (Vector 3)}
    (hs : MeasurableSet s) (hf : volume s ≠ ⊤) :
    volume (Sobolev.Domain.coordinates ⁻¹' s) ≠ ⊤ := by
  rw [Sobolev.Domain.coordinates_measurePreserving.measure_preimage hs.nullMeasurableSet]
  exact hf

theorem integrable_regionFourierIndicator {s : Set (Vector 3)}
    (hs : MeasurableSet s) (hf : volume s ≠ ⊤) : Integrable (regionFourierIndicator s) :=
  (integrable_indicator_iff (measurableSet_regionFourierSupport hs)).2
    (integrableOn_const (hs := volume_regionFourierSupport_ne_top hs hf))

theorem memLp_regionFourierIndicator {s : Set (Vector 3)}
    (hs : MeasurableSet s) (hf : volume s ≠ ⊤) : MemLp (regionFourierIndicator s) 2 volume :=
  memLp_indicator_const 2 (measurableSet_regionFourierSupport hs).nullMeasurableSet 1
    (Or.inr (volume_regionFourierSupport_ne_top hs hf))

/-- The real Cartesian indicator is the polarization load's source. -/
theorem realCartesianL2_regionFourierIndicator {s : Set (Vector 3)}
    (hs : MeasurableSet s) (hf : volume s ≠ ⊤) (c : ℝ) :
    c • realCartesianL2 ((memLp_regionFourierIndicator hs hf).toLp (regionFourierIndicator s)) =
      indicatorConstLp 2 hs hf c := by
  let u := (memLp_regionFourierIndicator hs hf).toLp (regionFourierIndicator s)
  apply Lp.ext
  filter_upwards [Lp.coeFn_smul c (realCartesianL2 u), realCartesianL2_ae u,
    (PiLp.volume_preserving_toLp (Fin 3)).quasiMeasurePreserving.ae
      (memLp_regionFourierIndicator hs hf).coeFn_toLp, indicatorConstLp_coeFn (p := 2) (μ := volume)
        (hs := hs) (hμs := hf) (c := c)]
    with x hc hu hf hi
  simp only [Pi.smul_apply] at hc
  rw [hc, hu, hf, hi]
  have hx : Sobolev.Domain.coordinates (WithLp.toLp 2 x : E) = x :=
    Sobolev.Domain.coordinates_apply _
  by_cases hm : x ∈ s
  · have he : (WithLp.toLp 2 x : E) ∈ Sobolev.Domain.coordinates ⁻¹' s := by
      simpa only [Set.mem_preimage, hx] using hm
    rw [regionFourierIndicator, Set.indicator_of_mem he, Set.indicator_of_mem hm]
    simp
  · have he : (WithLp.toLp 2 x : E) ∉ Sobolev.Domain.coordinates ⁻¹' s := by
      simpa only [Set.mem_preimage, hx] using hm
    rw [regionFourierIndicator, Set.indicator_of_notMem he, Set.indicator_of_notMem hm]
    simp

theorem realCartesianL2_fourierIndicator (e : Ellipsoid) (c : ℝ) :
    c • realCartesianL2 (e.memLp_fourierIndicator.toLp e.fourierIndicator) =
      indicatorConstLp 2 e.isOpen_interior.measurableSet e.volume_interior_lt_top.ne c :=
  realCartesianL2_regionFourierIndicator e.isOpen_interior.measurableSet e.volume_interior_lt_top.ne c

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

/-- The Fourier displacement for a uniform eigenstrain supported on a
measurable region of finite volume. -/
noncomputable def fourierRegionEigenstrainDisplacement {s : Set (Vector 3)}
    (hs : MeasurableSet s) (hf : volume s ≠ ⊤) (lam mu : ℝ)
    (εstar : Tensor 3) (hμ : mu ≠ 0) (hLong : lam + 2 * mu ≠ 0) : WholeSpaceDisplacement :=
  ⟨displacementFourierGraph lam mu (LinearElasticity.stress lam mu εstar) hμ hLong
      (integrable_regionFourierIndicator hs hf) (memLp_regionFourierIndicator hs hf),
    displacementFourierGraph_mem_H10 lam mu (LinearElasticity.stress lam mu εstar) hμ hLong
      (integrable_regionFourierIndicator hs hf) (memLp_regionFourierIndicator hs hf)⟩

/-- The Fourier displacement satisfies the whole-space virtual-work
equation for any measurable finite-volume inclusion. -/
theorem fourierRegionEigenstrainDisplacement_equilibrium {s : Set (Vector 3)}
    (hs : MeasurableSet s) (hf : volume s ≠ ⊤) (lam mu : ℝ)
    (εstar : Tensor 3) (hε : εstar.transpose = εstar)
    (hμ : mu ≠ 0) (hLong : lam + 2 * mu ≠ 0) :
    ∀ V : WholeSpaceDisplacement,
      lameForm strain div mu lam (fourierRegionEigenstrainDisplacement hs hf lam mu εstar hμ hLong : G 3) V =
        constantStressWorkOn s hs hf (LinearElasticity.stress lam mu εstar) V := by
  let τ := LinearElasticity.stress lam mu εstar
  let U : G 3 := fourierRegionEigenstrainDisplacement hs hf lam mu εstar hμ hLong
  intro V
  have h := realCartesianFourierStress_strain_work lam mu τ
    (LinearElasticity.stress_transpose lam mu εstar hε) hμ hLong
    (integrable_regionFourierIndicator hs hf) (memLp_regionFourierIndicator hs hf) V.property
  dsimp only at h
  simp only [PiLp.inner_apply] at h
  have hc (j k : Fin 3) :
      realCartesianFourierStress lam mu τ hμ hLong (integrable_regionFourierIndicator hs hf)
        (memLp_regionFourierIndicator hs hf) j k =
      lam • ((1 : Tensor 3) j k • div U) + (2 * mu) • strain U j k -
        indicatorConstLp 2 hs hf (τ j k) := by
    rw [realCartesianFourierStress_eq lam mu τ hμ hLong
      (integrable_regionFourierIndicator hs hf) (memLp_regionFourierIndicator hs hf) j k,
      realCartesianL2_regionFourierIndicator hs hf, Sobolev.div_apply, strain_apply]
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
  change lameForm strain div mu lam U V = constantStressWorkOn s hs hf τ V
  rw [lameForm_apply, ← real_inner_comm (strain U) (strain (V : G 3)),
    ← real_inner_comm (div U) (div (V : G 3))]
  unfold constantStressWorkOn
  simp only [sum_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    strainComponent_apply]
  simp_rw [← real_inner_comm (indicatorConstLp _ _ _ _)]
  nlinarith only [h]

/-- For a general finite-volume inclusion, the virtual work is the
integral of the constant polarization stress against the test strain. -/
theorem fourierRegionEigenstrainDisplacement_virtualWork {s : Set (Vector 3)}
    (hs : MeasurableSet s) (hf : volume s ≠ ⊤) (lam mu : ℝ)
    (εstar : Tensor 3) (hε : εstar.transpose = εstar)
    (hμ : mu ≠ 0) (hLong : lam + 2 * mu ≠ 0) (V : WholeSpaceDisplacement) :
    lameForm strain div mu lam (fourierRegionEigenstrainDisplacement hs hf lam mu εstar hμ hLong : G 3) V =
      ∫ x in s, contract (LinearElasticity.stress lam mu εstar)
        (fun i j => strain (V : G 3) i j x) :=
  (fourierRegionEigenstrainDisplacement_equilibrium hs hf lam mu εstar hε hμ hLong V).trans
    (constantStressWorkOn_apply s hs hf _ _)

/-- Specialization of the region-independent Fourier equilibrium to an ellipsoid. -/
theorem fourierEigenstrainDisplacement_equilibrium (e : Ellipsoid) (lam mu : ℝ)
    (εstar : Tensor 3) (hε : εstar.transpose = εstar)
    (hμ : mu ≠ 0) (hLong : lam + 2 * mu ≠ 0) :
    IsEigenstrainEquilibrium e lam mu εstar
      (fourierEigenstrainDisplacement e lam mu εstar hμ hLong) :=
  (isEigenstrainEquilibrium_iff_polarizationLoad ..).mpr
    (fourierRegionEigenstrainDisplacement_equilibrium e.isOpen_interior.measurableSet
      e.volume_interior_lt_top.ne lam mu εstar hε hμ hLong)

end LeanSolid.Elastostatics.Eshelby
