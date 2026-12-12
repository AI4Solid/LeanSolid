module

public import LeanSolid.Elastostatics.Eshelby.FourierReciprocity
public import LeanSolid.Elastostatics.Eshelby.KelvinConvergence
public import LeanSolid.Elastostatics.Eshelby.RadialInversion
import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Identification of the Kelvin volume displacement with the Fourier weak field -/

@[expose] public section
namespace LeanSolid.Elastostatics.Eshelby
open LeanSolid.Math MeasureTheory Filter Metric
open scoped Topology
local notation "E" => EuclideanSpace ℝ (Fin 3)

private noncomputable def probe (x : E) (r : ℝ) (hr : 0 < r) : Ellipsoid :=
  ⟨x.ofLp, fun _ => r⁻¹, fun _ => inv_pos.mpr hr⟩

private theorem response_repr (e : Ellipsoid) (lam mu : ℝ) (τ : Tensor 3) (θ φ : ℝ) (j : Fin 3) :
    displacementPolarization lam mu τ (e.scaledDirection θ φ) j =
      angularResponse e lam mu τ θ φ j := by
  let ξ := e.scaledDirection θ φ
  let N := inverseAcoustic lam mu ξ
  change (∑ k, N j k * ∑ l, τ k l * ξ l) = ∑ k, ∑ l, N j k * τ k l * ξ l
  simp_rw [Finset.mul_sum, mul_assoc]

private theorem probe_response (x : E) (r : ℝ) (hr : 0 < r)
    (lam mu : ℝ) (τ : Tensor 3) (hm : mu ≠ 0) (hl : lam + 2 * mu ≠ 0)
    (θ φ : ℝ) (j : Fin 3) :
    angularResponse (probe x r hr) lam mu τ θ φ j =
      r⁻¹ * angularResponse referenceBall lam mu τ θ φ j := by
  have he : (probe x r hr).scaledDirection θ φ = r • referenceBall.scaledDirection θ φ := by
    funext i
    simp [Ellipsoid.scaledDirection, probe, referenceBall, mul_comm]
  rw [← response_repr, ← response_repr, he, displacementPolarization_smul lam mu τ r _
    hr.ne' hm hl (scaledDirection_dot_self_ne_zero referenceBall θ φ)]
  rfl

private theorem probe_angular (x y : E) (r : ℝ) (hr : 0 < r)
    (lam mu : ℝ) (τ : Tensor 3) (hm : mu ≠ 0) (hl : lam + 2 * mu ≠ 0) (j : Fin 3) :
    angularDisplacement (probe x r hr) lam mu τ y.ofLp j =
      angularDisplacement referenceBall lam mu τ (r • (x - y).ofLp) j * (-r⁻¹) := by
  have he (n : Vector 3) : (probe x r hr).projection y.ofLp n =
      -referenceBall.projection (r • (x - y).ofLp) n := by
    simp only [Ellipsoid.projection, Ellipsoid.normalized, probe, referenceBall,
      Pi.zero_apply, sub_zero, div_one, div_inv_eq_mul, Pi.smul_apply, smul_eq_mul,
      PiLp.sub_apply, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hn (s : ℝ) : sectionProfile (-s) = -sectionProfile s := by
    by_cases h : |s| < 1 <;> simp [sectionProfile, h]
  unfold angularDisplacement
  rw [← angularAverage_mul_const]
  congr 1
  funext θ φ
  rw [probe_response x r hr lam mu τ hm hl, he, hn]
  ring

private theorem probe_interior (x : E) (r : ℝ) (hr : 0 < r) :
    Sobolev.Domain.coordinates ⁻¹' (probe x r hr).interior = ball x r⁻¹ := by
  ext y
  rw [Set.mem_preimage, Ellipsoid.interior, Set.mem_ofPred_eq, mem_ball, dist_eq_norm,
    Sobolev.Domain.coordinates_apply]
  have he : (∑ i, ((probe x r hr).normalized y.ofLp i) ^ 2) = ‖y - x‖ ^ 2 / (r⁻¹) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Finset.sum_div]
    simp [Ellipsoid.normalized, probe, mul_pow, Real.norm_eq_abs]
  rw [he, div_lt_one (by positivity)]
  exact sq_lt_sq₀ (norm_nonneg _) (by positivity)

private theorem probe_volume (x : E) (r : ℝ) (hr : 0 < r) :
    volume.real (ball x r⁻¹) = (r⁻¹) ^ 3 * (4 * Real.pi / 3) := by
  rw [measureReal_def, EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)]
  ring

private theorem probe_ae (x : E) (r : ℝ) :
    closedBall x r =ᵐ[volume] ball x r := by
  symm
  exact ae_eq_of_subset_of_measure_ge ball_subset_closedBall (by simp)
    measurableSet_ball.nullMeasurableSet (isCompact_closedBall x r).measure_lt_top.ne

theorem average_fourierRegion_eq_ballDipole {s : Set (Vector 3)} (hs : MeasurableSet s)
    (hf : volume s ≠ ⊤) (lam mu : ℝ) (ε : Tensor 3) (hm : mu ≠ 0)
    (hl : lam + 2 * mu ≠ 0) (j : Fin 3) (x : E) (r : ℝ) (hr : 0 < r) :
    (⨍ y in closedBall x r⁻¹, ((fourierRegionEigenstrainDisplacement hs hf lam mu ε hm hl :
      Sobolev.G 3).ofLp.1 j) y.ofLp) =
      ∫ y in Sobolev.Domain.coordinates ⁻¹' s,
        ballDipole lam mu (LinearElasticity.stress lam mu ε) j r (x - y) := by
  let P := probe x r hr
  let U := (fourierRegionEigenstrainDisplacement hs hf lam mu ε hm hl : Sobolev.G 3).ofLp.1 j
  let V := (fourierEigenstrainDisplacement P lam mu ε hm hl : Sobolev.G 3).ofLp.1 j
  have he : Sobolev.Domain.coordinates '' ball x r⁻¹ = P.interior := by
    rw [← probe_interior x r hr, Set.image_preimage_eq _ Sobolev.Domain.coordinates.surjective]
  have ht := Sobolev.Domain.coordinates_measurePreservingOn (ball x r⁻¹)
  rw [he] at ht
  have hi : (∫ y in ball x r⁻¹, U y.ofLp) = ∫ y in P.interior, U y := by
    simpa only [Sobolev.Domain.coordinates_apply] using ht.integral_comp Sobolev.Domain.coordinates.toHomeomorph.measurableEmbedding U
  have hskew : (∫ y in P.interior, U y) = -(∫ y in s, V y) :=
    fourierRegion_integral_skew hs hf P.isOpen_interior.measurableSet P.volume_interior_lt_top.ne
      lam mu ε hm hl j
  have ht' := Sobolev.Domain.coordinates_measurePreservingOn (Sobolev.Domain.coordinates ⁻¹' s)
  rw [Set.image_preimage_eq _ Sobolev.Domain.coordinates.surjective] at ht'
  have hi' : (∫ y in Sobolev.Domain.coordinates ⁻¹' s, V y.ofLp) = ∫ y in s, V y := by
    simpa only [Sobolev.Domain.coordinates_apply] using ht'.integral_comp Sobolev.Domain.coordinates.toHomeomorph.measurableEmbedding V
  rw [Measure.restrict_congr_set (probe_ae x r⁻¹), setAverage_eq, probe_volume x r hr,
    hi, hskew, ← hi', smul_eq_mul, ← integral_neg, ← integral_const_mul]
  apply integral_congr_ae
  have heq := angularDisplacement_ae_eq_fourierEigenstrainDisplacement_wholeSpace P lam mu ε hm hl j
  filter_upwards [ae_restrict_of_ae (Sobolev.Domain.coordinates_measurePreserving.quasiMeasurePreserving.ae heq)]
    with y hy
  simp only [Sobolev.Domain.coordinates_apply] at hy
  change angularDisplacement P lam mu (LinearElasticity.stress lam mu ε) y.ofLp j = V y.ofLp at hy
  rw [← hy, probe_angular x y r hr lam mu _ hm hl j, ballDipole]
  field_simp



/-- Kelvin's volume displacement agrees almost everywhere with the Fourier
weak solution for every measurable source of finite volume. No regularity of
the boundary or separation from the observation point is required. -/
theorem kelvinVolume_ae_eq_fourierRegion {s : Set (Vector 3)} (hs : MeasurableSet s)
    (hf : volume s ≠ ⊤) (lam mu : ℝ) (ε : Tensor 3) (hm : mu ≠ 0)
    (hl : lam + 2 * mu ≠ 0) (j : Fin 3) :
    (fun x : E => kelvinVolumeDisplacement (Sobolev.Domain.coordinates ⁻¹' s)
      lam mu (LinearElasticity.stress lam mu ε) x j) =ᵐ[volume]
    (fun x : E => ((fourierRegionEigenstrainDisplacement hs hf lam mu ε hm hl :
      Sobolev.G 3).ofLp.1 j) x.ofLp) := by
  let U := (fourierRegionEigenstrainDisplacement hs hf lam mu ε hm hl : Sobolev.G 3).ofLp.1 j
  have hu : LocallyIntegrable (fun x : E => U x.ofLp) volume :=
    ((Lp.memLp U).comp_measurePreserving (PiLp.volume_preserving_ofLp (Fin 3))).locallyIntegrable
      fact_one_le_two_ennreal.elim
  have hv : volume (Sobolev.Domain.coordinates ⁻¹' s) ≠ ⊤ := by
    rw [Sobolev.Domain.coordinates_measurePreserving.measure_preimage hs.nullMeasurableSet]
    exact hf
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average volume hu 1] with x hx
  have hlim := hx (fun _ : ℝ => x) (fun r => r⁻¹) tendsto_inv_atTop_nhdsGT_zero
    (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
        exact mem_closedBall_self (by positivity))
  apply tendsto_nhds_unique (tendsto_integral_ballDipole _ hv lam mu
    (LinearElasticity.stress lam mu ε) j hm hl x)
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  exact average_fourierRegion_eq_ballDipole hs hf lam mu ε hm hl j x r hr


end LeanSolid.Elastostatics.Eshelby
