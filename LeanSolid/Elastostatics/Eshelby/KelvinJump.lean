module

public import LeanSolid.Elastostatics.Eshelby.KelvinTrace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The Kelvin gradient jump by comparison with a tangent unit ball -/

@[expose] public section
namespace LeanSolid.Elastostatics.Eshelby
open LeanSolid.Math MeasureTheory Filter
open scoped Topology
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "coord" => Sobolev.Domain.coordinates (n := 3)

/-- An oriented interface between two tangent paraboloids, with the
inclusion on the negative side of the outward unit normal. -/
def QuadraticInterface (s : Set E) (x n : E) : Prop :=
  ‖n‖ = 1 ∧ ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ y in 𝓝 x,
    (y ∈ s → inner ℝ (y - x) n ≤ K * ‖y - x‖ ^ 2) ∧
    (y ∉ s → -(K * ‖y - x‖ ^ 2) ≤ inner ℝ (y - x) n)

private noncomputable def tangentBall (x n : E) : Ellipsoid :=
  ⟨(x - n).ofLp, fun _ => 1, fun _ => zero_lt_one⟩

private theorem tangent_normalized (x n y : E) :
    normalizedEuclidean (tangentBall x n) ((coord) y) = y - x + n := by
  ext i
  simp [normalizedEuclidean, tangentBall, Ellipsoid.normalized, Sobolev.Domain.coordinates_apply]
  ring

private theorem tangent_level (x n y : E) (hn : ‖n‖ = 1) :
    (∑ i, ((tangentBall x n).normalized ((coord) y) i) ^ 2) =
      ‖y - x‖ ^ 2 + 2 * inner ℝ (y - x) n + 1 := by
  rw [← normalizedEuclidean_norm_sq, tangent_normalized, norm_add_sq_real, hn, one_pow]

private theorem normal_frame (n : E) (hn : ‖n‖ = 1) :
    ∃ T : E ≃ₗᵢ[ℝ] E, ∀ v : E, T v 0 = inner ℝ v n := by
  let u : E := EuclideanSpace.single 0 1
  let T := directionFrameTransport n u
  have he : T n = u := directionFrameTransport_eq n u (by simp [hn, u])
  refine ⟨T, fun v => ?_⟩
  rw [← T.inner_map_map v n, he]
  simp [u, EuclideanSpace.inner_single_right]

private theorem tangent_contact {s : Set E} {x n : E} (hq : QuadraticInterface s x n)
    (T : E ≃ₗᵢ[ℝ] E) (hT : ∀ v : E, T v 0 = inner ℝ v n) :
    let t := (coord) ⁻¹' (tangentBall x n).interior
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ y in 𝓝 x, y ∈ (s \ t) ∪ (t \ s) →
      |T (y - x) 0| ≤ C * ‖y - x‖ ^ 2 := by
  intro t
  obtain ⟨hn, K, hk, h⟩ := hq
  refine ⟨K + 1, by positivity, ?_⟩
  filter_upwards [h] with y hy
  have he : y ∈ t ↔ ‖y - x‖ ^ 2 + 2 * inner ℝ (y - x) n + 1 < 1 := by
    rw [← tangent_level x n y hn]
    rfl
  rw [hT, abs_le]
  have hp := mul_nonneg hk (sq_nonneg ‖y - x‖)
  rintro (⟨hs, ht⟩ | ⟨ht, hs⟩)
  · have h₁ := not_lt.mp (mt he.mpr ht)
    have h₂ := hy.1 hs
    constructor <;> linarith [sq_nonneg ‖y - x‖]
  · have h₁ := he.mp ht
    have h₂ := hy.2 hs
    constructor <;> linarith [sq_nonneg ‖y - x‖]

private theorem tangent_jump (x n : E) (lam mu : ℝ) (τ : Tensor 3) (j : Fin 3) (v : E) :
    let e := tangentBall x n
    let u := normalizedEuclidean e ((coord) x)
    (rowDerivative (exteriorBoundaryGradient e lam mu τ u) j -
      rowDerivative (angularGradient e lam mu τ) j) v =
    -((inverseAcoustic lam mu n.ofLp).mulVec (τ.mulVec n.ofLp) j) * inner ℝ v n := by
  intro e u
  have he : reciprocalDirection e u = n.ofLp := by
    unfold u e
    rw [tangent_normalized, sub_self, zero_add]
    funext i
    simp [reciprocalDirection, tangentBall]
  have hv : n.ofLp ⬝ᵥ ((coord) v) = inner ℝ v n := by
    simp only [dotProduct, PiLp.inner_apply, Real.inner_apply, Sobolev.Domain.coordinates_apply, mul_comm]
  change (exteriorBoundaryGradient e lam mu τ u).mulVec ((coord) v) j -
    (angularGradient e lam mu τ).mulVec ((coord) v) j = _
  rw [exteriorBoundaryGradient, Matrix.add_mulVec, Matrix.vecMulVec_mulVec,
    directionResponse_eq_mulVec, he, hv]
  simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, op_smul_eq_mul]
  ring

/-- No derivative, stress balance, or Green representation is assumed:
only boundedness, measurability and quadratic contact at the point. -/
theorem kelvinVolume_normal_jump {s : Set E} {x n : E}
    (hs : Bornology.IsBounded s) (ms : MeasurableSet s) (hq : QuadraticInterface s x n)
    (lam mu : ℝ) (ε : Tensor 3) (hm : mu ≠ 0) (hl : lam + 2 * mu ≠ 0) (j : Fin 3) :
    let τ := LinearElasticity.stress lam mu ε
    let u := fun y => kelvinVolumeDisplacement s lam mu τ y j
    ∃ A B : E →L[ℝ] ℝ, HasFDerivWithinAt u A (closure s) x ∧
      HasFDerivWithinAt u B (closure sᶜ) x ∧
      ∀ v : E, (B - A) v =
        -((inverseAcoustic lam mu n.ofLp).mulVec (τ.mulVec n.ofLp) j) * inner ℝ v n := by
  intro τ u
  let e := tangentBall x n
  let t := (coord) ⁻¹' e.interior
  have ht : Bornology.IsBounded t := by
    unfold t
    rw [← ContinuousLinearEquiv.image_symm_eq_preimage]
    exact ((Metric.isCompact_of_isClosed_isBounded isClosed_closure
      e.isBounded_interior.closure).image (coord).symm.continuous).isBounded.subset
        (Set.image_mono subset_closure)
  have mt : MeasurableSet t := e.isOpen_interior.measurableSet.preimage (coord).continuous.measurable
  have hx : ∑ i, (e.normalized ((coord) x) i) ^ 2 = 1 := by
    unfold e
    rw [tangent_level x n x hq.1]
    simp
  obtain ⟨T, hT⟩ := normal_frame n hq.1
  obtain ⟨K, hk, h⟩ := tangent_contact hq T hT
  have hi := hasFDerivWithinAt_kelvin_ellipsoid_inside e lam mu ε hm hl x hx j
  have ho := hasFDerivWithinAt_kelvin_ellipsoid_outside e lam mu ε hm hl x hx j
  obtain ⟨A, B, ha, hb, he⟩ := kelvinVolume_jump_of_quadratic_contact hs ht ms mt T hk h
    lam mu τ j hi ho (-((inverseAcoustic lam mu n.ofLp).mulVec (τ.mulVec n.ofLp) j))
      (fun v => by rw [hT]; exact tangent_jump x n lam mu τ j v)
  refine ⟨A, B, ha, hb, fun v => ?_⟩
  rw [he]
  exact tangent_jump x n lam mu τ j v

/-- Cartesian components of the one-sided derivative of a displacement. -/
noncomputable def gradientOfRows (A : Fin 3 → E →L[ℝ] ℝ) : Tensor 3 :=
  fun j i => A j (EuclideanSpace.single i 1)

/-- Eshelby's interface strain jump (2.13) for any bounded inclusion at a
point of quadratic contact. The interior strain need not be constant. -/
theorem kelvinVolume_strain_jump {s : Set E} {x n : E}
    (hs : Bornology.IsBounded s) (ms : MeasurableSet s) (hq : QuadraticInterface s x n)
    (lam mu : ℝ) (ε : Tensor 3) (hm : mu ≠ 0) (hl : lam + 2 * mu ≠ 0) :
    let τ := LinearElasticity.stress lam mu ε
    let u := kelvinVolumeDisplacement s lam mu τ
    ∃ A B : Fin 3 → E →L[ℝ] ℝ,
      (∀ j, HasFDerivWithinAt (fun y => u y j) (A j) (closure s) x) ∧
      (∀ j, HasFDerivWithinAt (fun y => u y j) (B j) (closure sᶜ) x) ∧
      symPart (gradientOfRows B) = symPart (gradientOfRows A) +
        symPart (Matrix.vecMulVec
          (-((inverseAcoustic lam mu n.ofLp).mulVec (τ.mulVec n.ofLp))) n.ofLp) := by
  intro τ u
  choose A B hi ho hj using kelvinVolume_normal_jump hs ms hq lam mu ε hm hl
  refine ⟨A, B, hi, ho, ?_⟩
  have he : gradientOfRows B - gradientOfRows A = Matrix.vecMulVec
      (-((inverseAcoustic lam mu n.ofLp).mulVec (τ.mulVec n.ofLp))) n.ofLp := by
    ext j i
    have hv := hj j (EuclideanSpace.single i 1)
    simpa [gradientOfRows, Matrix.vecMulVec, EuclideanSpace.inner_single_left, τ] using hv
  rw [sub_eq_iff_eq_add.mp he, symPart_add, add_comm]

end LeanSolid.Elastostatics.Eshelby
