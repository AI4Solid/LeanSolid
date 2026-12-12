module

public import LeanSolid.Elastostatics.Eshelby.KelvinVolume
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Kelvin dipole as the limit of rescaled spherical inclusions -/

@[expose] public section
namespace LeanSolid.Elastostatics.Eshelby
open LeanSolid.Math Filter
open scoped Topology

local notation "E" => EuclideanSpace ℝ (Fin 3)

noncomputable def referenceBall : Ellipsoid := ⟨0, fun _ => 1, fun _ => one_pos⟩

/-- Displacement for a ball of radius 1/r rescaled to unit source mass. -/
noncomputable def ballDipole (lam mu : ℝ) (τ : Tensor 3) (j : Fin 3) (r : ℝ) (x : E) :=
  r ^ 2 * angularDisplacement referenceBall lam mu τ (r • x.ofLp) j / (4 * Real.pi / 3)

/-- The pointwise kernel limit, including the source-derivative sign. -/
theorem tendsto_ballDipole (lam mu : ℝ) (τ : Tensor 3) (j : Fin 3)
    (hm : mu ≠ 0) (hl : lam + 2 * mu ≠ 0) (x : E) (hx : x ≠ 0) :
    Tendsto (fun r => ballDipole lam mu τ j r x) atTop
      (𝓝 (-(∑ k, ∑ l, τ k l * kelvinPartial lam mu x j k l))) := by
  have hp := norm_pos_iff.mpr hx
  let u := ‖x‖⁻¹ • x
  have hu : ‖u‖ = 1 := by
    unfold u
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hp.ne']
  have hs : ‖x‖ • u = x := smul_inv_smul₀ hp.ne' x
  have hn : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; norm_num)
  have ht := tendsto_sq_mul_angularDisplacement_ray_eq_kelvin referenceBall lam mu τ j hm hl u hu
  have he : WithLp.toLp 2 (physicalDirection referenceBall u.ofLp) = u := by
    apply WithLp.ofLp_injective 2
    funext i
    simp [physicalDirection, referenceBall]
  rw [he] at ht
  have hv : (∏ i, referenceBall.semiaxis i) = 1 := by simp [referenceBall]
  rw [hv, mul_one] at ht
  have hr : Tendsto (fun r : ℝ => r * ‖x‖) atTop atTop :=
    tendsto_id.atTop_mul_const hp
  have hh := (ht.comp hr).div_const (‖x‖ ^ 2 * (4 * Real.pi / 3))
  have hk (k l : Fin 3) : kelvinPartial lam mu x j k l =
      ‖x‖⁻¹ ^ 2 * kelvinPartial lam mu u j k l := by
    simpa only [hs] using kelvinPartial_smul lam mu ‖x‖ hp u hn j k l
  simp only [hk, mul_left_comm (τ _ _) (‖x‖⁻¹ ^ 2), ← Finset.mul_sum]
  have hlim : -(4 * Real.pi / 3) * (∑ k, ∑ l, τ k l * kelvinPartial lam mu u j k l) /
      (‖x‖ ^ 2 * (4 * Real.pi / 3)) =
      -(‖x‖⁻¹ ^ 2 * ∑ k, ∑ l, τ k l * kelvinPartial lam mu u j k l) := by
    field_simp
  rw [hlim] at hh
  apply hh.congr'
  filter_upwards with r
  have hd : referenceBall.denormalized ((r * ‖x‖) • u.ofLp) = r • x.ofLp := by
    have heq : (r * ‖x‖) • u = r • x := by rw [mul_smul, hs]
    funext i
    simpa [referenceBall, Ellipsoid.denormalized] using congrArg (fun z : E => z i) heq
  simp only [Function.comp_apply, hd, ballDipole]
  field_simp

end LeanSolid.Elastostatics.Eshelby
