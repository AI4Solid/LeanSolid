module

public import LeanSolid.Elastostatics.Eshelby.KelvinLocalization
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Scale invariant bounds for the Kelvin dipole and its derivative -/

@[expose] public section
namespace LeanSolid.Elastostatics.Eshelby
open LeanSolid.Math MeasureTheory Filter Metric
open scoped Topology
local notation "E" => EuclideanSpace ℝ (Fin 3)

noncomputable def polarizedDipole (lam mu : ℝ) (τ : Tensor 3) (j : Fin 3) (x : E) : ℝ :=
  ∑ k, ∑ l, τ k l * kelvinPartial lam mu x j k l

theorem contDiffOn_polarizedDipole (lam mu : ℝ) (τ : Tensor 3) (j : Fin 3) :
    ContDiffOn ℝ 1 (polarizedDipole lam mu τ j) {x | x ≠ 0} := by
  unfold polarizedDipole
  exact ContDiffOn.sum fun k _ => ContDiffOn.sum fun l _ =>
    contDiffOn_const.mul (contDiffOn_kelvinPartial lam mu j k l)

theorem polarizedDipole_smul (lam mu : ℝ) (τ : Tensor 3) (j : Fin 3)
    {r : ℝ} (hr : 0 < r) {x : E} (hx : x ≠ 0) :
    polarizedDipole lam mu τ j (r • x) = r⁻¹ ^ 2 * polarizedDipole lam mu τ j x := by
  unfold polarizedDipole
  simp only [Finset.mul_sum, kelvinPartial_smul lam mu r hr x hx, mul_left_comm (τ _ _) (r⁻¹ ^ 2)]

private theorem dipole_deriv_scale {f : E → ℝ} (hc : ContDiffOn ℝ 1 f {x | x ≠ 0})
    (h : ∀ {r : ℝ}, 0 < r → ∀ {x : E}, x ≠ 0 → f (r • x) = r⁻¹ ^ 2 * f x)
    {r : ℝ} (hr : 0 < r) {x : E} (hx : x ≠ 0) :
    fderiv ℝ f (r • x) = (r⁻¹ ^ 3) • fderiv ℝ f x := by
  have hd (z : E) (hz : z ≠ 0) : DifferentiableAt ℝ f z :=
    (hc.contDiffAt (isOpen_ne.mem_nhds hz)).differentiableAt (by simp)
  have ha := (hd _ (smul_ne_zero hr.ne' hx)).hasFDerivAt.comp x
    ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul r)
  have hb := (hd x hx).hasFDerivAt.const_smul (r⁻¹ ^ 2)
  have he : (f ∘ (r • (id : E → E))) =ᶠ[𝓝 x] (r⁻¹ ^ 2) • f := by
    filter_upwards [isOpen_ne.mem_nhds hx] with z hz
    exact h hr hz
  have hu := (ha.congr_of_eventuallyEq he.symm).unique hb
  ext v
  have hv := DFunLike.congr_fun hu v
  simp only [ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.id_apply, map_smul, smul_eq_mul] at hv ⊢
  field_simp at hv ⊢
  linarith

/-- The kernel is of order minus two, its derivative of order minus three.
The same constant works for every nonzero relative position. -/
theorem polarizedDipole_bounds (lam mu : ℝ) (τ : Tensor 3) (j : Fin 3) :
    let f := polarizedDipole lam mu τ j
    ∃ C : ℝ, 0 < C ∧ ∀ x : E, x ≠ 0 →
      ‖f x‖ ≤ C / ‖x‖ ^ 2 ∧ ‖fderiv ℝ f x‖ ≤ C / ‖x‖ ^ 3 := by
  intro f
  have hc := contDiffOn_polarizedDipole lam mu τ j
  have hd := hc.continuousOn_fderiv_of_isOpen isOpen_ne le_rfl
  have hs : sphere (0 : E) 1 ⊆ {x | x ≠ 0} := by
    intro x hx
    exact norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp hx]; norm_num)
  obtain ⟨A, hA⟩ := (isCompact_sphere (0 : E) 1).exists_bound_of_continuousOn
    (hc.continuousOn.mono hs)
  obtain ⟨B, hB⟩ := (isCompact_sphere (0 : E) 1).exists_bound_of_continuousOn (hd.mono hs)
  refine ⟨max 1 (max A B), lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro x hx
  have hp := norm_pos_iff.mpr hx
  have hu : ‖x‖⁻¹ • x ∈ sphere (0 : E) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ hp.ne']
  have h₁ := polarizedDipole_smul lam mu τ j hp (hs hu)
  have h₂ := dipole_deriv_scale hc (polarizedDipole_smul lam mu τ j) hp (hs hu)
  rw [smul_inv_smul₀ hp.ne'] at h₁ h₂
  unfold f
  rw [h₁, h₂, norm_mul, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ ‖x‖⁻¹ ^ 2),
    Real.norm_of_nonneg (by positivity : 0 ≤ ‖x‖⁻¹ ^ 3), inv_pow, inv_pow,
    div_eq_inv_mul, div_eq_inv_mul]
  exact ⟨mul_le_mul_of_nonneg_left ((hA _ hu).trans (le_max_of_le_right (le_max_left _ _)))
    (by positivity), mul_le_mul_of_nonneg_left
      ((hB _ hu).trans (le_max_of_le_right (le_max_right _ _))) (by positivity)⟩

/-- Uniform bound for difference quotients on the part of the source
at least twice as far from the pole as the observer displacement. -/
theorem polarizedDipole_increment (lam mu : ℝ) (τ : Tensor 3) (j : Fin 3) :
    let f := polarizedDipole lam mu τ j
    ∃ C : ℝ, 0 < C ∧ ∀ x h : E, x ≠ 0 → 2 * ‖h‖ ≤ ‖x‖ →
      ‖f (x + h) - f x‖ ≤ C / ‖x‖ ^ 3 * ‖h‖ := by
  intro f
  obtain ⟨C, hp, hb⟩ := polarizedDipole_bounds lam mu τ j
  refine ⟨8 * C, by positivity, ?_⟩
  intro x h hx hh
  have hn := norm_pos_iff.mpr hx
  let S := closedBall x (‖x‖ / 2)
  have hl (z : E) (hz : z ∈ S) : ‖x‖ / 2 ≤ ‖z‖ := by
    have he := mem_closedBall.mp hz
    rw [dist_eq_norm, norm_sub_rev] at he
    linarith [norm_sub_norm_le x z]
  have hz (z : E) (h : z ∈ S) : z ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le (by positivity) (hl z h))
  have hd (z : E) (h : z ∈ S) : DifferentiableAt ℝ f z :=
    ((contDiffOn_polarizedDipole lam mu τ j).contDiffAt
      (isOpen_ne.mem_nhds (hz z h))).differentiableAt (by simp)
  have hbound (z : E) (h : z ∈ S) : ‖fderiv ℝ f z‖ ≤ 8 * C / ‖x‖ ^ 3 := by
    refine (hb z (hz z h)).2.trans ?_
    calc
      _ ≤ C / (‖x‖ / 2) ^ 3 := div_le_div_of_nonneg_left hp.le (by positivity)
        (pow_le_pow_left₀ (by positivity) (hl z h) 3)
      _ = _ := by ring
  have hmem : x + h ∈ S := by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    linarith
  simpa only [add_sub_cancel_left] using
    (convex_closedBall x (‖x‖ / 2)).norm_image_sub_le_of_norm_fderiv_le hd hbound
      (mem_closedBall_self (by positivity)) hmem

end LeanSolid.Elastostatics.Eshelby
