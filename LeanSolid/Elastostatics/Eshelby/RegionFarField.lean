module

public import LeanSolid.Elastostatics.Eshelby.KelvinVolume
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module

/-! # Leading far field of a bounded region -/

@[expose] public section
namespace LeanSolid.Elastostatics.Eshelby
open LeanSolid.Math MeasureTheory Filter Metric
open scoped Topology
local notation "E" => EuclideanSpace ℝ (Fin 3)

private theorem scaled_kelvin_limit (lam mu : ℝ) (j k l : Fin 3)
    (u y : E) (hu : u ≠ 0) :
    Tendsto (fun r : ℝ => r ^ 2 * kelvinPartial lam mu (r • u - y) j k l)
      atTop (𝓝 (kelvinPartial lam mu u j k l)) := by
  have ht : Tendsto (fun r : ℝ => u - r⁻¹ • y) atTop (𝓝 u) := by
    simpa using (tendsto_const_nhds (x := u)).sub
      ((tendsto_inv_atTop_zero (𝕜 := ℝ)).smul (tendsto_const_nhds (x := y)))
  have hc := (continuousOn_kelvinPartial lam mu j k l).continuousAt (isOpen_ne.mem_nhds hu)
  apply (hc.tendsto.comp ht).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ), ht.eventually (isOpen_ne.mem_nhds hu)] with r hr h
  rw [show r • u - y = r • (u - r⁻¹ • y) by rw [smul_sub, smul_inv_smul₀ hr.ne'],
    kelvinPartial_smul lam mu r hr _ h]
  simp only [Function.comp_apply]
  field_simp

private noncomputable def dipoleValue (lam mu : ℝ) (τ : Tensor 3) (j : Fin 3) (x : E) :=
  ∑ k, ∑ l, τ k l * kelvinPartial lam mu x j k l

private theorem continuousOn_dipoleValue (lam mu : ℝ) (τ : Tensor 3) (j : Fin 3) :
    ContinuousOn (dipoleValue lam mu τ j) {x | x ≠ 0} :=
  continuousOn_finsetSum _ fun k _ => continuousOn_finsetSum _ fun l _ =>
    (continuousOn_kelvinPartial lam mu j k l).const_mul _

private theorem scaled_dipole_bound (s : Set E) (hs : Bornology.IsBounded s)
    (lam mu : ℝ) (τ : Tensor 3) (j : Fin 3) (u : E) (hu : u ≠ 0) :
    ∃ C : ℝ, ∀ᶠ r : ℝ in atTop, ∀ y ∈ s, r • u - y ≠ 0 ∧
      ‖r ^ 2 * dipoleValue lam mu τ j (r • u - y)‖ ≤ C := by
  let f := dipoleValue lam mu τ j
  have hc : ContinuousAt f u :=
    (continuousOn_dipoleValue lam mu τ j).continuousAt (isOpen_ne.mem_nhds hu)
  obtain ⟨δ,hδ,hb⟩ := Metric.mem_nhds_iff.mp (inter_mem (isOpen_ne.mem_nhds hu)
    (hc.norm.eventually (gt_mem_nhds (lt_add_one ‖f u‖))))
  obtain ⟨R,hR,hbR⟩ := hs.exists_pos_norm_lt
  refine ⟨|f u| + 1, ?_⟩
  filter_upwards [eventually_gt_atTop (R / δ)] with r hr
  intro y hy
  have hp := lt_trans (div_pos hR hδ) hr
  have hm : u - r⁻¹ • y ∈ ball u δ := by
    rw [mem_ball, dist_eq_norm, sub_right_comm, sub_self, zero_sub, norm_neg,
      norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_lt_iff₀ hp]
    exact (hbR y hy).trans ((div_lt_iff₀ hδ).mp hr)
  obtain ⟨hn,hv⟩ := hb hm
  rw [show r • u - y = r • (u - r⁻¹ • y) by rw [smul_sub, smul_inv_smul₀ hp.ne']]
  refine ⟨smul_ne_zero hp.ne' hn, ?_⟩
  have he : r ^ 2 * dipoleValue lam mu τ j (r • (u - r⁻¹ • y)) = f (u - r⁻¹ • y) := by
    unfold f dipoleValue
    simp only [Finset.mul_sum, kelvinPartial_smul lam mu r hp _ hn]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    field_simp
  rw [he]
  exact le_of_lt hv


/-- Kelvin far-field law for any bounded measurable inclusion. Only its
volume enters the leading coefficient for uniform polarization stress. -/
theorem tendsto_sq_mul_kelvinVolume (s : Set E) (hs : Bornology.IsBounded s)
    (hsm : MeasurableSet s) (lam mu : ℝ) (τ : Tensor 3) (j : Fin 3)
    (u : E) (hu : u ≠ 0) :
    Tendsto (fun r : ℝ => r ^ 2 * kelvinVolumeDisplacement s lam mu τ (r • u) j)
      atTop (𝓝 (-(volume.real s) * ∑ k, ∑ l, τ k l * kelvinPartial lam mu u j k l)) := by
  obtain ⟨C,hC⟩ := scaled_dipole_bound s hs lam mu τ j u hu
  let F := fun (r : ℝ) (y : E) => r ^ 2 * dipoleValue lam mu τ j (r • u - y)
  have ht : Tendsto (fun r => ∫ y in s, F r y) atTop
      (𝓝 (∫ _ in s, dipoleValue lam mu τ j u)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => C)
    · exact Eventually.of_forall fun r =>
        ((integrableOn_kelvinVolume_all s hs lam mu τ (r • u) j).const_mul
          (r ^ 2)).aestronglyMeasurable
    · filter_upwards [hC] with r hr
      filter_upwards [ae_restrict_mem hsm] with y hy
      exact (hr y hy).2
    · exact integrableOn_const hs.measure_lt_top.ne
    · apply ae_of_all
      intro y
      simp only [F, dipoleValue, Finset.mul_sum, mul_left_comm (_ ^ 2) (τ _ _)]
      exact tendsto_finsetSum _ fun k _ => tendsto_finsetSum _ fun l _ =>
        (scaled_kelvin_limit lam mu j k l u y hu).const_mul _
  rw [setIntegral_const, smul_eq_mul] at ht
  rw [neg_mul]
  apply ht.neg.congr'
  filter_upwards with r
  rw [kelvinVolumeDisplacement, mul_neg, ← integral_const_mul]
  rfl


end LeanSolid.Elastostatics.Eshelby
