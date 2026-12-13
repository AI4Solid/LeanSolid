import Adapters.PDEAtlas.CutoffEnergy
import LeanSolid.Math.AmplitudeCutoff

open MeasureTheory Set LeanSolid.Elastostatics.Sobolev.Domain
open scoped ContDiff NNReal
noncomputable section
namespace LeanSolid.PDEAtlas
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 250000
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
  (b : Bornology.IsBounded (coordinates '' Ω))

def composeField (T : ℝ → ℝ) (ht : ContDiff ℝ ∞ T) (w : smoothFields n) :
    smoothFields n :=
  ⟨fun i => T ∘ w.val i, fun i => ht.comp (w.property i)⟩

theorem compose_bulk (hb : Bornology.IsBounded Ω)
    {T : ℝ → ℝ} (ht : ContDiff ℝ ∞ T) {C : ℝ≥0} (hc : LipschitzWith C T)
    (w v : smoothFields n) :
    dist (smoothGraph b (composeField T ht w)).fst (smoothGraph b (composeField T ht v)).fst ≤
      C * dist (smoothGraph b w).fst (smoothGraph b v).fst := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [dist_eq_norm, dist_eq_norm, mul_pow, PiLp.norm_sq_eq_of_L2,
    PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have h := value_sq b (composeField T ht w - composeField T ht v) i
  have h' := value_sq b (w-v) i
  rw [map_sub] at h h'
  refine h.trans_le ?_
  rw [show ‖((smoothGraph b w).fst - (smoothGraph b v).fst) i‖^2 = _ from h',
    ← integral_const_mul]
  have hi : IntegrableOn _ Ω := (((((w-v).property i).comp coordinates.contDiff).continuous.pow 2).continuousOn.integrableOn_compact hb.isCompact_closure).mono_set subset_closure
  apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _)
    (hi.const_mul _)
  apply Filter.Eventually.of_forall
  intro x
  have he := hc.dist_le_mul (w.val i (coordinates x)) (v.val i (coordinates x))
  rw [Real.dist_eq, Real.dist_eq] at he
  change (T (w.val i (coordinates x)) - T (v.val i (coordinates x)))^2 ≤
    (C : ℝ)^2 * (w.val i (coordinates x) - v.val i (coordinates x))^2
  simpa only [mul_pow, sq_abs] using pow_le_pow_left₀ (abs_nonneg _) he 2

theorem compose_energy (hb : Bornology.IsBounded Ω)
    {T : ℝ → ℝ} (ht : ContDiff ℝ ∞ T) {C : ℝ≥0} (hc : LipschitzWith C T)
    (ha : ∀ x, |T x| ≤ |x|) (w : smoothFields n) :
    ‖smoothGraph b (composeField T ht w)‖ ≤ (1 + (C : ℝ)) * ‖smoothGraph b w‖ := by
  let u := composeField T ht w
  have hv (i : Fin n) : ‖(smoothGraph b u).fst i‖^2 ≤ ‖(smoothGraph b w).fst i‖^2 := by
    rw [value_sq, value_sq]
    have hi : IntegrableOn _ Ω := ((((w.property i).comp coordinates.contDiff).continuous.pow 2).continuousOn.integrableOn_compact hb.isCompact_closure).mono_set subset_closure
    apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _) hi
    exact Filter.Eventually.of_forall fun x => sq_le_sq.mpr (ha _)
  have hg (i j : Fin n) : ‖(smoothGraph b u).snd i j‖^2 ≤
      (C : ℝ)^2 * ‖(smoothGraph b w).snd i j‖^2 := by
    rw [derivative_sq, derivative_sq, ← integral_const_mul]
    let f := w.val i ∘ coordinates
    have hf : ContDiff ℝ ∞ f := (w.property i).comp coordinates.contDiff
    let e := EuclideanSpace.single j (1 : ℝ)
    have hd : Continuous (fun x => fderiv ℝ f x e) :=
      (hf.continuous_fderiv (by simp)).clm_apply continuous_const
    have hi : IntegrableOn _ Ω := ((hd.pow 2).continuousOn.integrableOn_compact hb.isCompact_closure).mono_set
      subset_closure
    apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      (hi.const_mul _)
    apply Filter.Eventually.of_forall
    intro x
    change (fderiv ℝ (T ∘ f) x e)^2 ≤ (C : ℝ)^2 * (fderiv ℝ f x e)^2
    rw [fderiv_comp x (ht.differentiable (by simp) _) (hf.differentiable (by simp) _),
      ContinuousLinearMap.comp_apply, ← mul_pow, sq_le_sq, abs_mul, abs_of_nonneg C.coe_nonneg]
    exact (fderiv ℝ T (f x)).le_of_opNorm_le (norm_fderiv_le_of_lipschitz ℝ hc) _
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2, mul_add]
  apply add_le_add
  · rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    exact (Finset.sum_le_sum (fun i _ => hv i)).trans
      (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by simp)))
  · have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
      Finset.sum_le_sum (s := Finset.univ) (fun j _ => hg i j))
    simp only [← Finset.mul_sum] at hs
    simp only [PiLp.norm_sq_eq_of_L2]
    exact hs.trans (by gcongr; simp)

end LeanSolid.PDEAtlas
