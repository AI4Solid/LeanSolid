module

public import LeanSolid.Constitutive.Hyperelasticity.Ericksen.Spatial.Representation.Finite.Branches
import LeanSolid.Math.Calculus.Theorems
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Continuous differentiability in the regular root chart -/

@[expose] public section

noncomputable section
namespace LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial.Representation.Finite

open LeanSolid.Math LeanSolid.ContinuumMechanics
open LeanSolid.ContinuumMechanics.Hyperelasticity
open scoped ContDiff Matrix.Norms.Operator Topology
open Filter
variable {H f : V → ℝ} {n N m : ℕ} {b : Fin N → ℝ}

theorem normal_zero (f : V → ℝ) {v : V} (hv : v 2 = 0) :
    normal f v = partialDeriv (partialDeriv f 2) 2 v / 2 := by
  have hs (c : ℝ) : stretch c v = v := by
    change ![v 0, v 1, c * v 2] = v
    funext i
    fin_cases i <;> simp [hv]
  simp [normal, hs]

theorem normal_blend (hf : ContDiff ℝ 2 f) (hb : Moments m b) (hm : 1 ≤ m)
    {v : V} (hv : v 2 = 0) : normal (blend b f) v = -normal f v := by
  have hd := (contDiff_partial hf (k := 1) (by norm_num) 2).differentiable one_ne_zero
  rw [normal_zero _ hv, normal_zero _ hv, blend_partial (hf.differentiable (by norm_num)),
    blend_partial hd]
  have hs (c : ℝ) : stretch c v = v := by
    change ![v 0, v 1, c * v 2] = v
    funext i
    fin_cases i <;> simp [hv]
  have h : ∑ i, b i * node i = 1 := by simpa using hb 1 hm
  have hm' : ∑ i, move (move b 2) 2 i = -1 := by
    simp only [move, factor, ↓reduceIte, mul_assoc, ← pow_two, scale_sq,
      mul_neg, Finset.sum_neg_distrib, h]
  simp only [blend, hs, ← Finset.sum_mul, hm']
  ring

theorem Joined.seam (h : Joined (n+3) b H) (hb : Moments m b) (hm : 1 ≤ m)
    {v : V} (hv : v 2 = 0) (i : Fin 3) :
    factor (-1) i * descend (branch (-1) H) i v = descend (branch 1 H) i v := by
  have hf : ContDiff ℝ 2 (branch 1 H) := h.plus.of_le (by norm_cast; omega)
  have hg : ContDiff ℝ 2 (branch (-1) H) := h.minus.of_le (by norm_cast; omega)
  have ha : ContDiff ℝ 2 (blend b (branch 1 H)) :=
    blend_regular (n := 2) hf b
  have hh (j : Fin 3) := partial_sub (hg.differentiable (by norm_num))
    (ha.differentiable (by norm_num)) j
  by_cases hi : i = 2
  · subst i
    have hz := ((h.vanish.partial 2).partial 2).vanish hv
    unfold errorTerm at hz
    rw [hh, partial_sub ((contDiff_partial hg (k := 1) (by norm_num) 2).differentiable one_ne_zero)
      ((contDiff_partial ha (k := 1) (by norm_num) 2).differentiable one_ne_zero)] at hz
    have he := normal_blend hf hb hm hv
    rw [normal_zero _ hv] at he
    simp only [factor, descend, ↓reduceIte, normal_zero (branch (-1) H) hv]
    linarith
  · have hz := (h.vanish.partial i).vanish hv
    unfold errorTerm at hz
    rw [hh, blend_partial (hf.differentiable (by norm_num))] at hz
    have he : move b i = b := by funext j; simp [move, factor, hi]
    simp only [he, blend_zero hb _ hv] at hz
    simpa [factor, descend, hi] using sub_eq_zero.mp hz

/-- Derivative along axis i in the squared coordinate, computed from the branch on each side of
the seam. -/
def seamD (H : V → ℝ) (i : Fin 3) (v : V) :=
  if 0 ≤ v 2 then descend (branch 1 H) i (rootAt 1 v)
  else factor (-1) i * descend (branch (-1) H) i (rootAt (-1) v)

theorem Joined.seam_cont (h : Joined (n+3) b H) (hb : Moments m b) (hm : 1 ≤ m)
    (i : Fin 3) : Continuous (seamD H i) := by
  have hc (d : ℝ) : Continuous (rootAt d) := by
    apply continuous_pi
    intro j
    fin_cases j <;> simp [rootAt] <;> fun_prop
  have hp := descend_regular (n := 0) (h.plus.of_le (by norm_cast; omega)) i
  have hn := descend_regular (n := 0) (h.minus.of_le (by norm_cast; omega)) i
  apply (hp.continuous.comp (hc 1)).if_le
    (continuous_const.mul (hn.continuous.comp (hc (-1)))) continuous_const (continuous_apply 2)
  intro v hv
  have he (d : ℝ) : rootAt d v = v := by
    funext j
    fin_cases j <;> simp [rootAt, ← hv]
  simp only [Pi.mul_apply, Function.comp_apply, he]
  exact (h.seam hb hm (v := v) hv.symm i).symm

theorem Joined.seam_off (h : Joined (n+3) b H) {v : V} (hv : v 2 ≠ 0) :
    HasFDerivAt (H ∘ chart) (covector fun i => seamD H i v) v := by
  have aux (d : ℝ) (hd : d^2 = 1) (hc : ContDiff ℝ 2 (branch d H)) (hp : 0 < d*v 2) :
      HasFDerivAt (H ∘ chart)
        (covector fun i => factor d i * descend (branch d H) i (rootAt d v)) v := by
    have he : H ∘ chart =ᶠ[𝓝 v] branch d H ∘ rootAt d := by
      have hg : Continuous (fun w : V => d * w 2) := by fun_prop
      filter_upwards [hg.continuousAt.eventually (lt_mem_nhds hp)] with w hw
      exact (branch_root hd (v := w) (le_of_lt hw) H).symm
    exact (partials_deriv ((hc.differentiable (by norm_num) _).comp v
      (rootAt_deriv hp).differentiableAt)
      ((even_branch d H).rootAt_partial hc hp)).congr_of_eventuallyEq he
  rcases lt_or_gt_of_ne hv with hv | hv
  · simpa only [seamD, not_le.mpr hv, ↓reduceIte] using
      aux (-1) (by norm_num) (h.minus.of_le (by norm_cast; omega)) (by linarith)
  · simpa [seamD, hv.le, factor] using
      aux 1 (by norm_num) (h.plus.of_le (by norm_cast; omega)) (by linarith)

theorem Joined.chart_c1 (h : Joined (n+3) b H) (hb : Moments m b) (hm : 1 ≤ m) :
    ContDiff ℝ 1 (H ∘ chart) := by
  have hc := covector_regular (n := 0) (g := seamD H)
    (fun i => by rw [Nat.cast_zero, contDiff_zero]; exact h.seam_cont hb hm i)
  have hd := across_plane 2 (h.cont.comp chart_regular.continuous)
    hc.continuous (fun _ hv => h.seam_off hv)
  rw [show (1 : ℕ∞ω) = 0+1 by simp, contDiff_succ_iff_fderiv]
  refine ⟨fun v => (hd v).differentiableAt, by simp, ?_⟩
  rw [show fderiv ℝ (H ∘ chart) = fun v => covector (fun i => seamD H i v)
    from funext fun v => (hd v).fderiv]
  simpa using hc

/-- The centered coefficients lie off the triple-root line. -/
def Off (s : V) : Prop := s 1 ≠ 0 ∨ s 2 ≠ 0

theorem Joined.off (h : Joined (n+3) b H) (hb : Moments m b) (hm : 1 ≤ m)
    {s : V} (hs : Off s) : ContDiffAt ℝ 1 H s := by
  obtain ⟨v, rfl⟩ := chart_onto s
  obtain ⟨w, he, hr⟩ := regular_input v hs
  rw [← he]
  obtain ⟨g, hg, _, hsec⟩ := chart_section hr
  apply ((h.chart_c1 hb hm).contDiffAt.comp _ (hg.of_le (by simp))).congr_of_eventuallyEq
  filter_upwards [hsec] with s he'
  simp [he']

end LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial.Representation.Finite
