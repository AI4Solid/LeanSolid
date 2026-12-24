module

public import LeanSolid.Constitutive.Hyperelasticity.Ericksen.Spatial.Representation.Cutoff
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # A smooth invariant representative by Fourier inversion -/

@[expose] public section

noncomputable section
namespace LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial.Representation

open Real MeasureTheory Filter Metric
open scoped ContDiff Topology

theorem smooth_family_derivative {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {F : P → V → ℂ} (h : ContDiff ℝ ∞ (Function.uncurry F)) (n : ℕ) :
    ContDiff ℝ ∞ (Function.uncurry (fun p => iteratedFDeriv ℝ n (F p))) := by
  induction n with
  | zero =>
    exact (continuousMultilinearCurryFin0 ℝ V ℂ).symm.contDiff.comp h
  | succ n ih =>
    let G (p : P × V) (x : V) := iteratedFDeriv ℝ n (F p.1) x
    have hg : ContDiff ℝ ∞ (Function.uncurry G) :=
      ih.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)
    have hd := hg.fderiv (contDiff_snd (n := ∞)) (by simp)
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => V) ℂ).symm.contDiff.comp hd

set_option maxHeartbeats 600000 in
theorem smooth_family_product {d : V → ℝ} {e : ℝ → ℝ} {k : Frequency × V → ℂ}
    (hd : ContDiff ℝ ∞ d) (he : ContDiff ℝ ∞ e) (hk : ContDiff ℝ ∞ k) :
    ContDiff ℝ ∞ (fun p : (ℝ × Frequency) × V => e (p.1.1 ^ 6 * d p.2) • k (p.1.2, p.2)) := by
  have ht : ContDiff ℝ ∞ (fun p : (ℝ × Frequency) × V => p.1.1 ^ 6 * d p.2) := by fun_prop
  have hp : ContDiff ℝ ∞ (fun p : (ℝ × Frequency) × V => (p.1.2, p.2)) := by fun_prop
  exact (he.comp ht).smul (hk.comp hp)

/-- The averaged wave kernel with an independent cutoff scale and frequency. -/
def scaledFamily (q : ℝ × Frequency) (t : V) :=
  cutoff q.1 t • kernel q.2 (complexify t)

theorem smooth_scaledFamily : ContDiff ℝ ∞ (Function.uncurry scaledFamily) := by
  have he : ContDiff ℝ ∞ eta := Real.smoothTransition.contDiff.comp
    (show ContDiff ℝ ∞ fun x : ℝ => 2 * x + 2 by fun_prop)
  have hd : ContDiff ℝ ∞ disc := by unfold disc; fun_prop
  exact smooth_family_product hd he joint_kernel

set_option maxHeartbeats 600000 in
theorem continuous_localized (s : V) (n : ℕ) :
    Continuous (fun ξ => iteratedFDeriv ℝ n (localized ξ) s) := by
  have hc : Continuous (fun ξ : Frequency => ((scale ξ, ξ), s)) :=
    ((continuous_const.add continuous_norm).prodMk continuous_id).prodMk continuous_const
  have he (ξ : Frequency) : localized ξ = scaledFamily (scale ξ, ξ) := rfl
  simp only [he]
  have h := (smooth_family_derivative (F := scaledFamily) smooth_scaledFamily n).continuous.comp hc
  simp only [Function.comp_def, Function.uncurry] at h
  exact h

theorem scale_integrable (g : SchwartzMap Frequency ℂ) (n : ℕ) :
    Integrable (fun ξ => scale ξ ^ n * ‖g ξ‖) := by
  suffices ∀ k : ℕ, Integrable (fun ξ => scale ξ ^ n * ‖ξ‖ ^ k * ‖g ξ‖) by
    simpa using this 0
  induction n with
  | zero =>
    intro k
    simpa using g.integrable_pow_mul volume k
  | succ n ih =>
    intro k
    convert! (ih k).add (ih (k + 1)) using 1
    funext ξ
    simp only [Pi.add_apply, scale, pow_succ]
    ring

/-- Product of the Fourier transform g and the localized kernel. -/
def integrand (g : SchwartzMap Frequency ℂ) (s : V) (ξ : Frequency) :=
  g ξ • localized ξ s

theorem smooth_localized (ξ : Frequency) : ContDiff ℝ ∞ (localized ξ) :=
  (smooth_cutoff (scale ξ)).smul (((smooth_kernel ξ).restrict_scalars ℝ).comp complexify.contDiff)

theorem integrand_series (g : SchwartzMap Frequency ℂ) (s : V) (ξ : Frequency) (i : ℕ) :
    ftaylorSeries ℝ (integrand g · ξ) s i = g ξ • iteratedFDeriv ℝ i (localized ξ) s :=
  iteratedFDeriv_const_smul_apply'
    ((smooth_localized ξ).of_le (by simp : (i : ℕ∞ω) ≤ ∞)).contDiffAt

theorem smooth_integral_ball (g : SchwartzMap Frequency ℂ) {R : ℝ} (hr : 0 ≤ R) :
    ContDiffOn ℝ ∞ (fun s => ∫ ξ, integrand g s ξ) (ball (0 : V) R) := by
  obtain ⟨C, hC⟩ := Classical.axiomOfChoice (fun n => localized_bound n hr)
  let B (i : ℕ) (ξ : Frequency) := C i * (scale ξ ^ (6 * i) * ‖g ξ‖)
  let p (s : V) (ξ : Frequency) := ftaylorSeries ℝ (integrand g · ξ) s
  refine HasFTaylorSeriesUpToOn.contDiffOn
    (hasFTaylorSeriesUpToOn_integral_of_le_bound (F := integrand g)
      (n := ∞) (p := p) (bound := B) isOpen_ball ?_ ?_ ?_ ?_)
  · intro s _ i _
    simp only [p, integrand_series]
    exact (g.continuous.smul (continuous_localized s i)).aestronglyMeasurable
  · apply Eventually.of_forall
    intro ξ s hs i _
    change ‖ftaylorSeries ℝ (integrand g · ξ) s i‖ ≤ _
    rw [integrand_series, norm_smul]
    have hs' : ‖s‖ ≤ R := by simpa using (mem_ball.mp hs).le
    refine (mul_le_mul_of_nonneg_left ((hC i).2 s ξ hs') (norm_nonneg _)).trans ?_
    unfold B
    exact le_of_eq (by ring)
  · exact fun i _ => (scale_integrable g (6 * i)).const_mul (C i)
  · apply Eventually.of_forall
    intro ξ
    have h : ContDiff ℝ ∞ (integrand g · ξ) :=
      (contDiff_const (c := g ξ)).smul (smooth_localized ξ)
    exact h.ftaylorSeries.hasFTaylorSeriesUpToOn _

theorem compact_symmetric_factor {f : V → ℝ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (hs : PermInvariantOn Set.univ f) :
    ∃ W : V → ℝ, ContDiff ℝ ∞ W ∧ ∀ u : V, f u = W (elementary u) := by
  obtain ⟨g, hg⟩ := symmetric_fourier_data hf hc hs
  have h : ContDiff ℝ ∞ (fun s => ∫ ξ, integrand g s ξ) := by
    refine contDiff_iff_contDiffAt.mpr fun s => ?_
    apply (smooth_integral_ball g (R := ‖s‖ + 1) (by positivity)).contDiffAt
    exact isOpen_ball.mem_nhds (by simp)
  refine ⟨_, Complex.reCLM.contDiff.comp h, fun u => ?_⟩
  change f u = (∫ ξ, integrand g (elementary u) ξ).re
  simp only [integrand, localized_elementary, smul_eq_mul, mul_comm (g _), hg, Complex.ofReal_re]

end LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial.Representation
