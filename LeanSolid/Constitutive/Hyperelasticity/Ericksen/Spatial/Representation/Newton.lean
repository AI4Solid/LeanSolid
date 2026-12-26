module

public import LeanSolid.Constitutive.Hyperelasticity.Ericksen.Spatial.Representation.Fourier
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Algebra.CubicDiscriminant
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Newton power sums and the entire extension of the averaged wave -/

@[expose] public section

noncomputable section
namespace LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial.Representation

open Real
open scoped ContDiff Matrix.Norms.Operator

/-- Complex triples of invariants. -/
abbrev CV := Fin 3 → ℂ

/-- Complex three-by-three matrices. -/
abbrev CM := Matrix (Fin 3) (Fin 3) ℂ

/-- Elementary symmetric functions of three complex numbers. -/
def coeffs (x y z : ℂ) : CV := ![x + y + z, x * y + y * z + z * x, x * y * z]

/-- Companion matrix of the monic cubic with coefficients s. -/
def companion (s : CV) : CM := !![0, 1, 0; 0, 0, 1; s 2, -s 1, s 0]

theorem companion_cubic (s : CV) :
    companion s ^ 3 =
      s 0 • companion s ^ 2 - s 1 • companion s + s 2 • (1 : CM) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [companion, pow_succ, Matrix.mul_apply, Fin.sum_univ_three] <;>
    ring

theorem trace_recurrence (s : CV) (n : ℕ) :
    (companion s ^ (n + 3)).trace =
      s 0 * (companion s ^ (n + 2)).trace -
      s 1 * (companion s ^ (n + 1)).trace + s 2 * (companion s ^ n).trace := by
  rw [pow_add, companion_cubic, mul_add, mul_sub, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.mul_smul, mul_one, ← pow_add, ← pow_succ, Matrix.trace_add, Matrix.trace_sub,
    Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul]
  rfl

theorem power_trace (x y z : ℂ) (n : ℕ) :
    (companion (coeffs x y z) ^ n).trace = x ^ n + y ^ n + z ^ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => norm_num [Matrix.trace]
    | 1 => simp [companion, coeffs, Matrix.trace, Fin.sum_univ_three]
    | 2 =>
      simp [companion, coeffs, Matrix.trace, Fin.sum_univ_three, pow_two]
      ring
    | k + 3 =>
      rw [trace_recurrence, ih (k + 2) (by omega), ih (k + 1) (by omega), ih k (by omega)]
      simp [coeffs, pow_add]
      ring

/-- Trace of the exponential of t times the companion matrix, the sum of exponentials over the
roots. -/
def moment (t : ℂ) (s : CV) : ℂ :=
  (NormedSpace.exp (t • companion s)).trace

theorem moment_coeffs (t x y z : ℂ) :
    moment t (coeffs x y z) =
      Complex.exp (t * x) + Complex.exp (t * y) + Complex.exp (t * z) := by
  let T := (Matrix.traceLinearMap (Fin 3) ℂ ℂ).toContinuousLinearMap
  have hm := T.hasSum (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ)
    (t • companion (coeffs x y z)))
  have h (w : ℂ) := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (t * w)
  have he := ((h x).add (h y)).add (h z)
  rw [Complex.exp_eq_exp_ℂ]
  apply hm.unique
  convert! he using 1
  funext n
  change ((n.factorial : ℂ)⁻¹ • (t • companion (coeffs x y z)) ^ n).trace = _
  rw [smul_pow, Matrix.trace_smul, Matrix.trace_smul, power_trace]
  simp only [smul_eq_mul, mul_pow]
  ring

theorem smooth_companion : ContDiff ℂ ∞ companion := by
  have he : companion = fun s : CV =>
      ∑ i, ∑ j, companion s i j • (Matrix.single i j 1 : CM) := by
    funext s
    simp only [Matrix.smul_single, smul_eq_mul, mul_one]
    exact Matrix.matrix_eq_sum_single (companion s)
  rw [he]
  refine ContDiff.sum fun i _ => ContDiff.sum fun j _ => ?_
  have h : ContDiff ℂ ∞ (fun s => companion s i j) := by
    fin_cases i <;> fin_cases j <;> simp [companion] <;> fun_prop
  exact h.smul (contDiff_const (c := (Matrix.single i j 1 : CM)))

theorem smooth_moment : ContDiff ℂ ∞ (Function.uncurry moment) := by
  have h : ContDiff ℂ ∞ (NormedSpace.exp : CM → CM) :=
    contDiff_iff_contDiffAt.mpr fun x => (NormedSpace.exp_analytic (𝕂 := ℂ) x).contDiffAt
  exact (Matrix.traceLinearMap (Fin 3) ℂ ℂ).toContinuousLinearMap.contDiff.comp
    (h.comp (contDiff_fst.smul (smooth_companion.comp contDiff_snd)))

/-- Entire function of the invariants that extends the averaged plane wave. -/
def kernel (ξ : Frequency) (s : CV) : ℂ :=
  let a := phase (ξ 0)
  let b := phase (ξ 1)
  let c := phase (ξ 2)
  6⁻¹ * (moment a s * moment b s * moment c s - moment (a + b) s * moment c s -
    moment (a + c) s * moment b s - moment (b + c) s * moment a s + 2 * moment (a + b + c) s)

theorem kernel_coeffs (ξ : Frequency) (x y z : ℂ) :
    kernel ξ (coeffs x y z) = 6⁻¹ * ∑ i, (
      Complex.exp (phase (ξ 0) * ![x, y, z] (labels i 0)) *
      Complex.exp (phase (ξ 1) * ![x, y, z] (labels i 1)) *
      Complex.exp (phase (ξ 2) * ![x, y, z] (labels i 2))) := by
  norm_num [kernel, moment_coeffs, add_mul, Complex.exp_add, Fin.sum_univ_six, labels,
    Equiv.Perm.mul_apply, Equiv.swap_apply_def]
  ring

/-- Inclusion of real triples into complex triples as a continuous linear map. -/
def complexify : V →L[ℝ] CV :=
  ContinuousLinearMap.pi fun i => Complex.ofRealCLM.comp (ContinuousLinearMap.proj i)

open LeanSolid.ContinuumMechanics.Hyperelasticity in
theorem complexify_elementary (u : V) :
    complexify (elementary u) = coeffs (u 0) (u 1) (u 2) := by
  funext i
  change (elementary u i : ℂ) = _
  fin_cases i <;> simp [elementary, rivlin_diagonal_invariants, coeffs]
  ring

theorem kernel_elementary (ξ : Frequency) (u : V) :
    kernel ξ (complexify (elementary u)) = averagedWave u ξ := by
  have he : ![(u 0 : ℂ), (u 1 : ℂ), (u 2 : ℂ)] = complexify u := by
    funext i
    change _ = (u i : ℂ)
    fin_cases i <;> rfl
  simp only [complexify_elementary, kernel_coeffs, he, averagedWave, wave_product]
  rfl

theorem smooth_kernel (ξ : Frequency) : ContDiff ℂ ∞ (kernel ξ) := by
  have h (t : ℂ) : ContDiff ℂ ∞ (moment t) :=
    smooth_moment.comp (contDiff_const.prodMk contDiff_id)
  unfold kernel
  fun_prop

theorem joint_kernel :
    ContDiff ℝ ∞ (fun p : Frequency × V => kernel p.1 (complexify p.2)) := by
  have h (f : Frequency × V → ℂ) (hf : ContDiff ℝ ∞ f) :
      ContDiff ℝ ∞ (fun p => moment (f p) (complexify p.2)) :=
    (smooth_moment.restrict_scalars ℝ).comp (hf.prodMk (complexify.contDiff.comp contDiff_snd))
  let a (i : Fin 3) (p : Frequency × V) := phase (p.1 i)
  have ha (i : Fin 3) : ContDiff ℝ ∞ (a i) := by
    change ContDiff ℝ ∞ (fun p : Frequency × V => phase (coordinates p.1 i))
    have hr : ContDiff ℝ ∞ (fun p : Frequency × V => 2 * π * coordinates p.1 i) := by fun_prop
    exact (Complex.ofRealCLM.contDiff.comp hr).mul (contDiff_const (c := Complex.I))
  have m (i) := h (a i) (ha i)
  have d (i j) := h _ ((ha i).add (ha j))
  have t := h _ (((ha 0).add (ha 1)).add (ha 2))
  exact (contDiff_const (c := (6:ℂ)⁻¹)).mul (((((((m 0).mul (m 1)).mul (m 2)).sub
    ((d 0 1).mul (m 2))).sub ((d 0 2).mul (m 1))).sub ((d 1 2).mul (m 0))).add
    ((contDiff_const (c := (2:ℂ))).mul t))

end LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial.Representation
