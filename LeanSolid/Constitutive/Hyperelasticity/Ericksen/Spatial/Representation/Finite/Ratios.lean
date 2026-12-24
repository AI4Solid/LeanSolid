module

public import LeanSolid.Constitutive.Hyperelasticity.Ericksen.Spatial.Representation.Finite.Division
import LeanSolid.Math.Calculus.Theorems
import LeanSolid.Constitutive.Hyperelasticity.Ericksen.Calculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Bounded rational factors acting on vanishing jets -/

@[expose] public section

noncomputable section
namespace LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial.Representation.Finite

open LeanSolid.Math LeanSolid.ContinuumMechanics
open LeanSolid.ContinuumMechanics.Hyperelasticity
open scoped ContDiff Matrix.Norms.Operator Topology
open Filter
variable {f g : V → ℝ} {n : ℕ}

/-- Multiplication by g preserves flatness to order n. -/
def Acts (n : ℕ) (g : V → ℝ) := ∀ {f : V → ℝ}, Flat n f → Flat n (fun v => g v * f v)

/-- A function bounded by one and differentiable away from the plane of zero last coordinate. -/
def Controlled (g : V → ℝ) : Prop :=
  (∀ v, |g v| ≤ 1) ∧ ∀ v : V, v 2 ≠ 0 → DifferentiableAt ℝ g v

theorem Controlled.cont (hg : Controlled g) (hf : Flat n f) :
    Continuous (fun v => g v * f v) := by
  apply continuous_iff_continuousAt.mpr
  intro v
  by_cases hv : v 2 = 0
  · have ht := hf.regular.continuous.continuousAt (x := v)
    have hz : Tendsto f (𝓝 v) (𝓝 0) := by rw [← hf.vanish hv]; exact ht.tendsto
    change Tendsto _ _ (𝓝 (g v * f v))
    rw [hf.vanish hv, mul_zero, tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun w => ?_) (tendsto_zero_iff_norm_tendsto_zero.mp hz)
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hg.1 w)
  exact (hg.2 v hv).continuousAt.mul hf.regular.continuous.continuousAt

theorem Controlled.step (hg : Controlled g) (h : Acts n g)
    (hd : ∀ i, Acts n (fun v => v 2 * partialDeriv g i v)) : Acts (n+1) g := by
  intro f hf
  have H (i : Fin 3) := (h (hf.partial i)).add (hd i hf.quot)
  refine flat_of_partials (hg.cont hf) (fun v hv => by simp [hf.vanish hv]) H
    (fun v hv => (hg.2 v hv).mul (hf.regular.differentiable (by simp) v)) ?_
  intro v hv i
  rw [partial_mul_at (hg.2 v hv) (hf.regular.differentiable (by simp) v)]
  field_simp

/-- Quadratic form in the last two coordinates that vanishes only on the triple-root line. -/
def radius (v : V) : ℝ := v 2 ^ 2 + 9 * v 1 ^ 2

/-- Bounded ratio of the squared last coordinate to `radius`. -/
def ratioA (v : V) := v 2 ^ 2 / radius v

/-- Bounded ratio of the product of the last two coordinates to `radius`. -/
def ratioB (v : V) := v 1 * v 2 / radius v

theorem radius_pos {v : V} (hv : v 2 ≠ 0) : 0 < radius v := by
  unfold radius
  positivity

theorem ratioA_control : Controlled ratioA := by
  constructor
  · intro v
    by_cases hv : v 2 = 0
    · simp [ratioA, hv]
    rw [ratioA, abs_of_nonneg (div_nonneg (sq_nonneg _) (radius_pos hv).le),
      div_le_iff₀ (radius_pos hv)]
    unfold radius
    nlinarith
  · intro v hv
    have := (radius_pos hv).ne'
    unfold ratioA
    exact diff_quot (by fun_prop) (by unfold radius; fun_prop) this

theorem ratioB_control : Controlled ratioB := by
  constructor
  · intro v
    by_cases hv : v 2 = 0
    · simp [ratioB, hv]
    rw [ratioB, abs_div, abs_of_pos (radius_pos hv), div_le_iff₀ (radius_pos hv), abs_le]
    unfold radius
    constructor <;> nlinarith [sq_nonneg (v 1 - v 2), sq_nonneg (v 1 + v 2)]
  · intro v hv
    unfold ratioB
    exact diff_quot (by fun_prop) (by unfold radius; fun_prop) (radius_pos hv).ne'

theorem ratioA_partial (v : V) (i : Fin 3) :
    v 2 * partialDeriv ratioA i v =
      ![0, -18 * ratioA v * ratioB v, 2 * ratioA v - 2 * ratioA v * ratioA v] i := by
  by_cases hv : v 2 = 0
  · fin_cases i <;> simp [hv, ratioA, ratioB]
  have hn := (radius_pos hv).ne'
  have hf : DifferentiableAt ℝ (fun w : V => w 2 ^ 2) v := by fun_prop
  have hg : DifferentiableAt ℝ radius v := by unfold radius; fun_prop
  unfold ratioA
  rw [quotient_partial hf hg hn]
  unfold radius
  have hr := hn
  unfold radius at hr
  rw [pow_two, pow_two] at hr
  fin_cases i <;>
    simp (disch := fun_prop) [ratioB, radius, pow_two, partial_add, partial_mul, partial_const,
      partial_coord, Pi.single_apply] <;>
    field_simp <;> ring

theorem ratioB_partial (v : V) (i : Fin 3) :
    v 2 * partialDeriv ratioB i v =
      ![0, ratioA v - 18 * ratioB v * ratioB v, ratioB v - 2 * ratioA v * ratioB v] i := by
  by_cases hv : v 2 = 0
  · fin_cases i <;> simp [hv, ratioA, ratioB]
  have hn := (radius_pos hv).ne'
  have hf : DifferentiableAt ℝ (fun w : V => w 1 * w 2) v := by fun_prop
  have hg : DifferentiableAt ℝ radius v := by unfold radius; fun_prop
  unfold ratioB
  rw [quotient_partial hf hg hn]
  unfold radius
  have hr := hn
  unfold radius at hr
  rw [pow_two, pow_two] at hr
  fin_cases i <;>
    simp (disch := fun_prop) [ratioA, radius, pow_two, partial_add, partial_mul, partial_const,
      partial_coord, Pi.single_apply] <;>
    field_simp <;> ring

theorem ratios_act (n : ℕ) : Acts n ratioA ∧ Acts n ratioB := by
  induction n with
  | zero =>
    have h {g : V → ℝ} (hc : Controlled g) : Acts 0 g := fun {f} hf =>
      ⟨contDiff_zero.mpr (hc.cont hf), fun v hv => by simp [hf.vanish hv]⟩
    exact ⟨h ratioA_control, h ratioB_control⟩
  | succ n ih =>
    obtain ⟨ha, hb⟩ := ih
    constructor
    · apply ratioA_control.step ha
      intro i f hf
      simp only [ratioA_partial]
      fin_cases i <;> simp [mul_assoc, sub_mul]
      · exact flat_zero _
      · simpa using (ha (hb hf)).mul (contDiff_const (c := (-18 : ℝ)))
      · exact ((ha hf).mul contDiff_const).sub ((ha (ha hf)).mul contDiff_const)
    · apply ratioB_control.step hb
      intro i f hf
      simp only [ratioB_partial]
      fin_cases i <;> simp [mul_assoc, sub_mul]
      · exact flat_zero _
      · exact (ha hf).sub ((hb (hb hf)).mul contDiff_const)
      · exact (hb hf).sub ((ha (hb hf)).mul contDiff_const)

theorem Flat.over_radius (hf : Flat (n+2) f) :
    Flat n (fun v => f v / radius v) := by
  have he : (fun v => f v / radius v) =
      (fun v => ratioA v * (f v / v 2 / v 2)) := by
    funext v
    by_cases hv : v 2 = 0
    · simp [hf.vanish hv, hv]
    have := (radius_pos hv).ne'
    unfold ratioA
    field_simp
  rw [he]
  exact (ratios_act n).1 hf.quot.quot

theorem Flat.mixed (hf : Flat (n+1) f) :
    Flat n (fun v => v 1 * f v / radius v) := by
  have he : (fun v => v 1 * f v / radius v) =
      (fun v => ratioB v * (f v / v 2)) := by
    funext v
    by_cases hv : v 2 = 0
    · simp [hf.vanish hv, hv]
    have := (radius_pos hv).ne'
    unfold ratioB
    field_simp
  rw [he]
  exact (ratios_act n).2 hf.quot

end LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial.Representation.Finite
