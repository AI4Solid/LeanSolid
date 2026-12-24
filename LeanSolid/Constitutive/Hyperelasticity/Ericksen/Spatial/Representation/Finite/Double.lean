module

public import LeanSolid.Constitutive.Hyperelasticity.Ericksen.Spatial.Representation.Finite.Gram
public import LeanSolid.Constitutive.Hyperelasticity.Ericksen.Spatial.Representation.Finite.Local
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Optimality of the uniform order off the scalar axis -/

@[expose] public section

noncomputable section
namespace LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial.Representation.Finite

open LeanSolid.Math LeanSolid.ContinuumMechanics
open LeanSolid.ContinuumMechanics.Hyperelasticity
open scoped ContDiff Matrix.Norms.Operator Topology
open Filter

theorem no_power {k : ℕ} {p : ℝ} {g : ℝ → ℝ} (hg : ContDiffAt ℝ k g 0)
    (hl : (k : ℝ) - 1 < p) (hu : p < k)
    (he : g =ᶠ[𝓝[>] 0] fun x => x ^ p) : False := by
  induction k generalizing g p with
  | zero =>
    rw [Nat.cast_zero] at hu
    have ht : Tendsto g (𝓝[>] 0) atTop := (tendsto_rpow_neg_nhdsGT_zero hu).congr' he.symm
    have hc := hg.continuousAt.continuousWithinAt (s := Set.Ioi 0)
    obtain ⟨x, hx, hy⟩ := ((ht.eventually (eventually_gt_atTop (g 0 + 1))).and
      (hc.eventually (gt_mem_nhds (show g 0 < g 0 + 1 by linarith)))).exists
    exact lt_asymm hx hy
  | succ n ih =>
    push_cast at hl hu
    have hp : p ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hd : ContDiffAt ℝ n (deriv g) 0 :=
      (hg.fderiv_right (m := (n : ℕ∞ω)) (by simp)).clm_apply (contDiffAt_const (c := (1 : ℝ)))
    refine ih (hd.div_const p) (p := p-1) (by linarith) (by linarith) ?_
    filter_upwards [eventually_eventually_nhdsWithin.mpr he, self_mem_nhdsWithin]
      with x hx hx'
    rw [nhdsWithin_eq_nhds.mpr (isOpen_Ioi.mem_nhds hx')] at hx
    change deriv g x / p = _
    rw [Filter.EventuallyEq.deriv_eq hx,
      (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hx'))).deriv, mul_div_cancel_left₀ _ hp]

/-- A line of invariant triples through a double eigenvalue, parameterized by h. -/
def splitLine (h : ℝ) : V := ![4, 5-h, 2-2*h]

theorem elementary_split (t : ℝ) :
    elementary ![1+t, 1-t, 2] = splitLine (t^2) := by
  funext i
  fin_cases i <;> simp [elementary, rivlin_diagonal_invariants, splitLine] <;> ring

theorem split_values {p : ℝ} {W : V → ℝ} {O : Set V}
    (ho : IsOpen O) (hs : elementary ![1,1,2] ∈ O)
    (h : ∀ a ∈ metrics, principalInvariants a ∈ O → gapPower p a = invariantEnergy W a) :
    (fun x => W (splitLine x) / (4 * (1-x)^2) ^ p) =ᶠ[𝓝[>] 0] fun x => x ^ p := by
  have hc : Continuous splitLine := continuous_pi fun i => by
    fin_cases i <;> simp [splitLine] <;> fun_prop
  have h0 : splitLine 0 ∈ O := by
    have he : elementary ![1,1,2] = splitLine 0 := by simpa using elementary_split 0
    rwa [← he]
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (hc.continuousAt.preimage_mem_nhds (ho.mem_nhds h0)),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with x hx hxO hx1
  change 0 < x at hx
  change x < 1 at hx1
  have ht : Real.sqrt x < 1 := (Real.sqrt_lt' (by norm_num)).mpr (by linarith)
  have hv : ![1+Real.sqrt x, 1-Real.sqrt x, 2] ∈ positive := by
    intro i
    fin_cases i <;> simp <;> linarith [Real.sqrt_nonneg x]
  have he := elementary_split (Real.sqrt x)
  rw [Real.sq_sqrt hx.le] at he
  have hw := h _ (Matrix.PosDef.diagonal hv) (by
    change elementary ![1+Real.sqrt x,1-Real.sqrt x,2] ∈ O
    rw [he]
    exact hxO)
  change gapPower p (Matrix.diagonal ![1+Real.sqrt x,1-Real.sqrt x,2]) =
    W (elementary ![1+Real.sqrt x,1-Real.sqrt x,2]) at hw
  rw [he, gapPower, area_split, Real.sq_sqrt hx.le] at hw
  have hpos : 0 < 4 * (1-x)^2 := by have := sub_pos.mpr hx1; positivity
  rw [← hw, show 4*x*(1-x)^2 = x*(4*(1-x)^2) by ring, Real.mul_rpow hx.le hpos.le,
    mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hpos _).ne']

theorem double_sharp (k : ℕ) (hk : 1 ≤ k) :
    ∃ E : Mat → ℝ, IsIsotropic E ∧
      ContDiff ℝ ((2 * k - 1 : ℕ) : ℕ∞ω) E ∧
      ¬ LocalRep k E (elementary ![1, 1, 2]) := by
  let p : ℝ := k - 1/4
  refine ⟨gapPower p, gap_isotropic _, gap_regular k hk, ?_⟩
  rintro ⟨O, W, ho, hs, hd, h⟩
  have hl : ContDiff ℝ k splitLine := contDiff_pi.mpr fun i => by
    fin_cases i <;> simp [splitLine] <;> fun_prop
  have h0 : splitLine 0 ∈ O := by
    have he : elementary ![1,1,2] = splitLine 0 := by simpa using elementary_split 0
    rwa [← he]
  have hc : ContDiffAt ℝ k (fun x : ℝ => (4*(1-x)^2) ^ p) 0 :=
    (show ContDiffAt ℝ k (fun x : ℝ => 4*(1-x)^2) 0 by fun_prop).rpow_const_of_ne (by norm_num)
  exact no_power (((hd.contDiffAt (ho.mem_nhds h0)).comp _ hl.contDiffAt).div hc
    (Real.rpow_pos_of_pos (by norm_num) _).ne') (by unfold p; linarith)
    (by unfold p; linarith) (split_values ho hs h)

end LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial.Representation.Finite
