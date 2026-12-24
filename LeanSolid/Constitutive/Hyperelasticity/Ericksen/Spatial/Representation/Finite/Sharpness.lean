module

public import LeanSolid.Constitutive.Hyperelasticity.Ericksen.Spatial.Representation.Finite.Contact
import LeanSolid.Constitutive.Hyperelasticity.Theorems
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Optimality at a triple positive eigenvalue -/

@[expose] public section

noncomputable section
namespace LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial.Representation.Finite

open LeanSolid.Math LeanSolid.ContinuumMechanics
open LeanSolid.ContinuumMechanics.Hyperelasticity
open scoped ContDiff Matrix.Norms.Operator Topology
open Filter
variable {k : ℕ} {W : V → ℝ} {O : Set V}

/-- Three eigenvalues `1 + t`, `1 - t` and `1`. -/
def testRoots (t : ℝ) : V := ![1+t, 1-t, 1]

/-- Centered coefficients of `testRoots`. -/
def testPoint (t : ℝ) : V := ![1, t^2/3, 0]

theorem test_center (t : ℝ) : center (elementary (testRoots t)) = testPoint t := by
  funext i
  fin_cases i <;> simp [center, elementary, testRoots, testPoint, rivlin_diagonal_invariants] <;>
    ring

theorem test_zero : uncenter (testPoint 0) = principalInvariants (1 : Mat) := by
  have hu : Matrix.diagonal (testRoots 0) = (1 : Mat) := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [testRoots, Matrix.diagonal_apply, Matrix.one_apply]
  rw [← test_center, uncenter_center, elementary, hu]

theorem test_simple {t : ℝ} (ht : 0 < t) (hu : t < 1) :
    testRoots t ∈ positive ∧ Function.Injective (testRoots t) := by
  constructor
  · intro i
    fin_cases i <;> simp [testRoots] <;> linarith
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp [testRoots] at h ⊢ <;> linarith

theorem simple_contact (ho : IsOpen O)
    (hr : ∀ a ∈ metrics, principalInvariants a ∈ O → tripleEnergy k a = invariantEnergy W a)
    {t : ℝ} (ht : 0 < t) (hu : t < 1) (hO : uncenter (testPoint t) ∈ O) :
    ∀ᶠ v in 𝓝 (testPoint t), quarter v * (W ∘ uncenter) v = 1 * v 2 ^ k := by
  obtain ⟨hp, hd⟩ := test_simple ht hu
  obtain ⟨U, g, hU, hx, _, hg, he⟩ := elementary_local_section hp hd
  have hc : uncenter (testPoint t) ∈ U := by rw [← test_center, uncenter_center]; exact hx
  have hq : 0 < testPoint t 1 := by simp [testPoint]; positivity
  have ha := uncenter_regular.continuous.continuousAt (x := testPoint t)
  filter_upwards [ha.preimage_mem_nhds (ho.mem_nhds hO), ha.preimage_mem_nhds (hU.mem_nhds hc),
    (continuous_apply 1).continuousAt.eventually (lt_mem_nhds hq)] with v hv hv' hp'
  have hw := hr _ (Matrix.PosDef.diagonal (hg hv')) (by
    change elementary (g (uncenter v)) ∈ O
    rw [he _ hv']
    exact hv)
  change tripleEnergy k (Matrix.diagonal (g (uncenter v))) = W (elementary (g (uncenter v))) at hw
  rw [triple_diag, he _ hv', center_uncenter] at hw
  have hn := (Real.rpow_pos_of_pos (show 0 < v 1 from hp') (1/4)).ne'
  rw [quarter, Function.comp_apply, ← hw, mul_div_cancel₀ _ hn, one_mul]

theorem factorial_limit (ho : IsOpen O) (hs : principalInvariants (1 : Mat) ∈ O)
    (hd : ContDiffOn ℝ k W O)
    (hr : ∀ a ∈ metrics, principalInvariants a ∈ O → tripleEnergy k a = invariantEnergy W a) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ),
      quarter (testPoint t) * lastD^[k] (W ∘ uncenter) (testPoint t) = k.factorial := by
  have hc : Continuous testPoint := continuous_pi fun i => by
    fin_cases i <;> simp [testPoint] <;> fun_prop
  rw [← test_zero] at hs
  have he : ∀ᶠ t in 𝓝 (0 : ℝ), uncenter (testPoint t) ∈ O :=
    (uncenter_regular.continuous.comp hc).continuousAt.preimage_mem_nhds (ho.mem_nhds hs)
  filter_upwards [self_mem_nhdsWithin, he.filter_mono nhdsWithin_le_nhds,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with t ht htO hu
  have hq : 0 < testPoint t 1 := div_pos (sq_pos_of_pos ht) (by norm_num)
  have hw := (hd.contDiffAt (ho.mem_nhds htO)).comp (testPoint t)
    (uncenter_regular.contDiffAt.of_le (by simp))
  simpa only [one_mul] using contact_factorial hq hw (simple_contact ho hr ht hu htO)

theorem triple_no_local (k : ℕ) :
    ¬ LocalRep k (tripleEnergy k) (principalInvariants (1 : Mat)) := by
  rintro ⟨O,W,ho,hs,hd,hr⟩
  have he := factorial_limit ho hs hd hr
  rw [← test_zero] at hs
  have hw := (hd.contDiffAt (ho.mem_nhds hs)).comp (testPoint 0)
    (uncenter_regular.contDiffAt.of_le (by simp))
  have hc : Continuous testPoint := continuous_pi fun i => by
    fin_cases i <;> simp [testPoint] <;> fun_prop
  have ht := (quarter_cont.continuousAt.mul (last_cont hw)).comp
    (hc.continuousAt (x := 0))
  have lim : Tendsto (fun t => quarter (testPoint t) * lastD^[k] (W ∘ uncenter) (testPoint t))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hz : quarter (testPoint 0) = 0 := by norm_num [quarter, testPoint, Real.zero_rpow]
    have h := ht.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa only [Function.comp_apply, Pi.mul_apply, hz, zero_mul] using! h
  have hh : (k.factorial : ℝ) = 0 := tendsto_nhds_unique (tendsto_const_nhds.congr' (Filter.EventuallyEq.symm he)) lim
  exact (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)) hh

theorem triple_sharp (k : ℕ) (hk : 1 ≤ k) :
    ∃ E : Mat → ℝ, IsIsotropic E ∧
      ContDiff ℝ ((3 * k - 1 : ℕ) : ℕ∞ω) E ∧
      ¬ LocalRep k E (principalInvariants (1 : Mat)) := by
  exact ⟨tripleEnergy k, triple_isotropic k, triple_regular k hk, triple_no_local k⟩

end LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial.Representation.Finite
