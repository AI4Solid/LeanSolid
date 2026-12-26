module

public import LeanSolid.Constitutive.Hyperelasticity.Ericksen.Weak.Definitions
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import LeanSolid.Math.Calculus.Theorems
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
namespace LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen

open LeanSolid.Math LeanSolid.ContinuumMechanics
open LeanSolid.ContinuumMechanics.Hyperelasticity
open MeasureTheory TopologicalSpace Set Filter
open scoped ContDiff Distributions Matrix Matrix.Norms.Operator Topology Convolution Pointwise

/-- Weak balance depends only on the stress on the testing domain. -/
theorem weak_balance_congr {D : Set V} {A B : V → Mat} (he : Set.EqOn A B D) :
    IsWeakBalanceOn D A ↔ IsWeakBalanceOn D B := by
  have transfer : ∀ {S T : V → Mat}, Set.EqOn S T D →
      IsWeakBalanceOn D S → IsWeakBalanceOn D T := by
    intro S T hST hS
    obtain ⟨ho, hi, ht⟩ := hS
    refine ⟨ho, fun i j => ?_, fun v => ?_⟩
    · apply LocallyIntegrableOn.congr _ (hi i j)
      filter_upwards [ae_restrict_mem (μ := volume) ho.measurableSet] with x hx
      rw [hST hx]
    · rw [← ht v]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume) ho.measurableSet] with x hx
      rw [hST hx]
  exact ⟨transfer he, transfer he.symm⟩

private theorem test_gradient_zero {v : V → V} (hv : ContDiff ℝ 1 v) {x : V}
    (hx : x ∉ tsupport v) : deformationGradient v x = 0 := by
  rw [deformationGradient_eq_toMatrix (hv.differentiable (by norm_num) x),
    fderiv_of_notMem_tsupport ℝ hx]
  rfl

/-- Weak balance restricts to any open subdomain. -/
theorem weak_balance_mono {D U : Set V} {A : V → Mat} (hA : IsWeakBalanceOn D A)
    (ho : IsOpen U) (hs : U ⊆ D) : IsWeakBalanceOn U A := by
  obtain ⟨hd, hi, ht⟩ := hA
  refine ⟨ho, fun i j => (hi i j).mono_set hs, fun v => ?_⟩
  let w : 𝓓(⟨D, hd⟩, V) := ⟨v, v.contDiff, v.hasCompactSupport, v.tsupport_subset.trans hs⟩
  have hzero : ∀ x ∉ U, contract (A x) (deformationGradient v x) = 0 := by
    intro x hx
    rw [test_gradient_zero (v.contDiff.of_le (by simp)) (fun h => hx (v.tsupport_subset h))]
    simp [contract]
  calc
    _ = ∫ x, contract (A x) (deformationGradient v x) :=
      setIntegral_eq_integral_of_forall_compl_eq_zero hzero
    _ = ∫ x in D, contract (A x) (deformationGradient v x) :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => hzero x (fun h => hx (hs h))).symm
    _ = 0 := ht w

private theorem mollified_test {D : Set V} (ho : IsOpen D) (v : 𝓓^{1}(⟨D, ho⟩, V))
    (b : ContDiffBump (0 : V)) {K : Set V} (hk : IsCompact K) (hKD : K ⊆ D)
    (hs : Metric.closedBall (0 : V) b.rOut + tsupport v ⊆ K) :
    ∃ w : 𝓓(⟨D, ho⟩, V),
      tsupport w ⊆ K ∧
      (w : V → V) = (b.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (v : V → V)) ∧
      fderiv ℝ w =
        (b.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] fderiv ℝ v) := by
  let k := b.normed (volume : Measure V)
  let w := k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (v : V → V)
  have hwK : tsupport w ⊆ K := by
    apply closure_minimal _ hk.isClosed
    refine (support_convolution_subset (ContinuousLinearMap.lsmul ℝ ℝ)).trans ?_
    apply (Set.add_subset_add ?_ (subset_tsupport _)).trans hs
    rw [b.support_normed_eq]
    exact Metric.ball_subset_closedBall
  have hcd : ContDiff ℝ ∞ w :=
    b.hasCompactSupport_normed.contDiff_convolution_left _
      b.contDiff_normed v.continuous.locallyIntegrable
  refine ⟨⟨w, hcd, hk.of_isClosed_subset isClosed_closure hwK, hwK.trans hKD⟩,
    hwK, rfl, ?_⟩
  funext x
  exact (v.hasCompactSupport.hasFDerivAt_convolution_right _
    b.integrable_normed.locallyIntegrable v.contDiff x).fderiv

private theorem test_gradient_entry {v : V → V} {x : V} (hv : DifferentiableAt ℝ v x)
    (i j : Fin 3) :
    deformationGradient v x i j = fderiv ℝ v x (Pi.single j 1) i := by
  simp only [deformationGradient, Matrix.of_apply, partialDeriv, fderiv_apply hv]
  rfl

private theorem smooth_tests_approximate {D : Set V} (ho : IsOpen D)
    (v : 𝓓^{1}(⟨D, ho⟩, V)) :
    ∃ (K : Set V) (w : ℕ → 𝓓(⟨D, ho⟩, V)) (M : ℝ),
      IsCompact K ∧ K ⊆ D ∧ tsupport v ⊆ K ∧
      (∀ n, tsupport (w n) ⊆ K) ∧
      (∀ n x, ‖fderiv ℝ (w n) x‖ ≤ M) ∧
      ∀ x, Tendsto (fun n => fderiv ℝ (w n) x) atTop (𝓝 (fderiv ℝ v x)) := by
  obtain ⟨R, hR, hKD⟩ :=
    v.hasCompactSupport.isCompact.exists_cthickening_subset_open ho v.tsupport_subset
  let K := Metric.cthickening R (tsupport v)
  have hk : IsCompact K := v.hasCompactSupport.isCompact.cthickening
  let r (n : ℕ) := R * (1 / ((n : ℝ) + 1))
  have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  have hrR (n : ℕ) : r n ≤ R := by
    dsimp [r]
    simpa using mul_le_mul_of_nonneg_left
      (div_le_one (by positivity : 0 < (n : ℝ) + 1) |>.2 (by linarith [Nat.cast_nonneg (α := ℝ) n] : 1 ≤ (n : ℝ) + 1)) hR.le
  let b (n : ℕ) : ContDiffBump (0 : V) :=
    ⟨r n / 2, r n, half_pos (hr n), half_lt_self (hr n)⟩
  have hsum (n : ℕ) : Metric.closedBall (0 : V) (b n).rOut + tsupport v ⊆ K := by
    rintro x ⟨y, hy, z, hz, rfl⟩
    apply Metric.closedBall_subset_cthickening hz R
    simpa [Metric.mem_closedBall, dist_add_right] using
      (Metric.mem_closedBall.mp hy).trans (hrR n)
  choose w hwK _ hderiv using fun n => mollified_test ho v (b n) hk hKD (hsum n)
  have hcd : Continuous (fderiv ℝ v) :=
    v.contDiff.continuous_fderiv (by simp)
  have hcs : HasCompactSupport (fderiv ℝ v) :=
    v.hasCompactSupport.isCompact.of_isClosed_subset isClosed_closure (tsupport_fderiv_subset ℝ)
  obtain ⟨C, hC⟩ := hcd.bounded_above_of_compact_support hcs
  have hb (n : ℕ) (x : V) : ‖fderiv ℝ (w n) x‖ ≤ 3 * C := by
    rw [hderiv n]
    have hdist := (b n).dist_normed_convolution_le (μ := volume) (x₀ := x)
      hcd.aestronglyMeasurable (ε := 2 * C) fun y _ => by
        calc
          dist (fderiv ℝ v y) (fderiv ℝ v x) ≤ ‖fderiv ℝ v y‖ + ‖fderiv ℝ v x‖ :=
            dist_le_norm_add_norm _ _
          _ ≤ 2 * C := by linarith [hC x, hC y]
    have h := norm_le_insert'
      (((b n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] fderiv ℝ v) x)
      (fderiv ℝ v x)
    rw [← dist_eq_norm] at h
    linarith [h, hdist, hC x]
  refine ⟨K, w, 3 * C, hk, hKD, Metric.self_subset_cthickening _, hwK, hb, fun x => ?_⟩
  simp only [hderiv]
  exact ContDiffBump.convolution_tendsto_right_of_continuous (μ := volume)
    (by simpa [b, r] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul R) hcd x

private theorem test_mul_derivatives {D : Opens V} {p : V → ℝ}
    (hp : LocallyIntegrableOn p D volume) (v : 𝓓^{1}(D, ℝ)) (j : Fin 3) :
    Integrable (fun x => p x * partialDeriv v j x) volume := by
  let w : 𝓓^{0}(D, ℝ) :=
    ⟨partialDeriv v j, ?_, ?_, ?_⟩
  · change Integrable (fun x => p x * w x) volume
    simpa only [mul_comm, smul_eq_mul] using w.integrable_smul hp
  · exact ContDiff.of_le
      ((v.contDiff.fderiv_right (m := 0) (by simp)).clm_apply contDiff_const) le_rfl
  · exact v.hasCompactSupport.mono' <|
      (subset_tsupport _).trans <|
        (tsupport_comp_subset (g := fun L : V →L[ℝ] ℝ => L (Pi.single j 1)) rfl _).trans
          (tsupport_fderiv_subset ℝ)
  · exact (tsupport_comp_subset (g := fun L : V →L[ℝ] ℝ => L (Pi.single j 1)) rfl _).trans
      ((tsupport_fderiv_subset ℝ).trans v.tsupport_subset)

private theorem integral_mul_partial_test {D : Opens V} {p : V → ℝ}
    (hp : ContDiffOn ℝ 1 p D) (v : 𝓓^{1}(D, ℝ)) (j : Fin 3) :
    (∫ x, p x * partialDeriv v j x) = -(∫ x, partialDeriv p j x * v x) := by
  have hp' : ContinuousOn (partialDeriv p j) D := by
    intro x hx
    exact (((hp.contDiffAt (D.isOpen.mem_nhds hx)).fderiv_right (m := 0) (by simp)).clm_apply
      contDiffAt_const).continuousAt.continuousWithinAt
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (v := Pi.single j 1)
    (by simpa only [partialDeriv, mul_comm, smul_eq_mul] using
      v.integrable_smul (hp'.locallyIntegrableOn D.isOpen.measurableSet))
    (test_mul_derivatives (hp.continuousOn.locallyIntegrableOn D.isOpen.measurableSet) v j)
    (by simpa [mul_comm, smul_eq_mul] using
      v.integrable_smul (hp.continuousOn.locallyIntegrableOn D.isOpen.measurableSet))
    (fun x hx => ((hp.contDiffAt (D.isOpen.mem_nhds (v.tsupport_subset hx))).differentiableAt
      (by simp))) (fun x _ => v.contDiff.differentiable (by simp) x)

private theorem integrable_test_contract {D : Opens V} {A : V → Mat}
    (hA : ∀ i j, LocallyIntegrableOn (fun x => A x i j) D volume) (v : 𝓓^{1}(D, V)) :
    Integrable (fun x => contract (A x) (deformationGradient v x)) volume := by
  unfold contract
  refine integrable_finsetSum Finset.univ fun i _ =>
    integrable_finsetSum Finset.univ fun j _ => ?_
  let vi : 𝓓^{1}(D, ℝ) := ⟨fun x => v x i, contDiff_pi.mp v.contDiff i,
    v.hasCompactSupport.mono' ((subset_tsupport _).trans (tsupport_comp_subset (g := fun z : V => z i)
      rfl v)), (tsupport_comp_subset (g := fun z : V => z i) rfl v).trans v.tsupport_subset⟩
  exact test_mul_derivatives (hA i j) vi j

/-- With locally integrable stress, continuously differentiable tests give the same balance. -/
theorem weak_balance_iff_c1_tests {D : Set V} {A : V → Mat} (ho : IsOpen D)
    (hA : (∀ i j, LocallyIntegrableOn (fun x => A x i j) D volume)) :
    IsWeakBalanceOn D A ↔
      ∀ v : 𝓓^{1}(⟨D, ho⟩, V), ∫ x in D, contract (A x) (deformationGradient v x) = 0 := by
  constructor
  · rintro ⟨_, _, ht⟩ v
    obtain ⟨K, w, M, hk, hKD, hvK, hwK, hb, hlim⟩ := smooth_tests_approximate ho v
    let μ := (volume : Measure V).restrict K
    let p (z : V → V) (x : V) := contract (A x) (deformationGradient z x)
    have hrestrict (z : 𝓓^{1}(⟨D, ho⟩, V)) (hz : tsupport z ⊆ K) :
        (∫ x in D, p z x) = ∫ x in K, p z x := by
      have hzero : ∀ x ∉ K, p z x = 0 := by
        intro x hx
        unfold p
        rw [test_gradient_zero z.contDiff (fun h => hx (hz h))]
        simp [contract]
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzero,
        setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => hzero x (fun h => hx (hKD h)))]
    have wi (n : ℕ) : Integrable (p (w n)) μ := by
      let z : 𝓓^{1}(⟨D, ho⟩, V) :=
        ⟨w n, (w n).contDiff.of_le (by simp), (w n).hasCompactSupport, (w n).tsupport_subset⟩
      exact (integrable_test_contract hA z).mono_measure Measure.restrict_le_self
    let bound (x : V) := ∑ i : Fin 3, ∑ j : Fin 3, ‖A x i j‖ * M
    have hbint : Integrable bound μ := by
      exact integrable_finsetSum Finset.univ (fun i _ => integrable_finsetSum Finset.univ (fun j _ =>
        ((hA i j).integrableOn_compact_subset hKD hk).norm.mul_const M))
    have hdom (n : ℕ) (x : V) : ‖p (w n) x‖ ≤ bound x := by
      unfold p bound contract
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_))
      rw [norm_mul, test_gradient_entry ((w n).contDiff.differentiable (by simp) x)]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      refine (norm_le_pi_norm _ i).trans ?_
      simpa only [Pi.norm_single, norm_one, mul_one] using
        ((fderiv ℝ (w n) x).le_opNorm (Pi.single j 1)).trans (by
          simpa only [Pi.norm_single, norm_one, mul_one] using hb n x)
    have hconv (x : V) : Tendsto (fun n => p (w n) x) atTop (𝓝 (p v x)) := by
      unfold p contract
      refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
      simp only [test_gradient_entry ((w _).contDiff.differentiable (by simp) x),
        test_gradient_entry (v.contDiff.differentiable (by simp) x)]
      apply Tendsto.const_mul
      exact ((continuous_apply i).tendsto _).comp
        (((ContinuousLinearMap.apply ℝ V (Pi.single j 1 : V)).continuous.tendsto _).comp (hlim x))
    have hh := tendsto_integral_of_dominated_convergence bound (fun n => (wi n).aestronglyMeasurable)
      hbint (fun n => Eventually.of_forall (hdom n)) (Eventually.of_forall hconv)
    have hwzero (n : ℕ) : (∫ x, p (w n) x ∂μ) = 0 := by
      let z : 𝓓^{1}(⟨D, ho⟩, V) :=
        ⟨w n, (w n).contDiff.of_le (by simp), (w n).hasCompactSupport, (w n).tsupport_subset⟩
      calc
        _ = ∫ x in D, p z x := (hrestrict z (hwK n)).symm
        _ = 0 := ht (w n)
    rw [show (fun n => ∫ x, p (w n) x ∂μ) = fun _ => (0 : ℝ) from funext hwzero] at hh
    rw [hrestrict v hvK]
    exact tendsto_nhds_unique hh tendsto_const_nhds
  · intro h
    exact ⟨ho, hA, fun v => h ⟨v, v.contDiff.of_le (by simp), v.hasCompactSupport, v.tsupport_subset⟩⟩

private theorem integral_contract_eq_neg_divergence {D : Opens V} {A : V → Mat}
    (hA : ∀ i j, ContDiffOn ℝ 1 (fun x => A x i j) D) (v : 𝓓^{1}(D, V)) :
    (∫ x, contract (A x) (deformationGradient v x)) =
      -(∫ x, tensorDivergence A x ⬝ᵥ v x) := by
  let vi (i : Fin 3) : 𝓓^{1}(D, ℝ) := ⟨fun x => v x i, contDiff_pi.mp v.contDiff i,
    v.hasCompactSupport.mono' ((subset_tsupport _).trans (tsupport_comp_subset (g := fun z : V => z i)
      rfl v)), (tsupport_comp_subset (g := fun z : V => z i) rfl v).trans v.tsupport_subset⟩
  let F (i j : Fin 3) (x : V) := A x i j * partialDeriv (vi i) j x
  let G (i j : Fin 3) (x : V) := partialDeriv (fun y => A y i j) j x * vi i x
  have hF (i j : Fin 3) : Integrable (F i j) volume :=
    test_mul_derivatives ((hA i j).continuousOn.locallyIntegrableOn D.isOpen.measurableSet) (vi i) j
  have hG (i j : Fin 3) : Integrable (G i j) volume := by
    have hc : ContinuousOn (partialDeriv (fun y => A y i j) j) D := by
      intro x hx
      exact ((((hA i j).contDiffAt (D.isOpen.mem_nhds hx)).fderiv_right (m := 0) (by simp)).clm_apply
        contDiffAt_const).continuousAt.continuousWithinAt
    simpa only [mul_comm, smul_eq_mul, G] using
      (vi i).integrable_smul (hc.locallyIntegrableOn D.isOpen.measurableSet)
  change (∫ x, ∑ i, ∑ j, F i j x) = -(∫ x, (∑ i, (∑ j,
    partialDeriv (fun y => A y i j) j x) * v x i))
  simp only [Finset.sum_mul]
  change (∫ x, ∑ i, ∑ j, F i j x) = -(∫ x, ∑ i, ∑ j, G i j x)
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hF i j),
    integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hG i j), ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => hF i j), integral_finsetSum _ (fun j _ => hG i j),
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => integral_mul_partial_test (hA i j) (vi i) j

/-- The distributional and pointwise force equations agree for C¹ stresses. -/
theorem weak_balance_iff_reference_equilibrium {D : Set V} {A : V → Mat}
    (ho : IsOpen D) (hA : ContDiffOn ℝ 1 A D) :
    IsWeakBalanceOn D A ↔ IsReferenceEquilibriumOn D A 0 := by
  have hentry (i j : Fin 3) : ContDiffOn ℝ 1 (fun x => A x i j) D :=
    (Spatial.Reconstruction.entry i j).contDiff.comp_contDiffOn hA
  have hi (i j : Fin 3) : LocallyIntegrableOn (fun x => A x i j) D volume :=
    (hentry i j).continuousOn.locallyIntegrableOn ho.measurableSet
  have heq (v : 𝓓^{1}(⟨D, ho⟩, V)) :
      (∫ x in D, contract (A x) (deformationGradient v x)) =
        -(∫ x, tensorDivergence A x ⬝ᵥ v x) := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    · exact integral_contract_eq_neg_divergence hentry v
    · intro x hx
      rw [test_gradient_zero v.contDiff (fun h => hx (v.tsupport_subset h))]
      simp [contract]
  constructor
  · rintro ⟨_, _, hweak⟩
    refine ⟨ho, fun i j => (hentry i j).differentiableOn (by simp), fun x hx => ?_⟩
    replace hweak : ∀ v : 𝓓^{1}(⟨D, ho⟩, V),
        (∫ x in D, contract (A x) (deformationGradient v x)) = 0 :=
      (weak_balance_iff_c1_tests ho hi).mp ⟨ho, hi, hweak⟩
    have hd (i : Fin 3) : ContinuousOn (fun y => tensorDivergence A y i) D := by
      intro y hy
      have hj (j : Fin 3) : ContDiffAt ℝ 0 (partialDeriv (fun z => A z i j) j) y :=
        (((hentry i j).contDiffAt (ho.mem_nhds hy)).fderiv_right (m := 0)
          (by simp)).clm_apply contDiffAt_const
      exact (ContDiffAt.sum (s := Finset.univ) (fun j _ => hj j)).continuousAt.continuousWithinAt
    have hz (i : Fin 3) : ∀ᵐ y ∂(volume : Measure V), y ∈ D → tensorDivergence A y i = 0 := by
      apply ho.ae_eq_zero_of_integral_contDiff_smul_eq_zero
        ((hd i).locallyIntegrableOn (μ := volume) ho.measurableSet)
      intro g hg hgc hgs
      let v : V → V := fun y => Pi.single i (g y)
      have hv : tsupport v ⊆ tsupport g := tsupport_comp_subset (by simp) g
      let φ : 𝓓^{1}(⟨D, ho⟩, V) :=
        ⟨v, contDiff_pi.mpr fun j => by
          by_cases h : i = j
          · subst j
            simpa [v] using hg.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
          · simpa [v, Pi.single_eq_of_ne (Ne.symm h)] using (contDiff_const (c := (0 : ℝ))),
          hgc.isCompact.of_isClosed_subset isClosed_closure hv, hv.trans hgs⟩
      have hs (y : V) : tensorDivergence A y ⬝ᵥ φ y = g y • tensorDivergence A y i := by
        change tensorDivergence A y ⬝ᵥ Pi.single i (g y) = g y • tensorDivergence A y i
        rw [dotProduct_single]
        simp [mul_comm]
      simpa only [hs, neg_eq_zero] using (heq φ).symm.trans (hweak φ)
    have hb (i : Fin 3) : EqOn (fun y => tensorDivergence A y i) 0 D :=
      Measure.eqOn_open_of_ae_eq (ae_restrict_iff' ho.measurableSet |>.2 (hz i))
        ho (hd i) continuousOn_const
    simpa using (funext fun i => hb i hx : tensorDivergence A x = 0)
  · rintro ⟨_, _, hd⟩
    refine (weak_balance_iff_c1_tests ho hi).mpr fun v => ?_
    rw [heq v, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := D)]
    · refine neg_eq_zero.mpr (setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_)
      simp [show tensorDivergence A x = 0 by simpa using hd x hx]
    · intro x hx
      rw [v.zero_on_compl (show x ∈ Dᶜ from hx)]
      simp

/-- A stress that is constant on the domain is weakly balanced. -/
theorem weak_balance_of_constant_on {D : Set V} {A : V → Mat}
    (ho : IsOpen D) {B : Mat} (he : ∀ x ∈ D, A x = B) :
    IsWeakBalanceOn D A :=
  (weak_balance_congr (B := fun _ => B) he).mpr
    ((weak_balance_iff_reference_equilibrium ho contDiffOn_const).mpr
      (constant_referenceEquilibrium ho B))

private theorem weak_pairing_add {D : Opens V} {A : V → Mat}
    (hA : ∀ i j, LocallyIntegrableOn (fun x => A x i j) D volume)
    (u v : 𝓓(D, V)) :
    (∫ x in (D : Set V), contract (A x) (deformationGradient (u + v : 𝓓(D, V)) x)) =
      (∫ x in (D : Set V), contract (A x) (deformationGradient u x)) +
      (∫ x in (D : Set V), contract (A x) (deformationGradient v x)) := by
  have hi (w : 𝓓(D, V)) :
      Integrable (fun x => contract (A x) (deformationGradient w x)) (volume.restrict D) := by
    let z : 𝓓^{1}(D, V) := ⟨w, w.contDiff.of_le (by simp), w.hasCompactSupport, w.tsupport_subset⟩
    exact (integrable_test_contract hA z).mono_measure Measure.restrict_le_self
  have he (x : V) : deformationGradient (u + v : 𝓓(D, V)) x =
      deformationGradient u x + deformationGradient v x := by
    have hu := u.contDiff.differentiable (by simp) x
    have hv := v.contDiff.differentiable (by simp) x
    change deformationGradient ((u : V → V) + (v : V → V)) x = _
    rw [deformationGradient_eq_toMatrix (hu.add hv), deformationGradient_eq_toMatrix hu,
      deformationGradient_eq_toMatrix hv, fderiv_add hu hv]
    rfl
  simp_rw [he, contract_add_right]
  exact integral_add (hi u) (hi v)

set_option maxHeartbeats 600000 in
/-- Distributional force balance is local in the open testing domain. -/
theorem weak_balance_of_open_cover {D : Set V} {A : V → Mat} (ho : IsOpen D)
    (hA : (∀ i j, LocallyIntegrableOn (fun x => A x i j) D volume))
    (hl : ∀ x ∈ D, ∃ U : Set V, U ⊆ D ∧ x ∈ U ∧ IsWeakBalanceOn U A) :
    IsWeakBalanceOn D A := by
  classical
  refine ⟨ho, hA, fun v => ?_⟩
  let K := tsupport v
  have hK : IsCompact K := v.hasCompactSupport.isCompact
  choose U hUD hxU hbal using fun x : K => hl x (v.tsupport_subset x.2)
  have hU (x : K) : IsOpen (U x) := (hbal x).choose
  have hnbh (x : K) : ∃ r > 0, Metric.closedBall (x : V) r ⊆ U x :=
    Metric.nhds_basis_closedBall.mem_iff.mp ((hU x).mem_nhds (hxU x))
  choose r hr hrU using hnbh
  let b (x : K) : ContDiffBump (x : V) :=
    ⟨r x / 2, r x, half_pos (hr x), half_lt_self (hr x)⟩
  let B (x : K) := Metric.ball (x : V) (b x).rIn
  have hcover : K ⊆ ⋃ x : K, B x := fun x hx =>
    mem_iUnion.2 ⟨⟨x, hx⟩, Metric.mem_ball_self (b ⟨x, hx⟩).rIn_pos⟩
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover B (fun _ => Metric.isOpen_ball) hcover
  let L (w : 𝓓(⟨D, ho⟩, V)) := ∫ x in D, contract (A x) (deformationGradient w x)
  have hstep (t : Finset K) (w : 𝓓(⟨D, ho⟩, V))
      (hw : ∀ x ∈ Function.support w, ∃ i ∈ t, x ∈ B i) : L w = 0 := by
    induction t using Finset.induction_on generalizing w with
    | empty =>
      have hz : (w : V → V) = 0 := by
        funext x
        by_contra h
        simpa using hw x (show x ∈ Function.support w from h)
      simp [L, hz, deformationGradient, partial_const, contract]
    | insert i t hi ih =>
      let u : 𝓓(⟨D, ho⟩, V) := ⟨fun x => b i x • w x, (b i).contDiff.smul w.contDiff,
        w.hasCompactSupport.smul_left (f := (b i : V → ℝ)),
        (tsupport_smul_subset_right (b i) w).trans w.tsupport_subset⟩
      let z : 𝓓(⟨D, ho⟩, V) := ⟨fun x => (1 - b i x) • w x,
        (contDiff_const.sub (b i).contDiff).smul w.contDiff,
        w.hasCompactSupport.smul_left (f := fun x => 1 - b i x),
        (tsupport_smul_subset_right (fun x => 1 - b i x) w).trans w.tsupport_subset⟩
      have huz : w = u + z := by
        apply TestFunction.ext
        intro x
        change w x = b i x • w x + (1 - b i x) • w x
        rw [← add_smul, show b i x + (1 - b i x) = 1 by ring, one_smul]
      obtain ⟨hui, _, hb⟩ := hbal i
      have hsu : tsupport u ⊆ U i := by
        have ht : tsupport u ⊆ tsupport (b i) := tsupport_smul_subset_left (b i) w
        rw [(b i).tsupport_eq] at ht
        exact ht.trans (hrU i)
      let u' : 𝓓(⟨U i, hui⟩, V) := ⟨u, u.contDiff, u.hasCompactSupport, hsu⟩
      have hu0 : L u = 0 := by
        change (∫ x in D, contract (A x) (deformationGradient u x)) = 0
        have hz : ∀ x ∉ U i, contract (A x) (deformationGradient u x) = 0 := by
          intro x hx
          rw [test_gradient_zero (u.contDiff.of_le (by simp)) (fun h => hx (hsu h))]
          simp [contract]
        calc
          _ = ∫ x, contract (A x) (deformationGradient u x) :=
            setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => hz x (fun h => hx (hUD i h))
          _ = ∫ x in U i, contract (A x) (deformationGradient u x) :=
            (setIntegral_eq_integral_of_forall_compl_eq_zero hz).symm
          _ = 0 := hb u'
      have hz0 : L z = 0 := by
        apply ih
        intro x hx
        have hz' : (1 - b i x) • w x ≠ 0 := hx
        obtain ⟨j, hj, hxj⟩ := hw x (fun h => hz' (by rw [h]; simp))
        have hj' : j ≠ i := by
          rintro rfl
          have hOne := (b j).one_of_mem_closedBall (Metric.ball_subset_closedBall hxj)
          exact hz' (by simp [hOne])
        exact ⟨j, (Finset.mem_insert.mp hj).resolve_left hj', hxj⟩
      have ha : L (u + z) = L u + L z := weak_pairing_add hA u z
      rw [huz, ha, hu0, hz0, add_zero]
  apply hstep s v
  intro x hx
  have h := hs (subset_tsupport _ hx)
  obtain ⟨i, hi⟩ := mem_iUnion.mp h
  obtain ⟨his, hib⟩ := mem_iUnion.mp hi
  exact ⟨i, his, hib⟩

/-- Integration by parts on the testing domain for a scalar C¹ field. -/
theorem integral_mul_partial_test_on {D : Opens V} {p : V → ℝ}
    (hp : ContDiffOn ℝ 1 p D) (v : 𝓓^{1}(D, ℝ)) (j : Fin 3) :
    (∫ x in (D : Set V), p x * partialDeriv v j x) =
      -(∫ x in (D : Set V), partialDeriv p j x * v x) := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun x hx => ?_), setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => ?_)]
  · exact integral_mul_partial_test hp v j
  · simp only [v.zero_on_compl hx, Pi.zero_apply, mul_zero]
  · have hz := fderiv_of_notMem_tsupport ℝ (f := (v : V → ℝ)) (fun h => hx (v.tsupport_subset h))
    simp [partialDeriv, hz]

end LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen
end
