module

public import LeanSolid.Constitutive.Hyperelasticity.Ericksen.Sobolev.Reference
public import Mathlib.Analysis.Calculus.Rademacher

/-! Lipschitz test fields and the identification of their weak derivatives. -/

@[expose] public section

noncomputable section
namespace LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen

open LeanSolid.Math LeanSolid.ContinuumMechanics
open MeasureTheory TopologicalSpace Set Filter
open scoped ContDiff Convolution Distributions Matrix Matrix.Norms.Operator NNReal Topology

/-- The classical almost-everywhere gradient of a Lipschitz placement is its weak gradient. -/
theorem hasSobolevGradientOn_of_lipschitzOnWith {D : Set V} {χ : V → V} {L : ℝ≥0}
    (ho : IsOpen D) (hχ : LipschitzOnWith L χ D) :
    HasSobolevGradientOn D χ (deformationGradient χ) := by
  obtain ⟨f, hf, hef⟩ := hχ.extend_pi
  have hd (x : V) (hx : x ∈ D) : deformationGradient χ x = deformationGradient f x :=
    Spatial.gradient_congr (eventually_of_mem (ho.mem_nhds hx) fun _ hx => hef hx)
  refine ⟨ho, fun i => ?_⟩
  have hfi : LipschitzWith L (fun x => f x i) := by
    exact LipschitzWith.of_dist_le_mul fun x y =>
      (dist_le_pi_dist _ _ i).trans (hf.dist_le_mul x y)
  let line (j : Fin 3) (x : V) := lineDeriv ℝ (fun y => f y i) x (Pi.single j 1)
  have he (j : Fin 3) : line j =ᵐ[volume.restrict D] (fun x => deformationGradient χ x i j) := by
    filter_upwards [ae_restrict_mem (μ := volume) ho.measurableSet,
      ae_restrict_of_ae (s := D) (hfi.ae_differentiableAt (μ := volume))] with x hx hdx
    rw [hd x hx]
    simp only [line, deformationGradient, Matrix.of_apply, partialDeriv, hdx.lineDeriv_eq_fderiv]
  have hu : ContinuousOn (fun x => χ x i) D :=
    (continuous_apply i).comp_continuousOn hχ.continuousOn
  refine ⟨ho, hu.locallyIntegrableOn ho.measurableSet, fun j =>
    LocallyIntegrableOn.congr (he j)
      ((hfi.locallyIntegrable_lineDeriv (Pi.single j 1) (μ := volume)).locallyIntegrableOn D), ?_⟩
  intro j v
  obtain ⟨C, hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport v.hasCompactSupport v.contDiff (by simp)
  let a : V := Pi.single j 1
  have h := hfi.integral_lineDeriv_mul_eq (μ := volume) hC v.hasCompactSupport a
  have hder (x : V) : lineDeriv ℝ (v : V → ℝ) x (-a) * f x i = -(f x i * partialDeriv v j x) := by
    rw [(v.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv, map_neg]
    unfold partialDeriv a
    ring
  simp_rw [hder, integral_neg] at h
  change (∫ x, line j x * v x) = -(∫ x, f x i * partialDeriv v j x) at h
  have hleft : (∫ x in D, line j x * v x) = ∫ x, line j x * v x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      simp only [v.zero_on_compl hx, Pi.zero_apply, mul_zero]
  have hright : (∫ x in D, f x i * partialDeriv v j x) = ∫ x, f x i * partialDeriv v j x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      have h := fderiv_of_notMem_tsupport ℝ (f := (v : V → ℝ)) (fun hs => hx (v.tsupport_subset hs))
      simp [partialDeriv, h]
  have hleft' : (∫ x in D, line j x * v x) =
      ∫ x in D, deformationGradient χ x i j * v x :=
    integral_congr_ae ((he j).mono fun x h => congrArg (· * v x) h)
  have hright' : (∫ x in D, f x i * partialDeriv v j x) =
      ∫ x in D, χ x i * partialDeriv v j x := by
    apply setIntegral_congr_fun ho.measurableSet
    intro x hx
    simp only [hef hx]
  rw [← hleft, ← hright, hleft', hright'] at h
  linarith [h]

theorem gradient_zero_off_support {v : V → V} {x : V} (hx : x ∉ tsupport v) :
    deformationGradient v x = 0 := by
  ext i j
  have hs : tsupport (fun y => v y i) ⊆ tsupport v :=
    tsupport_comp_subset (g := fun w : V => w i) rfl v
  have hd := fderiv_of_notMem_tsupport ℝ (f := fun y => v y i) (fun h => hx (hs h))
  simp [deformationGradient, partialDeriv, hd]

private theorem lipschitz_tests_approximate {D : Set V} (ho : IsOpen D) {v : V → V} {C : ℝ≥0}
    (hl : LipschitzWith C v) (hvc : HasCompactSupport v) (hv : tsupport v ⊆ D) :
    ∃ (K : Set V) (w : ℕ → 𝓓(⟨D, ho⟩, V)),
      IsCompact K ∧ K ⊆ D ∧ tsupport v ⊆ K ∧
      (∀ n, tsupport (w n) ⊆ K) ∧ (∀ n x i j, ‖deformationGradient (w n) x i j‖ ≤ C) ∧
      ∀ᵐ x ∂(volume : Measure V), ∀ i j,
        Tendsto (fun n => deformationGradient (w n) x i j) atTop (𝓝 (deformationGradient v x i j)) := by
  obtain ⟨R, hR, hKD⟩ := hvc.isCompact.exists_cthickening_subset_open ho hv
  let K := Metric.cthickening R (tsupport v)
  have hK : IsCompact K := hvc.isCompact.cthickening
  let b := shrinkingBump R hR
  let k (n : ℕ) := (b n).normed (volume : Measure V)
  let W (n : ℕ) := (k n ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] v : V → V)
  have hwc (n : ℕ) : ContDiff ℝ ∞ (W n) :=
    (b n).hasCompactSupport_normed.contDiff_convolution_left _ (b n).contDiff_normed hl.continuous.locallyIntegrable
  have hw (n : ℕ) : tsupport (W n) ⊆ K := by
    refine closure_minimal ((support_convolution_subset (ContinuousLinearMap.lsmul ℝ ℝ)).trans ?_) hK.isClosed
    rw [(b n).support_normed_eq]
    rintro y ⟨a, ha, z, hz, rfl⟩
    apply Metric.closedBall_subset_cthickening (subset_tsupport _ hz) R
    simpa [Metric.mem_closedBall, dist_add_right] using
      (Metric.mem_ball.mp ha).le.trans (shrinkingBump_rOut_le R hR n)
  let w (n : ℕ) : 𝓓(⟨D, ho⟩, V) :=
    ⟨W n, hwc n, hK.of_isClosed_subset isClosed_closure (hw n), (hw n).trans hKD⟩
  have hvg := hasSobolevGradientOn_of_lipschitzOnWith isOpen_univ hl.lipschitzOnWith
  have hentry (n : ℕ) (x : V) (i j : Fin 3) :
      deformationGradient (w n) x i j =
        (k n ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] fun y => deformationGradient v y i j) x := by
    have hwi : (fun y => w n y i) = (k n ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] fun y => v y i) := by
      funext y
      have hks : HasCompactSupport (k n) := (b n).hasCompactSupport_normed
      have hkc : Continuous (k n) := (b n).continuous_normed
      have hi := hks.convolutionExists_left (μ := volume)
        (ContinuousLinearMap.lsmul ℝ ℝ) hkc hl.continuous.locallyIntegrable y
      change ((W n) y) i = _
      simp only [W, convolution_def]
      exact ((ContinuousLinearMap.proj i : V →L[ℝ] ℝ).integral_comp_comm hi).symm
    simp only [deformationGradient, Matrix.of_apply, hwi]
    rw [partialDeriv_convolution_of_weak_gradient (hvg.2 i) (b n).contDiff_normed
      (b n).hasCompactSupport_normed]
    rfl
  refine ⟨K, w, hK, hKD, Metric.self_subset_cthickening _, hw, ?_, ?_⟩
  · intro n x i j
    rw [hentry, convolution_def]
    have hki := (b n).integrable_normed (μ := volume)
    calc
      _ ≤ ∫ a, k n a * (C : ℝ) := by
        apply norm_integral_le_of_norm_le (hki.mul_const _)
        refine Eventually.of_forall fun a => ?_
        have heval : LipschitzWith C (fun y => v y i) := by
          exact LipschitzWith.of_dist_le_mul fun a b =>
            (dist_le_pi_dist _ _ i).trans (hl.dist_le_mul a b)
        have hbound (y : V) : ‖deformationGradient v y i j‖ ≤ C := by
          change ‖fderiv ℝ (fun z => v z i) y (Pi.single j 1)‖ ≤ C
          exact ((fderiv ℝ (fun z => v z i) y).le_opNorm (Pi.single j 1)).trans
            (by simpa [Pi.norm_single] using norm_fderiv_le_of_lipschitz ℝ heval (x₀ := y))
        simpa only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, norm_mul, Real.norm_eq_abs,
          k, abs_of_nonneg ((b n).nonneg_normed (μ := volume) a)] using
          mul_le_mul_of_nonneg_left (hbound (x-a)) ((b n).nonneg_normed a)
      _ = _ := by rw [integral_mul_const, (b n).integral_normed, one_mul]
  · apply ae_all_iff.2
    intro i
    apply ae_all_iff.2
    intro j
    simp only [hentry]
    exact ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (μ := volume) (φ := b) (K := 2)
      (shrinkingBump_tendsto R hR) (Eventually.of_forall fun n => by dsimp [b, shrinkingBump]; linarith)
      (locallyIntegrableOn_univ.mp ((hvg.2 i).choose_spec.2.1 j))

/-- Locally integrable stresses have the same weak balance against compactly supported Lipschitz tests. -/
theorem weak_balance_iff_lipschitz_tests {D : Set V} {A : V → Mat} (ho : IsOpen D)
    (hA : ∀ i j, LocallyIntegrableOn (fun X => A X i j) D volume) :
    IsWeakBalanceOn D A ↔
      ∀ v : V → V, (∃ L : ℝ≥0, LipschitzWith L v) → HasCompactSupport v →
        tsupport v ⊆ D → ∫ X in D, contract (A X) (deformationGradient v X) = 0 := by
  constructor
  · rintro ⟨_, _, h⟩ v ⟨C, hv⟩ hvc hvD
    obtain ⟨K, w, hK, hKD, hvK, hwK, hb, hlim⟩ := lipschitz_tests_approximate ho hv hvc hvD
    let μ := (volume : Measure V).restrict K
    let p (z : V → V) (x : V) := contract (A x) (deformationGradient z x)
    have hrestrict {z : V → V} (hz : tsupport z ⊆ K) :
        (∫ x in D, p z x) = ∫ x in K, p z x := by
      have hzero : ∀ x ∉ K, p z x = 0 := by
        intro x hx
        simp [p, gradient_zero_off_support (fun h => hx (hz h)), contract]
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzero,
        setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => hzero x (fun h => hx (hKD h)))]
    have hi (i j : Fin 3) := (hA i j).integrableOn_compact_subset hKD hK
    have hmeas (n : ℕ) : AEStronglyMeasurable (p (w n)) μ := by
      have hc : Continuous (deformationGradient (w n)) := continuousOn_univ.mp
        ((deformationGradient_contDiffOn_succ (n := 0) isOpen_univ
          ((w n).contDiff.of_le (by simp)).contDiffOn).continuousOn)
      unfold p contract
      exact Finset.aestronglyMeasurable_fun_sum _ fun i _ => Finset.aestronglyMeasurable_fun_sum _ fun j _ =>
        (hi i j).aestronglyMeasurable.mul ((Spatial.Reconstruction.entry i j).continuous.comp hc).aestronglyMeasurable
    let bound (x : V) := ∑ i : Fin 3, ∑ j : Fin 3, ‖A x i j‖ * (C : ℝ)
    have hbi : Integrable bound μ :=
      integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hi i j).norm.mul_const _
    have hdom (n : ℕ) (x : V) : ‖p (w n) x‖ ≤ bound x := by
      unfold p bound contract
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_))
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hb n x i j) (norm_nonneg _)
    have hconv : ∀ᵐ x ∂μ, Tendsto (fun n => p (w n) x) atTop (𝓝 (p v x)) := by
      filter_upwards [ae_restrict_of_ae (s := K) hlim] with x hx
      unfold p contract
      exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => (hx i j).const_mul _
    have hLim := tendsto_integral_of_dominated_convergence bound hmeas hbi
      (fun n => Eventually.of_forall (hdom n)) hconv
    have h0 (n : ℕ) : (∫ x, p (w n) x ∂μ) = 0 := (hrestrict (hwK n)).symm.trans (h (w n))
    rw [show (fun n => ∫ x, p (w n) x ∂μ) = fun _ => (0 : ℝ) from funext h0] at hLim
    rw [hrestrict hvK]
    exact tendsto_nhds_unique hLim tendsto_const_nhds
  · intro h
    refine ⟨ho, hA, fun w => ?_⟩
    exact h w (ContDiff.lipschitzWith_of_hasCompactSupport w.hasCompactSupport w.contDiff (by simp))
      w.hasCompactSupport w.tsupport_subset

end LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen
end
