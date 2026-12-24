module

public import LeanSolid.Constitutive.Hyperelasticity.Ericksen.Sobolev.Lipschitz
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.MeasureTheory.Function.Jacobian

/-! Change of variables and weak stress balance on bi-Lipschitz inverse charts. -/

@[expose] public section

noncomputable section
namespace LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial

open LeanSolid.Math LeanSolid.ContinuumMechanics
open LeanSolid.ContinuumMechanics.Hyperelasticity
open Spatial.Representation Spatial.Representation.Finite
open MeasureTheory TopologicalSpace Set Filter
open scoped ContDiff Distributions Matrix Matrix.Norms.Operator NNReal Topology MeasureTheory

private theorem lipschitzOn_image_volume_zero {U N : Set V} {f : V → V} {L : ℝ≥0}
    (hf : LipschitzOnWith L f U) (hs : N ⊆ U) (hN : volume N = 0) :
    volume (f '' N) = 0 := by
  have h := (hf.mono hs).hausdorffMeasure_image_le (d := (Fintype.card (Fin 3) : ℝ)) (by positivity)
  rw [hausdorffMeasure_pi_real, hN, mul_zero] at h
  exact nonpos_iff_eq_zero.mp h

theorem biLipschitz_eventually_comp {U : Set V} {χ ψ : V → V}
    (hp : IsBiLipschitzChartOn U χ ψ) {p : V → Prop}
    (h : ∀ᵐ y ∂(volume.restrict (χ '' U)), p y) :
    ∀ᵐ x ∂(volume.restrict U), p (χ x) := by
  let N := {y ∈ χ '' U | ¬p y}
  have hN : volume N = 0 := by
    have ha := (ae_restrict_iff' hp.image_open.measurableSet).mp h
    rw [ae_iff] at ha
    simpa only [N, not_imp, Set.mem_ofPred_eq] using ha
  obtain ⟨K, hψ⟩ := hp.inverse_lipschitz
  have hnull := lipschitzOn_image_volume_zero (N := N) hψ (fun _ h => h.1) hN
  rw [ae_restrict_iff' hp.source_open.measurableSet, ae_iff]
  refine measure_mono_null ?_ hnull
  intro x hx
  have hx' := not_imp.mp hx
  exact ⟨χ x, ⟨mem_image_of_mem χ hx'.1, hx'.2⟩, hp.invOn.1 hx'.1⟩

private theorem biLipschitz_forward_gradient_ae {U : Set V} {χ ψ : V → V} {F : V → Mat}
    (hp : IsBiLipschitzChartOn U χ ψ) (hF : HasSobolevGradientOn U χ F) :
    ∀ᵐ X ∂(volume.restrict U), DifferentiableAt ℝ χ X ∧ deformationGradient χ X = F X := by
  obtain ⟨L, hL⟩ := hp.forward_lipschitz
  have he := sobolev_gradient_unique_ae (hasSobolevGradientOn_of_lipschitzOnWith hp.source_open hL)
    hF (EventuallyEq.rfl)
  filter_upwards [hL.ae_differentiableWithinAt (μ := volume) hp.source_open.measurableSet,
    ae_restrict_mem (μ := volume) hp.source_open.measurableSet, he] with x hx hxU h
  exact ⟨hx.differentiableAt (hp.source_open.mem_nhds hxU), h⟩

/-- The inverse gradient is the matrix inverse almost everywhere on a bi-Lipschitz chart. -/
theorem ae_inverse_gradient_of_biLipschitz_chart {U : Set V} {χ ψ : V → V}
    {F : V → Mat} (hp : IsBiLipschitzChartOn U χ ψ) (hF : HasSobolevGradientOn U χ F) :
    ∀ᵐ X ∂(volume.restrict U), deformationGradient ψ (χ X) = (F X)⁻¹ := by
  obtain ⟨P, hP⟩ := hp.inverse_lipschitz
  have hψ : ∀ᵐ y ∂(volume.restrict (χ '' U)), DifferentiableAt ℝ ψ y := by
    filter_upwards [hP.ae_differentiableWithinAt (μ := volume) hp.image_open.measurableSet,
      ae_restrict_mem (μ := volume) hp.image_open.measurableSet] with y hy hy'
    exact hy.differentiableAt (hp.image_open.mem_nhds hy')
  filter_upwards [biLipschitz_forward_gradient_ae hp hF, biLipschitz_eventually_comp hp hψ,
    ae_restrict_mem (μ := volume) hp.source_open.measurableSet] with x hx hψx hxU
  rw [← hx.2]
  symm
  apply Matrix.inv_eq_left_inv
  rw [← deformationGradient_comp hx.1 hψx, ← deformationGradient_id x]
  exact gradient_congr (eventually_of_mem (hp.source_open.mem_nhds hxU)
    fun _ hy => hp.invOn.1 hy)

/-- Change of variables on a measurable subset of an orientation-preserving bi-Lipschitz chart. -/
theorem integral_image_eq_integral_jacobian_of_biLipschitz_chart
    {U S : Set V} {χ ψ : V → V} {F : V → Mat}
    (hp : IsBiLipschitzChartOn U χ ψ) (hF : HasSobolevGradientOn U χ F)
    (hJ : ∀ᵐ X ∂(volume.restrict U), 0 < jacobian (F X))
    (hs : MeasurableSet S) (hSU : S ⊆ U) {g : V → ℝ} (hg : IntegrableOn g (χ '' S) volume) :
    IntegrableOn (fun X => jacobian (F X) * g (χ X)) S volume ∧
      (∫ x in χ '' S, g x) = ∫ X in S, jacobian (F X) * g (χ X) := by
  let Good := {x | DifferentiableAt ℝ χ x ∧ deformationGradient χ x = F x ∧ 0 < jacobian (F x)}
  let N := U \ Good
  have hn : (volume : Measure V) N = 0 := by
    have h : ∀ᵐ x ∂(volume.restrict U), x ∈ Good :=
      (biLipschitz_forward_gradient_ae hp hF).and hJ |>.mono fun _ ⟨⟨a,b⟩,c⟩ => ⟨a,b,c⟩
    have he := (ae_restrict_iff' hp.source_open.measurableSet).mp h
    rw [ae_iff] at he
    change volume {x | x ∈ U ∧ x ∉ Good} = 0
    simpa only [not_imp] using he
  let Z := toMeasurable (volume : Measure V) N
  have hZ : MeasurableSet Z := measurableSet_toMeasurable ..
  have hZn : volume Z = 0 := (measure_toMeasurable N).trans hn
  let T := S \ Z
  have ht : MeasurableSet T := hs.diff hZ
  have hTS : T ⊆ S := sdiff_subset
  have hgood (x : V) (hx : x ∈ T) : x ∈ Good := by
    by_contra hn
    exact hx.2 (subset_toMeasurable volume N ⟨hSU hx.1, hn⟩)
  have hAE : T =ᵐ[volume] S := by
    have he : ∀ᵐ x ∂(volume : Measure V), x ∉ Z := by
      rw [ae_iff]
      simpa only [not_not, Set.ofPred_mem_eq] using hZn
    filter_upwards [he] with x hx
    simp [T, hx]
  obtain ⟨L, hL⟩ := hp.forward_lipschitz
  have himage : volume (χ '' (U ∩ Z)) = 0 :=
    lipschitzOn_image_volume_zero hL inter_subset_left (measure_mono_null inter_subset_right hZn)
  have himg : χ '' T =ᵐ[volume] χ '' S := by
    have he : ∀ᵐ x ∂(volume : Measure V), x ∉ χ '' (U ∩ Z) := by
      rw [ae_iff]
      simpa only [not_not, Set.ofPred_mem_eq] using himage
    filter_upwards [he] with x hx
    refine ⟨fun hy => image_mono hTS hy, ?_⟩
    rintro ⟨y, hy, rfl⟩
    exact ⟨y, ⟨hy, fun hz => hx ⟨y, ⟨hSU hy, hz⟩, rfl⟩⟩, rfl⟩
  have hfd (x : V) (hx : x ∈ T) : HasFDerivWithinAt χ (fderiv ℝ χ x) T x :=
    (hgood x hx).1.hasFDerivAt.hasFDerivWithinAt
  have hd (x : V) (hx : x ∈ T) :
      |(fderiv ℝ χ x).det| • g (χ x) = jacobian (F x) * g (χ x) := by
    have ⟨hdx, hFx, hJx⟩ := hgood x hx
    have hh : (fderiv ℝ χ x).det = jacobian (F x) := by
      rw [← hFx, jacobian, deformationGradient_eq_toMatrix hdx, LinearMap.det_toMatrix']
    rw [hh, abs_of_pos hJx, smul_eq_mul]
  have hiT : Set.InjOn χ T := hp.invOn.1.injOn.mono (hTS.trans hSU)
  have hre := Measure.restrict_congr_set hAE
  have him := Measure.restrict_congr_set himg
  have hgT : IntegrableOn g (χ '' T) volume := by
    change Integrable g (volume.restrict (χ '' T))
    rw [him]
    exact hg
  have hdAE := (ae_restrict_mem (μ := volume) ht).mono hd
  constructor
  · change Integrable _ ((volume : Measure V).restrict S)
    rw [← hre]
    exact ((integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume ht hfd hiT g).mp hgT).congr hdAE
  · rw [← him, ← hre, integral_image_eq_integral_abs_det_fderiv_smul volume ht hfd hiT g]
    exact integral_congr_ae hdAE

private theorem compact_lipschitz_test_comp {U D : Set V} {f g v : V → V} {L C : ℝ≥0}
    (hf : LipschitzOnWith L f U) (hgf : LeftInvOn g f U)
    (hg : ContinuousOn g D) (hgU : MapsTo g D U) (ho : IsOpen U)
    (hv : LipschitzWith C v) (hvc : HasCompactSupport v) (hvD : tsupport v ⊆ D) :
    ∃ w : V → V, (∃ M : ℝ≥0, LipschitzWith M w) ∧ HasCompactSupport w ∧ tsupport w ⊆ U ∧
      EqOn w (v ∘ f) U := by
  let w := U.indicator (v ∘ f)
  let K := g '' tsupport v
  have hK : IsCompact K := hvc.isCompact.image_of_continuousOn (hg.mono hvD)
  have hKU : K ⊆ U := by
    rintro _ ⟨z, hz, rfl⟩
    exact hgU (hvD hz)
  have hwc : tsupport w ⊆ K := by
    refine closure_minimal (Function.support_subset_iff'.mpr fun x hx => ?_) hK.isClosed
    by_cases h : x ∈ U
    · rw [show w x = v (f x) from indicator_of_mem h _]
      by_contra hn
      exact hx ⟨f x, subset_tsupport _ hn, hgf h⟩
    · exact indicator_of_notMem h _
  obtain ⟨r, hr, hrU⟩ := hK.exists_cthickening_subset_open ho hKU
  obtain ⟨B, hB⟩ := hv.continuous.bounded_above_of_compact_support hvc
  let M : ℝ≥0 := C * L + ⟨B / r, div_nonneg ((norm_nonneg _).trans (hB 0)) hr.le⟩
  have hlarge : ((C * L : ℝ≥0) : ℝ) ≤ M := by
    change (C : ℝ) * (L : ℝ) ≤ (C : ℝ) * (L : ℝ) + B / r
    exact le_add_of_nonneg_right (div_nonneg ((norm_nonneg _).trans (hB 0)) hr.le)
  have hcross {x y : V} (hx : x ∈ U) (hy : y ∉ U) :
      dist (w x) (w y) ≤ (M : ℝ) * dist x y := by
    have hwy : w y = 0 := indicator_of_notMem hy _
    rw [hwy, dist_zero_right]
    by_cases hzero : w x = 0
    · simp [hzero, mul_nonneg M.coe_nonneg dist_nonneg]
    · have hxK := hwc (subset_tsupport _ hzero)
      have hdist : r ≤ dist x y := by
        by_contra h
        have hy' : y ∈ Metric.closedBall x r :=
          Metric.mem_closedBall.mpr (by rw [dist_comm]; exact (lt_of_not_ge h).le)
        exact hy (hrU (Metric.closedBall_subset_cthickening hxK r hy'))
      calc
        _ ≤ B := by simpa only [w, indicator_of_mem hx, Function.comp_apply] using hB (f x)
        _ = (B / r) * r := (div_mul_cancel₀ _ hr.ne').symm
        _ ≤ (M : ℝ) * dist x y :=
          mul_le_mul (by change B / r ≤ ↑(C * L) + B / r; exact le_add_of_nonneg_left (by positivity)) hdist hr.le M.coe_nonneg
  have hwl : LipschitzWith M w := LipschitzWith.of_dist_le_mul fun x y => by
    by_cases hx : x ∈ U <;> by_cases hy : y ∈ U
    · have h := ((hv.comp_lipschitzOnWith hf).dist_le_mul x hx y hy).trans
        (mul_le_mul_of_nonneg_right (hlarge) dist_nonneg)
      simpa only [w, indicator_of_mem hx, indicator_of_mem hy] using h
    · exact hcross hx hy
    · rw [dist_comm (w x), dist_comm x]
      exact hcross hy hx
    · change dist (U.indicator _ x) (U.indicator _ y) ≤ _
      rw [indicator_of_notMem hx, indicator_of_notMem hy, dist_self]
      exact mul_nonneg M.coe_nonneg dist_nonneg
  exact ⟨w, ⟨M, hwl⟩, hK.of_isClosed_subset isClosed_closure hwc, hwc.trans hKU,
    fun _ hx => indicator_of_mem hx _⟩

theorem measurable_gradient_entry (v : V → V) (i j : Fin 3) :
    Measurable (fun x => deformationGradient v x i j) :=
  measurable_fderiv_apply_const (f := fun x => v x i) ℝ (Pi.single j 1)

private theorem gradient_entry_norm_le_of_lipschitzOn {D : Set V} {v : V → V} {C : ℝ≥0}
    (ho : IsOpen D) (hC : LipschitzOnWith C v D) {x : V} (hx : x ∈ D) (i j : Fin 3) :
    ‖deformationGradient v x i j‖ ≤ C := by
  have hi : LipschitzOnWith C (fun y => v y i) D := LipschitzOnWith.of_dist_le_mul
    fun y hy z hz => (dist_le_pi_dist _ _ i).trans (hC.dist_le_mul y hy z hz)
  change ‖fderiv ℝ (fun y => v y i) x (Pi.single j 1)‖ ≤ C
  exact ((fderiv ℝ (fun y => v y i) x).le_opNorm (Pi.single j 1)).trans
    (by simpa [Pi.norm_single] using norm_fderiv_le_of_lipschitzOn ℝ (ho.mem_nhds hx) hi)

private theorem integrableOn_contract_of_lipschitz {D : Set V} {A : V → Mat} {v : V → V} {C : ℝ≥0}
    (hA : ∀ i j, LocallyIntegrableOn (fun x => A x i j) D volume)
    (hv : LipschitzWith C v) (hc : HasCompactSupport v) (hs : tsupport v ⊆ D) :
    IntegrableOn (fun x => contract (A x) (deformationGradient v x)) D volume := by
  have H : IntegrableOn (fun x => contract (A x) (deformationGradient v x)) (tsupport v) volume := by
    unfold contract
    refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_
    have hi := (hA i j).integrableOn_compact_subset hs hc.isCompact
    apply Integrable.mono (hi.norm.mul_const (C : ℝ))
      (hi.aestronglyMeasurable.mul (measurable_gradient_entry v i j).aestronglyMeasurable)
    refine Eventually.of_forall fun x => ?_
    have he := gradient_entry_norm_le_of_lipschitzOn isOpen_univ hv.lipschitzOnWith (mem_univ x) i j
    change ‖A x i j * deformationGradient v x i j‖ ≤ ‖‖A x i j‖ * (C : ℝ)‖
    simp only [norm_mul, norm_norm, Real.norm_of_nonneg C.coe_nonneg]
    exact mul_le_mul_of_nonneg_left he (norm_nonneg _)
  exact (H.integrable_of_forall_notMem_eq_zero fun x hx => by
    rw [gradient_zero_off_support hx]
    simp [contract]).integrableOn

private theorem piola_eq_jacobian_smul_inverse (F σ : Mat) (hJ : jacobian F ≠ 0) :
    firstPiola F σ = jacobian F • (σ * (F⁻¹).transpose) := by
  have hn : F.det ≠ 0 := hJ
  rw [firstPiola, Matrix.inv_def, Ring.inverse_eq_inv, Matrix.transpose_smul,
    Matrix.mul_smul, smul_smul, jacobian, mul_inv_cancel₀ hn, one_smul]

private theorem locallyIntegrable_piola_of_biLipschitz_chart {U : Set V} {χ ψ : V → V}
    {F σ : V → Mat} (hp : IsBiLipschitzChartOn U χ ψ) (hF : HasSobolevGradientOn U χ F)
    (hJ : ∀ᵐ X ∂(volume.restrict U), 0 < jacobian (F X))
    (hσ : ∀ i j, LocallyIntegrableOn (fun x => σ x i j) (χ '' U) volume) :
    ∀ i j, LocallyIntegrableOn (fun X => firstPiola (F X) (σ (χ X)) i j) U volume := by
  obtain ⟨C, hC⟩ := hp.inverse_lipschitz
  obtain ⟨L, hL⟩ := hp.forward_lipschitz
  have hInv := ae_inverse_gradient_of_biLipschitz_chart hp hF
  intro i j
  apply (locallyIntegrableOn_iff hp.source_open.isLocallyClosed).2
  intro K hKU hK
  have hKi : IsCompact (χ '' K) := hK.image_of_continuousOn (hL.continuousOn.mono hKU)
  have hKI : χ '' K ⊆ χ '' U := image_mono hKU
  let f (l : Fin 3) (x : V) := σ x i l * deformationGradient ψ x j l
  have hfi (l : Fin 3) : IntegrableOn (f l) (χ '' K) volume := by
    have hA := (hσ i l).integrableOn_compact_subset hKI hKi
    apply Integrable.mono (hA.norm.mul_const (C : ℝ))
      (hA.aestronglyMeasurable.mul (measurable_gradient_entry ψ j l).aestronglyMeasurable)
    filter_upwards [ae_restrict_mem (μ := volume) hKi.measurableSet] with x hx
    have hxI := hKI hx
    change ‖σ x i l * deformationGradient ψ x j l‖ ≤ ‖‖σ x i l‖ * (C : ℝ)‖
    simp only [norm_mul, norm_norm, Real.norm_of_nonneg C.coe_nonneg]
    exact mul_le_mul_of_nonneg_left
      (gradient_entry_norm_le_of_lipschitzOn hp.image_open hC hxI j l) (norm_nonneg _)
  have hInt (l : Fin 3) : IntegrableOn (fun X => jacobian (F X) * f l (χ X)) K volume :=
    (integral_image_eq_integral_jacobian_of_biLipschitz_chart hp hF hJ hK.measurableSet hKU (hfi l)).1
  refine (integrable_finsetSum Finset.univ (fun l _ => hInt l)).congr ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hKU hInv,
    ae_restrict_of_ae_restrict_of_subset hKU hJ] with X hi hX
  change (∑ l, jacobian (F X) * f l (χ X)) = firstPiola (F X) (σ (χ X)) i j
  rw [piola_eq_jacobian_smul_inverse _ _ hX.ne', ← hi]
  simp only [f, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, smul_eq_mul, Finset.mul_sum]

private theorem integral_piola_lipschitz_test {U : Set V} {χ ψ v w : V → V} {F σ : V → Mat}
    {C : ℝ≥0} (hp : IsBiLipschitzChartOn U χ ψ) (hF : HasSobolevGradientOn U χ F)
    (hJ : ∀ᵐ X ∂(volume.restrict U), 0 < jacobian (F X))
    (hσ : ∀ i j, LocallyIntegrableOn (fun x => σ x i j) (χ '' U) volume)
    (hw : LipschitzWith C w) (hwc : HasCompactSupport w) (hws : tsupport w ⊆ χ '' U)
    (he : EqOn v (w ∘ χ) U) :
    (∫ X in U, contract (firstPiola (F X) (σ (χ X))) (deformationGradient v X)) =
      ∫ x in χ '' U, contract (σ x) (deformationGradient w x) := by
  have hI := integrableOn_contract_of_lipschitz hσ hw hwc hws
  rw [(integral_image_eq_integral_jacobian_of_biLipschitz_chart hp hF hJ
    hp.source_open.measurableSet Subset.rfl hI).2]
  apply integral_congr_ae
  have hwd : ∀ᵐ x ∂(volume.restrict (χ '' U)), DifferentiableAt ℝ w x :=
    ae_restrict_of_ae (hw.ae_differentiableAt (μ := volume))
  filter_upwards [biLipschitz_forward_gradient_ae hp hF, biLipschitz_eventually_comp hp hwd,
    ae_restrict_mem (μ := volume) hp.source_open.measurableSet] with X hd hwX hx
  have hgrad : deformationGradient v X = deformationGradient w (χ X) * F X := by
    rw [gradient_congr (eventually_of_mem (hp.source_open.mem_nhds hx) (fun _ h => he h)),
      deformationGradient_comp hd.1 hwX, hd.2]
  change contract (firstPiola (F X) (σ (χ X))) (deformationGradient v X) =
    jacobian (F X) * contract (σ (χ X)) (deformationGradient w (χ X))
  rw [hgrad]
  have hcon : contract (firstPiola (F X) (σ (χ X))) (deformationGradient w (χ X) * F X) =
      contract (firstPiola (F X) (σ (χ X)) * (F X).transpose) (deformationGradient w (χ X)) := by
    simp only [LeanSolid.Math.contract_eq_trace_mul_transpose, Matrix.transpose_mul, Matrix.mul_assoc]
  rw [hcon, firstPiola_mul_transpose, contract_smul_left]

/-- Distributional force balance is preserved under first Piola pullback on the chart. -/
theorem weak_piola_iff_of_biLipschitz_chart {U : Set V} {χ ψ : V → V} {F σ : V → Mat}
    (hp : IsBiLipschitzChartOn U χ ψ) (hF : HasSobolevGradientOn U χ F)
    (hJ : ∀ᵐ X ∂(volume.restrict U), 0 < jacobian (F X))
    (hσ : ∀ i j, LocallyIntegrableOn (fun x => σ x i j) (χ '' U) volume) :
    IsWeakBalanceOn U (fun X => firstPiola (F X) (σ (χ X))) ↔
      IsWeakBalanceOn (χ '' U) σ := by
  obtain ⟨L, hL⟩ := hp.forward_lipschitz
  obtain ⟨C, hC⟩ := hp.inverse_lipschitz
  have hmaps : MapsTo ψ (χ '' U) U := by
    rintro _ ⟨x, hx, rfl⟩
    simpa only [hp.invOn.1 hx] using hx
  rw [weak_balance_iff_lipschitz_tests hp.source_open (locallyIntegrable_piola_of_biLipschitz_chart hp hF hJ hσ),
    weak_balance_iff_lipschitz_tests hp.image_open hσ]
  constructor
  · intro h w ⟨K, hK⟩ hwc hws
    obtain ⟨v, hvl, hvc, hvs, he⟩ := compact_lipschitz_test_comp hL hp.invOn.1
      hC.continuousOn hmaps hp.source_open hK hwc hws
    rw [← integral_piola_lipschitz_test hp hF hJ hσ hK hwc hws he]
    exact h v hvl hvc hvs
  · intro h v ⟨K, hK⟩ hvc hvs
    obtain ⟨w, ⟨L', hw⟩, hwc, hws, he⟩ := compact_lipschitz_test_comp hC hp.invOn.2
      hL.continuousOn (fun _ hx => mem_image_of_mem χ hx) hp.image_open hK hvc hvs
    have he' : EqOn v (w ∘ χ) U := by
      intro X hx
      have hh := he (mem_image_of_mem χ hx)
      change w (χ X) = v (ψ (χ X)) at hh
      simpa only [Function.comp_apply, hp.invOn.1 hx] using hh.symm
    rw [integral_piola_lipschitz_test hp hF hJ hσ hw hwc hws he']
    exact h w ⟨L', hw⟩ hwc hws

end LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial
end
