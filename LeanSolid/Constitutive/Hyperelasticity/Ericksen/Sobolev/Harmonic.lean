module

public import LeanSolid.Constitutive.Hyperelasticity.Ericksen.Sobolev.Gradient
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
import LeanSolid.Math.Calculus.Theorems
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Local regularity for locally integrable distributionally harmonic fields. -/

@[expose] public section

noncomputable section
namespace LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen

open LeanSolid.Math LeanSolid.ContinuumMechanics
open MeasureTheory TopologicalSpace Set Filter
open scoped ContDiff Convolution Distributions Matrix Matrix.Norms.Operator Topology

theorem tsupport_partialDeriv_subset (f : V → ℝ) (j : Fin 3) :
    tsupport (partialDeriv f j) ⊆ tsupport f :=
  (tsupport_comp_subset (g := fun L : V →L[ℝ] ℝ => L (Pi.single j 1)) rfl _).trans
    (tsupport_fderiv_subset ℝ)

private theorem partialDeriv_convolution_right {g k : V → ℝ}
    (hg : LocallyIntegrable g volume) (hkc : HasCompactSupport k) (hk : ContDiff ℝ 1 k) (j : Fin 3) :
    partialDeriv (g ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] k) j =
      (g ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] partialDeriv k j) := by
  funext x
  unfold partialDeriv
  rw [(hkc.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ) hg hk x).fderiv,
    convolution_precompR_apply _ hg (hkc.fderiv ℝ) (hk.continuous_fderiv (by simp))]

private theorem laplacian_convolution_right {g k : V → ℝ}
    (hg : LocallyIntegrable g volume) (hkc : HasCompactSupport k) (hk : ContDiff ℝ 2 k) (x : V) :
    laplacian (g ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] k) x =
      ∫ y, g y * laplacian k (x - y) := by
  have hc (j : Fin 3) : ContDiff ℝ 1 (partialDeriv k j) := contDiff_partial hk (by norm_num) j
  have hs (j : Fin 3) : HasCompactSupport (partialDeriv k j) :=
    hkc.isCompact.of_isClosed_subset isClosed_closure (tsupport_partialDeriv_subset k j)
  have hi (j : Fin 3) : Integrable (fun y => g y * partialDeriv (partialDeriv k j) j (x - y)) volume := by
    have hs' : HasCompactSupport (partialDeriv (partialDeriv k j) j) :=
      (hs j).isCompact.of_isClosed_subset isClosed_closure (tsupport_partialDeriv_subset _ j)
    have hc' : Continuous (partialDeriv (partialDeriv k j) j) :=
      (contDiff_partial (k := 0) (hc j) (by simp) j).continuous
    exact hs'.convolutionExists_right (ContinuousLinearMap.lsmul ℝ ℝ) hg hc' x
  unfold laplacian
  simp_rw [partialDeriv_convolution_right hg hkc (hk.of_le (by norm_num)),
    partialDeriv_convolution_right hg (hs _) (hc _), convolution_def,
    ContinuousLinearMap.lsmul_apply, smul_eq_mul, Finset.mul_sum]
  exact (integral_finsetSum Finset.univ (fun j _ => hi j)).symm

private theorem laplacian_sub_left {k : V → ℝ} (hk : ContDiff ℝ 2 k) (x y : V) :
    laplacian (fun z => k (x - z)) y = laplacian k (x - y) := by
  have hpartial {f : V → ℝ} (hf : Differentiable ℝ f) (j : Fin 3) :
      partialDeriv (fun z => f (x-z)) j = fun z => -partialDeriv f j (x-z) := by
    funext z
    have hl : HasFDerivAt (fun z => x - z) (-ContinuousLinearMap.id ℝ V) z :=
      (hasFDerivAt_id (𝕜 := ℝ) z).const_sub x
    have hd := (hf (x-z)).hasFDerivAt.comp z hl
    change HasFDerivAt (fun z => f (x-z)) _ z at hd
    simp only [partialDeriv, hd.fderiv, ContinuousLinearMap.comp_apply, neg_apply,
      ContinuousLinearMap.id_apply, map_neg]
  unfold laplacian
  apply Finset.sum_congr rfl
  intro j _
  rw [hpartial (hk.differentiable (by norm_num)) j, partial_neg,
    hpartial ((contDiff_partial (k := 1) hk (by norm_num) j).differentiable (by simp)) j]
  exact neg_neg _

private theorem laplacian_mollification_zero {D K : Set V} {u k : V → ℝ} {x : V} {r : ℝ}
    (ho : IsOpen D) (hu : LocallyIntegrableOn u D volume)
    (hh : ∀ φ : 𝓓(⟨D, ho⟩, ℝ), ∫ y in D, u y * laplacian φ y = 0)
    (hK : IsCompact K) (hKD : K ⊆ D) (hk : ContDiff ℝ ∞ k)
    (hks : tsupport k ⊆ Metric.closedBall 0 r) (hx : Metric.closedBall x r ⊆ K) :
    laplacian ((K.indicator u) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] k) x = 0 := by
  have hκ : HasCompactSupport k :=
    (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure hks
  have hvi : Integrable (K.indicator u) volume :=
    (integrable_indicator_iff hK.measurableSet).mpr (hu.integrableOn_compact_subset hKD hK)
  let f (y : V) := k (x - y)
  have hf : tsupport f ⊆ K := by
    apply closure_minimal _ hK.isClosed
    intro y hy
    apply hx
    have hv := hks (subset_tsupport _ (show x-y ∈ Function.support k from hy))
    simpa [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using hv
  let φ : 𝓓(⟨D, ho⟩, ℝ) := ⟨f, hk.comp (contDiff_const.sub contDiff_id),
    hK.of_isClosed_subset isClosed_closure hf, hf.trans hKD⟩
  have hzero (y : V) (hy : y ∉ K) : laplacian f y = 0 := by
    unfold laplacian
    refine Finset.sum_eq_zero fun j _ => ?_
    change fderiv ℝ (partialDeriv f j) y (Pi.single j 1) = 0
    rw [fderiv_of_notMem_tsupport ℝ (f := partialDeriv f j)
      (fun hj => hy (hf (tsupport_partialDeriv_subset f j hj)))]
    rfl
  rw [laplacian_convolution_right hvi.locallyIntegrable hκ (hk.of_le (by simp))]
  have he (y : V) : laplacian k (x - y) = laplacian φ y :=
    (laplacian_sub_left (hk.of_le (by simp)) x y).symm
  simp only [he]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K) (fun y hy => by simp [hy])]
  have hEq : (∫ y in K, K.indicator u y * laplacian φ y) = ∫ y in K, u y * laplacian φ y := by
    apply setIntegral_congr_fun hK.measurableSet
    intro y hy
    simp only [indicator_of_mem hy]
  rw [hEq, setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by simp [show laplacian φ y =
    laplacian f y from rfl, hzero y hy]), ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := D)
      (fun y hy => by simp [show laplacian φ y = laplacian f y from rfl, hzero y (mt (fun h => hKD h) hy)])]
  exact hh φ

private theorem weak_scalar_tests_of_laplacian {D : Set V} {g : V → ℝ}
    (ho : IsOpen D) (hg : ContDiff ℝ 2 g) (hl : ∀ x ∈ D, laplacian g x = 0)
    (φ : 𝓓^{1}(⟨D, ho⟩, ℝ)) :
    ∫ x in D, coordinateGradient g x ⬝ᵥ coordinateGradient φ x = 0 := by
  have hcd (j : Fin 3) : ContDiff ℝ 1 (partialDeriv g j) :=
    contDiff_partial hg (by norm_num) j
  have htest (j : Fin 3) : Continuous (partialDeriv φ j) :=
    (contDiff_partial (k := 0) φ.contDiff (by simp) j).continuous
  have hi (j : Fin 3) : IntegrableOn (fun x => partialDeriv g j x * partialDeriv φ j x) D volume :=
    (((hcd j).continuous.mul (htest j)).integrable_of_hasCompactSupport
      (HasCompactSupport.mul_left
        (φ.hasCompactSupport.isCompact.of_isClosed_subset isClosed_closure
          (tsupport_partialDeriv_subset φ j)))).integrableOn
  have hi' (j : Fin 3) : IntegrableOn (fun x => partialDeriv (partialDeriv g j) j x * φ x) D volume :=
    (((contDiff_partial (k := 0) (hcd j) (by simp) j).continuous.mul φ.continuous
      ).integrable_of_hasCompactSupport (HasCompactSupport.mul_left φ.hasCompactSupport)).integrableOn
  change (∫ x in D, ∑ j, partialDeriv g j x * partialDeriv φ j x) = 0
  rw [integral_finsetSum Finset.univ (fun j _ => hi j)]
  calc
    _ = ∑ j : Fin 3, -(∫ x in D, partialDeriv (partialDeriv g j) j x * φ x) :=
      Finset.sum_congr rfl (fun j _ => integral_mul_partial_test_on (hcd j).contDiffOn φ j)
    _ = -(∫ x in D, laplacian g x * φ x) := by
      rw [Finset.sum_neg_distrib]
      simp only [laplacian, Finset.sum_mul, integral_finsetSum Finset.univ (fun j _ => hi' j)]
    _ = 0 := by rw [setIntegral_eq_zero_of_forall_eq_zero (fun x hx => by rw [hl x hx, zero_mul]), neg_zero]

theorem scalar_convolution_comm (f g : V → ℝ) :
    (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) =
      (g ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) :=
  convolution_symm _ (by
    apply ContinuousLinearMap.ext
    intro a
    apply ContinuousLinearMap.ext
    intro b
    exact mul_comm _ _)

private theorem scalar_convolution_assoc {f k g : V → ℝ}
    (hf : Continuous f) (hfc : HasCompactSupport f)
    (hk : Continuous k) (hkc : HasCompactSupport k) (hg : Integrable g volume)
    (x : V) :
    ((f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] k) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x =
      (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g)) x := by
  let L := ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ)
  have hfi := hf.integrable_of_hasCompactSupport hfc (μ := volume)
  have hki := hk.integrable_of_hasCompactSupport hkc (μ := volume)
  have hn (y : V) := (hkc.norm.convolutionExists_left L hk.norm hg.norm.locallyIntegrable) y
  exact convolution_assoc L L L L (fun a b c => mul_assoc a b c)
    hf.aestronglyMeasurable hk.aestronglyMeasurable hg.aestronglyMeasurable
    (Eventually.of_forall (hkc.convolutionExists_right L hfi.locallyIntegrable hk))
    (Eventually.of_forall hn)
    (hfc.norm.convolutionExists_left L hf.norm
      (hki.norm.integrable_convolution L hg.norm).locallyIntegrable x)

/-- Smooth bump at the origin with outer radius `r / (n + 1)` and inner radius half as large. -/
noncomputable def shrinkingBump (r : ℝ) (hr : 0 < r) (n : ℕ) : ContDiffBump (0 : V) :=
  let t := r * (1 / ((n : ℝ) + 1))
  have ht : 0 < t := by dsimp [t]; positivity
  ⟨t/2, t, half_pos ht, half_lt_self ht⟩

theorem shrinkingBump_tendsto (r : ℝ) (hr : 0 < r) :
    Tendsto (fun n => (shrinkingBump r hr n).rOut) atTop (𝓝 0) := by
  simpa [shrinkingBump] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul r

theorem shrinkingBump_rOut_le (r : ℝ) (hr : 0 < r) (n : ℕ) :
    (shrinkingBump r hr n).rOut ≤ r := by
  dsimp [shrinkingBump]
  simpa using mul_le_mul_of_nonneg_left
    (div_le_one (by positivity : 0 < (n : ℝ) + 1) |>.2 (show (1 : ℝ) ≤ (n : ℝ) + 1 by linarith [Nat.cast_nonneg (α := ℝ) n])) hr.le

private theorem local_c2_representative_of_distributional_harmonicity
    {D : Set V} {u : V → ℝ} (ho : IsOpen D) (hu : LocallyIntegrableOn u D volume)
    (hh : ∀ φ : 𝓓(⟨D, ho⟩, ℝ), ∫ x in D, u x * laplacian φ x = 0)
    {X : V} (hX : X ∈ D) :
    ∃ (B : Set V) (v : V → ℝ), IsOpen B ∧ X ∈ B ∧ B ⊆ D ∧
      ContDiff ℝ 2 v ∧ u =ᵐ[volume.restrict B] v := by
  obtain ⟨R, hR, hRD⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hX)
  let r := R/4
  have hr : 0 < r := by dsimp [r]; positivity
  let K := Metric.closedBall X R
  let B := Metric.ball X r
  let E := Metric.ball X (2*r)
  let g := K.indicator u
  have hg : Integrable g volume :=
    (integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).mpr
      (hu.integrableOn_compact_subset hRD (isCompact_closedBall X R))
  have hgc : HasCompactSupport g :=
    HasCompactSupport.intro (isCompact_closedBall X R) (fun x hx => indicator_of_notMem hx u)
  obtain ⟨k, hk, hkc, hmean⟩ := exists_radial_averaging_kernel hr
  let L := ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ)
  let v := k ⋆[L, volume] g
  have hv : ContDiff ℝ 2 v := hkc.contDiff_convolution_left L hk hg.locallyIntegrable
  let b := shrinkingBump r hr
  let η (n : ℕ) := (b n).normed (volume : Measure V)
  let gn (n : ℕ) := η n ⋆[L, volume] g
  have hgn (n : ℕ) : ContDiff ℝ ∞ (gn n) :=
    (b n).hasCompactSupport_normed.contDiff_convolution_left L (b n).contDiff_normed hg.locallyIntegrable
  have hgc' (n : ℕ) : HasCompactSupport (gn n) := (b n).hasCompactSupport_normed.convolution L hgc
  have hbal (n : ℕ) (x : V) (hx : x ∈ E) : laplacian (gn n) x = 0 := by
    change laplacian (η n ⋆[L, volume] g) x = 0
    rw [scalar_convolution_comm]
    refine laplacian_mollification_zero ho hu hh (isCompact_closedBall X R) hRD
      (b n).contDiff_normed (by rw [(b n).tsupport_normed_eq]) ?_
    intro y hy
    have h₁ := Metric.mem_closedBall.mp hy
    have h₂ := Metric.mem_ball.mp hx
    have h₃ := shrinkingBump_rOut_le r hr n
    have h₄ := dist_triangle y x X
    apply Metric.mem_closedBall.mpr
    dsimp [b, r] at h₁ h₂ h₃
    linarith
  have hid (n : ℕ) (x : V) (hx : x ∈ B) : gn n x = (η n ⋆[L, volume] v) x := by
    have hball : Metric.closedBall x r ⊆ E := by
      intro y hy
      have h₁ := Metric.mem_closedBall.mp hy
      have h₂ := Metric.mem_ball.mp hx
      apply Metric.mem_ball.mpr
      linarith [dist_triangle y x X]
    calc
      _ = (k ⋆[L, volume] gn n) x :=
        (hmean Metric.isOpen_ball ((hgn n).of_le (by simp)) (hgc' n)
          (weak_scalar_tests_of_laplacian Metric.isOpen_ball ((hgn n).of_le (by simp)) (hbal n)) x hball).symm
      _ = ((k ⋆[L, volume] η n) ⋆[L, volume] g) x :=
        (scalar_convolution_assoc hk.continuous hkc (b n).continuous_normed
          (b n).hasCompactSupport_normed hg x).symm
      _ = (η n ⋆[L, volume] v) x := by
        rw [scalar_convolution_comm k (η n)]
        exact scalar_convolution_assoc (b n).continuous_normed (b n).hasCompactSupport_normed
          hk.continuous hkc hg x
  have hBa : B ⊆ K := Metric.ball_subset_closedBall.trans
    (Metric.closedBall_subset_closedBall (by dsimp [r]; linarith))
  refine ⟨B, v, Metric.isOpen_ball, Metric.mem_ball_self hr, hBa.trans hRD, hv, ?_⟩
  have hlim := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
    (μ := volume) (φ := b) (K := 2) (shrinkingBump_tendsto r hr)
      (Eventually.of_forall fun n => by dsimp [b, shrinkingBump]; linarith) hg.locallyIntegrable
  filter_upwards [ae_restrict_mem (μ := volume) (s := B) Metric.isOpen_ball.measurableSet,
    ae_restrict_of_ae (s := B) hlim] with x hx hlimx
  have hvlim := ContDiffBump.convolution_tendsto_right_of_continuous
    (μ := volume) (φ := b) (shrinkingBump_tendsto r hr) hv.continuous x
  have hv' : Tendsto (fun n => gn n x) atTop (𝓝 (v x)) :=
    hvlim.congr' (Eventually.of_forall fun n => (hid n x hx).symm)
  exact (indicator_of_mem (hBa hx) u).symm.trans (tendsto_nhds_unique hlimx hv')

/-- A locally integrable distributionally harmonic field has a C² representative on the open domain. -/
theorem exists_c2_representative_of_distributional_harmonicity {D : Set V} {u : V → ℝ}
    (ho : IsOpen D) (hu : LocallyIntegrableOn u D volume)
    (hh : ∀ φ : 𝓓(⟨D, ho⟩, ℝ), ∫ x in D, u x * laplacian φ x = 0) :
    ∃ v : V → ℝ, ContDiffOn ℝ 2 v D ∧ u =ᵐ[volume.restrict D] v := by
  classical
  choose B v hBo hBx hBD hv huv using fun x : D =>
    local_c2_representative_of_distributional_harmonicity ho hu hh x.2
  let w (x : V) := if hx : x ∈ D then v ⟨x, hx⟩ x else 0
  have agree (i : D) : EqOn w (v i) (B i) := by
    intro x hx
    let j : D := ⟨x, hBD i hx⟩
    have hj : u =ᵐ[volume.restrict (B j ∩ B i)] v j :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_left (huv j)
    have hi : u =ᵐ[volume.restrict (B j ∩ B i)] v i :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_right (huv i)
    have he := hj.symm.trans hi
    have hp := Measure.eqOn_open_of_ae_eq he ((hBo j).inter (hBo i))
      (hv j).continuous.continuousOn (hv i).continuous.continuousOn ⟨hBx j, hx⟩
    change (if hxD : x ∈ D then v ⟨x, hxD⟩ x else 0) = v i x
    rw [dite_eq_left (hBD i hx)]
    exact hp
  refine ⟨w, fun x hx => ?_, ?_⟩
  · let i : D := ⟨x, hx⟩
    exact ((hv i).contDiffAt.congr_of_eventuallyEq
      (eventually_of_mem ((hBo i).mem_nhds (hBx i)) fun _ h => agree i h)).contDiffWithinAt
  · obtain ⟨I, hI, hBI⟩ := isOpen_iUnion_countable B hBo
    have hD : D = ⋃ i ∈ I, B i := by
      rw [hBI]
      exact Subset.antisymm (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hBx ⟨x, hx⟩⟩)
        (iUnion_subset hBD)
    rw [hD]
    apply (ae_restrict_biUnion_iff (μ := volume) B hI (fun x => u x = w x)).2
    intro i _
    exact (huv i).trans ((ae_restrict_mem (μ := volume) (hBo i).measurableSet).mono
      fun _ h => (agree i h).symm)

/-- The derivative of a scalar mollification is the mollification of its weak derivative. -/
theorem partialDeriv_convolution_of_weak_gradient {u k : V → ℝ} {g : V → V}
    (hu : HasWeakScalarGradientOn Set.univ u g) (hk : ContDiff ℝ ∞ k)
    (hkc : HasCompactSupport k) (j : Fin 3) :
    partialDeriv (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) j =
      (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] fun x => g x j) := by
  obtain ⟨ho, hloc, _, ht⟩ := hu
  have hloc' := locallyIntegrableOn_univ.mp hloc
  rw [scalar_convolution_comm k u, partialDeriv_convolution_right hloc' hkc (hk.of_le (by simp)),
    scalar_convolution_comm k (fun x => g x j)]
  funext x
  let φ : 𝓓(⟨Set.univ, ho⟩, ℝ) :=
    ⟨fun y => k (x-y), hk.comp (contDiff_const.sub contDiff_id),
      hkc.comp_homeomorph (Homeomorph.subLeft x), subset_univ _⟩
  have hpartial (y : V) : partialDeriv φ j y = -partialDeriv k j (x-y) := by
    have hl : HasFDerivAt (fun z => x - z) (-ContinuousLinearMap.id ℝ V) y :=
      (hasFDerivAt_id (𝕜 := ℝ) y).const_sub x
    have hd := (hk.differentiable (by simp) (x-y)).hasFDerivAt.comp y hl
    change HasFDerivAt (φ : V → ℝ) _ y at hd
    simp only [partialDeriv, hd.fderiv, ContinuousLinearMap.comp_apply, neg_apply,
      ContinuousLinearMap.id_apply, map_neg]
  have h := ht j φ
  simp only [setIntegral_univ, hpartial, mul_neg, integral_neg, neg_inj] at h
  exact h

end LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen
end
