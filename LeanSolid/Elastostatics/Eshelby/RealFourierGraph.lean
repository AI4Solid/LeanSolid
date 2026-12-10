module

public import LeanSolid.Elastostatics.Eshelby.FourierGraph
public import LeanSolid.Elastostatics.Eshelby.FourierStress
public import LeanSolid.Elastostatics.Sobolev.SchwartzGraph
public import LeanSolid.Elastostatics.Sobolev.EuclideanCoordinates
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Real Cartesian graphs from complex Fourier coordinates -/

@[expose] public section

namespace LeanSolid.Elastostatics.Eshelby

open LeanSolid.Math MeasureTheory Filter
open scoped SchwartzMap LineDeriv Topology FourierTransform

local notation "E" => EuclideanSpace ℝ (Fin 3)

/-- Pull an `L²` field into the library's Cartesian coordinates and take
its real part. Both operations are continuous real-linear maps. -/
noncomputable def realCartesianL2 : Lp ℂ 2 (volume : Measure E) →L[ℝ] Sobolev.L2 3 :=
  (Lp.compMeasurePreservingₗᵢ ℝ (WithLp.toLp 2 : Vector 3 → E)
    (PiLp.volume_preserving_toLp (Fin 3))).toContinuousLinearMap.comp
    (Complex.reCLM.compLpL 2 volume)

/-- The same real Cartesian operation in Schwartz space. -/
noncomputable def realCartesianSchwartz (a : 𝓢(E, ℂ)) : 𝓢(Vector 3, ℝ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℝ Sobolev.Domain.coordinates.symm
    (a.postcompCLM Complex.reCLM)

theorem realCartesianL2_ae (a : Lp ℂ 2 (volume : Measure E)) :
    (fun x => realCartesianL2 a x) =ᵐ[volume]
      fun x => (a (WithLp.toLp 2 x)).re := by
  have h1 := Lp.coeFn_compMeasurePreserving (Complex.reCLM.compLpL 2 volume a)
    (PiLp.volume_preserving_toLp (Fin 3))
  have h2 := ContinuousLinearMap.coeFn_compLpL Complex.reCLM a
  filter_upwards [h1, (PiLp.volume_preserving_toLp (Fin 3)).quasiMeasurePreserving.ae h2]
    with x hx hy
  change (Lp.compMeasurePreserving (WithLp.toLp 2) (PiLp.volume_preserving_toLp (Fin 3))
    (Complex.reCLM.compLpL 2 volume a)) x = _
  rw [hx, Function.comp_apply, hy]
  rfl

theorem realCartesianL2_schwartz (a : 𝓢(E, ℂ)) :
    realCartesianL2 (a.toLp 2 volume) = (realCartesianSchwartz a).toLp 2 volume := by
  apply Lp.ext
  filter_upwards [realCartesianL2_ae (a.toLp 2 volume),
    (PiLp.volume_preserving_toLp (Fin 3)).quasiMeasurePreserving.ae (a.coeFn_toLp 2 volume),
    (realCartesianSchwartz a).coeFn_toLp 2 volume] with x hx hy hz
  rw [hx, hy, hz]
  simp [realCartesianSchwartz, Sobolev.Domain.coordinates_symm_apply, SchwartzMap.postcompCLM_apply]

theorem lineDeriv_realCartesianSchwartz (a : 𝓢(E, ℂ)) (k : Fin 3) :
    ∂_{(Pi.single k (1 : ℝ) : Vector 3)} (realCartesianSchwartz a) =
      realCartesianSchwartz (∂_{EuclideanSpace.single k (1 : ℝ)} a) := by
  unfold realCartesianSchwartz
  rw [SchwartzMap.lineDerivOp_compCLMOfContinuousLinearEquiv]
  have hm : Sobolev.Domain.coordinates.symm (Pi.single k (1 : ℝ)) = EuclideanSpace.single k 1 := by
    rw [Sobolev.Domain.coordinates_symm_apply]
    exact PiLp.toLp_single (p := 2) (β := fun _ : Fin 3 => ℝ) k 1
  rw [hm]
  congr 1
  ext x
  simp only [SchwartzMap.lineDerivOp_apply_eq_fderiv, SchwartzMap.postcompCLM_apply]
  have ha : Differentiable ℝ (a : E → ℂ) := (a.smooth 1).differentiable one_ne_zero
  exact congrArg (fun D : E →L[ℝ] ℝ => D (EuclideanSpace.single k 1))
    ((Complex.reCLM.hasFDerivAt.comp x (ha x).hasFDerivAt).fderiv)

/-- Express Fourier stress equilibrium on real Schwartz tests in the
Cartesian coordinates used by the Sobolev graph. -/
theorem sum_integral_lineDeriv_mul_realCartesianL2_eq_zero
    (s : Fin 3 → Lp ℂ 2 (volume : Measure E))
    (hs : ∀ᵐ x : E ∂volume, ∑ k, (x k : ℂ) * s k x = 0)
    (φ : 𝓢(Vector 3, ℝ)) :
    (∑ k, ∫ x, (∂_{(Pi.single k (1 : ℝ) : Vector 3)} φ) x *
      realCartesianL2 (𝓕⁻ (s k)) x) = 0 := by
  let c : E ≃L[ℝ] Vector 3 := Sobolev.Domain.coordinates
  let ψ := SchwartzMap.compCLMOfContinuousLinearEquiv ℝ c φ
  have h := sum_integral_lineDeriv_mul_re_fourierInv_eq_zero s hs ψ
  calc
    _ = (∑ k : Fin 3, ∫ x : E,
        (∂_{EuclideanSpace.single k (1 : ℝ)} ψ) x * ((𝓕⁻ (s k)) x).re : ℝ) := by
      apply Finset.sum_congr rfl
      intro k _
      have hk : c (EuclideanSpace.single k (1 : ℝ)) = Pi.single k 1 := by
        simp [c, Sobolev.Domain.coordinates_apply, EuclideanSpace.single]
      let g (x : E) := (∂_{EuclideanSpace.single k (1 : ℝ)} ψ) x * ((𝓕⁻ (s k)) x).re
      have he : MeasurableEmbedding (WithLp.toLp 2 : Vector 3 → E) := by
        have hc : (⇑c.symm : Vector 3 → E) = WithLp.toLp 2 :=
          funext Sobolev.Domain.coordinates_symm_apply
        rw [← hc]
        exact c.symm.toHomeomorph.measurableEmbedding
      change _ = ∫ x, g x
      rw [← (PiLp.volume_preserving_toLp (Fin 3)).integral_comp he g]
      apply integral_congr_ae
      filter_upwards [realCartesianL2_ae (𝓕⁻ (s k))] with x hx
      rw [hx]
      congr 1
      simp [ψ, SchwartzMap.lineDerivOp_compCLMOfContinuousLinearEquiv, hk, c,
        Sobolev.Domain.coordinates_apply]
    _ = 0 := h

/-- Assemble a pair of real Cartesian `L²` displacement and gradient arrays. -/
noncomputable def realCartesianGraph (u : Fin 3 → Lp ℂ 2 (volume : Measure E))
    (v : Fin 3 → Fin 3 → Lp ℂ 2 (volume : Measure E)) : Sobolev.G 3 :=
  WithLp.toLp 2 (WithLp.toLp 2 fun j => realCartesianL2 (u j),
    WithLp.toLp 2 fun j => WithLp.toLp 2 fun k => realCartesianL2 (v j k))

/-- A simultaneous Schwartz approximation puts the real coordinate pairs
in the whole-space Sobolev graph. -/
theorem realCartesianGraph_mem_of_schwartz_approx
    (u : Fin 3 → Lp ℂ 2 (volume : Measure E)) (v : Fin 3 → Fin 3 → Lp ℂ 2 (volume : Measure E))
    (C : ℝ) (hA : ∀ ε : ℝ, 0 < ε → ∃ a : Fin 3 → 𝓢(E, ℂ),
      (∀ j, ‖u j - (a j).toLp 2 volume‖ ≤ ε) ∧
      ∀ j k, ‖v j k - (∂_{EuclideanSpace.single k (1 : ℝ)} (a j)).toLp 2 volume‖ ≤ C * ε) :
    realCartesianGraph u v ∈ Sobolev.H10 (Set.univ : Set (Vector 3)) := by
  let ε (t : ℕ) : ℝ := 1 / ((t : ℝ) + 1)
  have hε : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hε' : Tendsto (fun t => C * ε t) atTop (𝓝 0) := by
    simpa only [mul_zero] using hε.const_mul C
  choose a ha using fun t : ℕ => hA (ε t) (by dsimp [ε]; positivity)
  have hU (j : Fin 3) : Tendsto (fun t => (a t j).toLp 2 volume) atTop (𝓝 (u j)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine squeeze_zero (fun _ => norm_nonneg _) (fun t => ?_) hε
    simpa only [norm_sub_rev] using (ha t).1 j
  have hV (j k : Fin 3) :
      Tendsto (fun t => (∂_{EuclideanSpace.single k (1 : ℝ)} (a t j)).toLp 2 volume)
        atTop (𝓝 (v j k)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine squeeze_zero (fun _ => norm_nonneg _) (fun t => ?_) hε'
    simpa only [norm_sub_rev] using (ha t).2 j k
  have hU' : Tendsto (fun t => (WithLp.toLp 2 fun j =>
      (realCartesianSchwartz (a t j)).toLp 2 volume : Sobolev.Vec 3)) atTop
        (𝓝 (WithLp.toLp 2 fun j => realCartesianL2 (u j))) := by
    simp only [← realCartesianL2_schwartz]
    exact (PiLp.continuous_toLp 2 _).continuousAt.tendsto.comp
      (tendsto_pi_nhds.mpr fun j => realCartesianL2.continuous.continuousAt.tendsto.comp (hU j))
  have hV' : Tendsto (fun t => (WithLp.toLp 2 fun j => WithLp.toLp 2 fun k =>
      (∂_{(Pi.single k (1 : ℝ) : Vector 3)} (realCartesianSchwartz (a t j))).toLp 2 volume : Sobolev.Mat 3))
      atTop (𝓝 (WithLp.toLp 2 fun j => WithLp.toLp 2 fun k => realCartesianL2 (v j k))) := by
    simp only [lineDeriv_realCartesianSchwartz, ← realCartesianL2_schwartz]
    exact (PiLp.continuous_toLp 2 _).continuousAt.tendsto.comp
      (tendsto_pi_nhds.mpr fun j => (PiLp.continuous_toLp 2 _).continuousAt.tendsto.comp
        (tendsto_pi_nhds.mpr fun k => realCartesianL2.continuous.continuousAt.tendsto.comp (hV j k)))
  have hlim : Tendsto (fun t => Sobolev.schwartzGraph (fun j => realCartesianSchwartz (a t j)))
      atTop (𝓝 (realCartesianGraph u v)) :=
    (WithLp.prod_continuous_toLp 2 _ _).continuousAt.tendsto.comp (hU'.prodMk_nhds hV')
  exact (Sobolev.isClosed_H10 _).mem_of_tendsto hlim
    (Eventually.of_forall fun _ => Sobolev.schwartzGraph_mem_H10 _)

/-- Inverse acoustic displacement and its gradient as a real Cartesian
whole-space Sobolev graph for square-integrable, integrable support data. -/
noncomputable def displacementFourierGraph (lam mu : ℝ) (τ : Tensor 3)
    (hμ : mu ≠ 0) (hLong : lam + 2 * mu ≠ 0)
    {f : E → ℂ} (h₁ : Integrable f) (h₂ : MemLp f 2 volume) : Sobolev.G 3 :=
  realCartesianGraph
    (fun j => 𝓕⁻ ((memLp_displacementSpectrum lam mu τ hμ hLong j h₁ h₂).toLp
      (displacementSpectrum lam mu τ f j)))
    (fun j k => 𝓕⁻ ((memLp_gradientSpectrum lam mu τ hμ hLong j k h₁ h₂).toLp
      (gradientSpectrum lam mu τ f j k)))

theorem displacementFourierGraph_mem_H10 (lam mu : ℝ) (τ : Tensor 3)
    (hμ : mu ≠ 0) (hLong : lam + 2 * mu ≠ 0)
    {f : E → ℂ} (h₁ : Integrable f) (h₂ : MemLp f 2 volume) :
    displacementFourierGraph lam mu τ hμ hLong h₁ h₂ ∈ Sobolev.H10 (Set.univ : Set (Vector 3)) := by
  unfold displacementFourierGraph
  apply realCartesianGraph_mem_of_schwartz_approx _ _ ‖(2 * Real.pi * Complex.I : ℂ)‖
  intro ε hε
  have hA (j : Fin 3) := exists_schwartz_approx_inverseGraph
    (measurable_displacementSpectrum lam mu τ hμ hLong j h₁)
    (memLp_displacementSpectrum_fourierGraphMeasure lam mu τ hμ hLong j h₁ h₂)
    (memLp_displacementSpectrum lam mu τ hμ hLong j h₁ h₂)
    (fun k => memLp_gradientSpectrum lam mu τ hμ hLong j k h₁ h₂)
    (fun k x => by
      rw [gradientSpectrum_eq_fourierDerivative, Complex.real_smul, mul_assoc]) hε
  choose a ha using hA
  exact ⟨a, fun j => (ha j).1, fun j k => (ha j).2 k⟩

/-- Physical stress components obtained from the inverse stress spectrum. -/
noncomputable def realCartesianFourierStress (lam mu : ℝ) (τ : Tensor 3)
    (hμ : mu ≠ 0) (hLong : lam + 2 * mu ≠ 0)
    {f : E → ℂ} (h₁ : Integrable f) (h₂ : MemLp f 2 volume) (j k : Fin 3) :
    Sobolev.L2 3 :=
  realCartesianL2 (𝓕⁻ ((memLp_stressSpectrum lam mu τ hμ hLong j k h₁ h₂).toLp
    (stressSpectrum lam mu τ f j k)))

/-- The real Cartesian stress is the pointwise Lamé law in component
`L²` spaces, with the prescribed polarization subtracted. -/
theorem realCartesianFourierStress_eq (lam mu : ℝ) (τ : Tensor 3)
    (hμ : mu ≠ 0) (hLong : lam + 2 * mu ≠ 0)
    {f : E → ℂ} (h₁ : Integrable f) (h₂ : MemLp f 2 volume) (j k : Fin 3) :
    let D := (displacementFourierGraph lam mu τ hμ hLong h₁ h₂).ofLp.2
    realCartesianFourierStress lam mu τ hμ hLong h₁ h₂ j k =
      (lam * (1 : Tensor 3) j k) • (∑ l, (D.ofLp l).ofLp l) +
        mu • ((D.ofLp j).ofLp k + (D.ofLp k).ofLp j) -
        τ j k • realCartesianL2 (h₂.toLp f) := by
  dsimp only
  unfold realCartesianFourierStress
  rw [inverseStressSpectrum_eq lam mu τ hμ hLong h₁ h₂ j k]
  have hsmul (r : ℝ) (v : Lp ℂ 2 (volume : Measure E)) :
      (r : ℂ) • v = r • v := algebraMap_smul ℂ r v
  simp only [hsmul, map_sub, map_add, map_smul, map_sum]
  rfl

/-- The real Cartesian stress annihilates the gradient of each scalar
Schwartz test, row by row. -/
theorem realCartesianFourierStress_test (lam mu : ℝ) (τ : Tensor 3)
    (hμ : mu ≠ 0) (hLong : lam + 2 * mu ≠ 0)
    {f : E → ℂ} (h₁ : Integrable f) (h₂ : MemLp f 2 volume) (j : Fin 3)
    (φ : 𝓢(Vector 3, ℝ)) :
    (∑ k, ∫ x, (∂_{(Pi.single k (1 : ℝ) : Vector 3)} φ) x *
      realCartesianFourierStress lam mu τ hμ hLong h₁ h₂ j k x) = 0 := by
  unfold realCartesianFourierStress
  apply sum_integral_lineDeriv_mul_realCartesianL2_eq_zero
  have h (k : Fin 3) := (memLp_stressSpectrum lam mu τ hμ hLong j k h₁ h₂).coeFn_toLp
  filter_upwards [ae_all_iff.mpr h] with x hx
  simpa only [hx] using sum_mul_stressSpectrum_eq_zero lam mu τ hμ hLong f j x

/-- Real inverse stress gives zero virtual work on every whole-space
Sobolev displacement. -/
theorem realCartesianFourierStress_virtualWork (lam mu : ℝ) (τ : Tensor 3)
    (hμ : mu ≠ 0) (hLong : lam + 2 * mu ≠ 0)
    {f : E → ℂ} (h₁ : Integrable f) (h₂ : MemLp f 2 volume)
    {V : Sobolev.G 3} (hV : V ∈ Sobolev.H10 (Set.univ : Set (Vector 3))) :
    let S : Sobolev.Mat 3 := WithLp.toLp 2 fun j => WithLp.toLp 2
      (realCartesianFourierStress lam mu τ hμ hLong h₁ h₂ j)
    inner ℝ (Sobolev.grad V) S = 0 := by
  intro S
  let F (W : Sobolev.G 3) : ℝ := inner ℝ (Sobolev.grad W) S
  have hF : Continuous F := Sobolev.grad.continuous.inner continuous_const
  have hclosed : IsClosed {W | F W = 0} := isClosed_eq hF continuous_const
  have hmem : V ∈ closure (Set.range (Sobolev.schwartzGraph (n := 3))) := by
    rwa [Sobolev.closure_range_schwartzGraph]
  refine closure_minimal ?_ hclosed hmem
  · rintro _ ⟨w, rfl⟩
    change inner ℝ (Sobolev.grad (Sobolev.schwartzGraph w)) S = 0
    simp only [PiLp.inner_apply]
    apply Finset.sum_eq_zero
    intro j _
    rw [← realCartesianFourierStress_test lam mu τ hμ hLong h₁ h₂ j (w j)]
    apply Finset.sum_congr rfl
    intro k _
    let d := ∂_{(Pi.single k (1 : ℝ) : Vector 3)} (w j)
    change inner ℝ (d.toLp 2 volume) (realCartesianFourierStress lam mu τ hμ hLong h₁ h₂ j k) = _
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [d.coeFn_toLp 2 volume] with x hx
    rw [hx, real_inner_comm]
    rfl

/-- A symmetric stress has the same virtual work on the gradient and on
the infinitesimal strain. -/
theorem inner_strain_eq_inner_grad_of_symmetric {n : ℕ} (V : Sobolev.G n)
    (S : Sobolev.Mat n) (hS : ∀ j k, S j k = S k j) :
    inner ℝ (Sobolev.strain V) S = inner ℝ (Sobolev.grad V) S := by
  simp only [PiLp.inner_apply, Sobolev.strain_apply, real_inner_smul_left, inner_add_left,
    Finset.sum_add_distrib, mul_add]
  have hswap : (∑ j, ∑ k, (1 / 2 : ℝ) * inner ℝ (Sobolev.grad V k j) (S j k)) =
      ∑ j, ∑ k, (1 / 2 : ℝ) * inner ℝ (Sobolev.grad V j k) (S j k) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => by rw [hS k j]
  rw [hswap]
  simp only [← Finset.mul_sum]
  ring

/-- For symmetric polarization the inverse stress annihilates the
infinitesimal strain of every whole-space Sobolev test. -/
theorem realCartesianFourierStress_strain_work (lam mu : ℝ) (τ : Tensor 3)
    (hτ : τ.transpose = τ) (hμ : mu ≠ 0) (hLong : lam + 2 * mu ≠ 0)
    {f : E → ℂ} (h₁ : Integrable f) (h₂ : MemLp f 2 volume)
    {V : Sobolev.G 3} (hV : V ∈ Sobolev.H10 (Set.univ : Set (Vector 3))) :
    let S : Sobolev.Mat 3 := WithLp.toLp 2 fun j => WithLp.toLp 2
      (realCartesianFourierStress lam mu τ hμ hLong h₁ h₂ j)
    inner ℝ (Sobolev.strain V) S = 0 := by
  intro S
  rw [inner_strain_eq_inner_grad_of_symmetric V S]
  · exact realCartesianFourierStress_virtualWork lam mu τ hμ hLong h₁ h₂ hV
  · intro j k
    change realCartesianFourierStress lam mu τ hμ hLong h₁ h₂ j k =
      realCartesianFourierStress lam mu τ hμ hLong h₁ h₂ k j
    have hτjk : τ k j = τ j k := congrFun (congrFun hτ j) k
    have hij : (1 : Tensor 3) k j = (1 : Tensor 3) j k := by
      simp [Matrix.one_apply, eq_comm]
    simp only [realCartesianFourierStress_eq, hτjk, hij, add_comm]

end LeanSolid.Elastostatics.Eshelby
