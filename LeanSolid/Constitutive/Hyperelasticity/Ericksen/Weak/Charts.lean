module

public import LeanSolid.Constitutive.Hyperelasticity.Ericksen.Weak.Reference
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import LeanSolid.ContinuumMechanics.Theorems
public import Mathlib.MeasureTheory.Function.Jacobian
public import LeanSolid.Constitutive.Hyperelasticity.Ericksen.Spatial.Universal

/-! C¹ inverse charts and continuity of the spatial constitutive quantities. -/

@[expose] public section

noncomputable section
namespace LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial

open LeanSolid.Math LeanSolid.ContinuumMechanics
open LeanSolid.ContinuumMechanics.Hyperelasticity
open Spatial.Representation Spatial.Representation.Finite
open Filter Set MeasureTheory TopologicalSpace
open scoped ContDiff Matrix.Norms.Operator Topology Matrix Distributions

variable {Ω U : Set V} {χ ψ : V → V} {X : V}

private theorem derivative_equiv_c1 (ho : IsOpen Ω) (hχ : IsDeformationC1On Ω χ) (hx : X ∈ Ω) :
    ∃ L : V ≃L[ℝ] V, HasFDerivAt χ (L : V →L[ℝ] V) X := by
  have hd := (hχ.1.contDiffAt (ho.mem_nhds hx)).differentiableAt (by norm_num)
  let A := (fderiv ℝ χ X).toLinearMap
  have hF : IsUnit (deformationGradient χ X) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (hχ.2 X hx).ne')
  rw [deformationGradient_eq_toMatrix hd] at hF
  have hi : Function.Injective A := by
    intro u v he
    apply Matrix.mulVec_injective_of_isUnit hF
    simpa only [LinearMap.toMatrix'_mulVec] using he
  let L := LinearEquiv.ofBijective A ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩
  exact ⟨L.toContinuousLinearEquiv, hd.hasFDerivAt⟩

private theorem image_nhds_c1 (ho : IsOpen Ω) (hχ : IsDeformationC1On Ω χ) (hx : X ∈ Ω) :
    map χ (𝓝 X) = 𝓝 (χ X) := by
  obtain ⟨L, hL⟩ := derivative_equiv_c1 ho hχ hx
  have hd := hχ.1.contDiffAt (ho.mem_nhds hx)
  exact (hd.toOpenPartialHomeomorph χ hL (by norm_num)).map_nhds_eq
    (hd.mem_toOpenPartialHomeomorph_source hL (by norm_num))

theorem inverse_chart_c1_of_injOn {Ω : Set V} {χ : V → V}
    (ho : IsOpen Ω) (hχ : IsDeformationC1On Ω χ) (hi : Set.InjOn χ Ω) :
    IsInverseChartC1 Ω χ (Function.invFunOn χ Ω) := by
  have hi' := hi.leftInvOn_invFunOn
  refine ⟨ho, ?_, ⟨hi', ?_⟩, ?_⟩
  · apply isOpen_iff_mem_nhds.mpr
    rintro _ ⟨Y, hy, rfl⟩
    rw [← image_nhds_c1 ho hχ hy]
    exact image_mem_map (ho.mem_nhds hy)
  · rintro _ ⟨Y, hy, rfl⟩
    rw [hi' hy]
  · rintro _ ⟨Y, hy, rfl⟩
    obtain ⟨L, hL⟩ := derivative_equiv_c1 ho hχ hy
    have hd := hχ.1.contDiffAt (ho.mem_nhds hy)
    let e := hd.toOpenPartialHomeomorph χ hL (by norm_num)
    apply ContDiffAt.contDiffWithinAt
    apply (hd.to_localInverse hL (by norm_num)).congr_of_eventuallyEq
    rw [Filter.EventuallyEq, ← image_nhds_c1 ho hχ hy, eventually_map]
    have he : Y ∈ e.source := hd.mem_toOpenPartialHomeomorph_source hL (by norm_num)
    filter_upwards [ho.mem_nhds hy, e.open_source.mem_nhds he] with Z hz hez
    exact (hi' hz).trans (e.left_inv hez).symm

theorem inverse_cover_c1 {Ω : Set V} {χ : V → V}
    (ho : IsOpen Ω) (hχ : IsDeformationC1On Ω χ) :
    ∀ X ∈ Ω, ∃ (U : Set V) (ψ : V → V), U ⊆ Ω ∧ X ∈ U ∧ IsInverseChartC1 U χ ψ := by
  intro Y hy
  obtain ⟨L, hL⟩ := derivative_equiv_c1 ho hχ hy
  have hd := hχ.1.contDiffAt (ho.mem_nhds hy)
  let e := hd.toOpenPartialHomeomorph χ hL (by norm_num)
  let S := Ω ∩ e.source
  have hs : S ⊆ Ω := Set.inter_subset_left
  have hi : Set.InjOn χ S := e.injOn.mono Set.inter_subset_right
  refine ⟨S, Function.invFunOn χ S, hs, ⟨hy, hd.mem_toOpenPartialHomeomorph_source hL (by norm_num)⟩, ?_⟩
  exact inverse_chart_c1_of_injOn (ho.inter e.open_source)
    ⟨hχ.1.mono hs, fun Z hz => hχ.2 Z (hs hz)⟩ hi

theorem inverse_gradient_c1 {U : Set V} {χ ψ : V → V} {X : V}
    (hχ : IsDeformationC1On U χ) (hp : IsInverseChartC1 U χ ψ) (hx : X ∈ U) :
    deformationGradient ψ (χ X) = (deformationGradient χ X)⁻¹ := by
  have hd := (hχ.1.contDiffAt (hp.1.mem_nhds hx)).differentiableAt (by norm_num)
  have he := (hp.2.2.2.contDiffAt (hp.2.1.mem_nhds
    (Set.mem_image_of_mem χ hx))).differentiableAt (by norm_num)
  symm
  apply Matrix.inv_eq_left_inv
  rw [← deformationGradient_comp hd he, ← deformationGradient_id X]
  have heq : ψ ∘ χ =ᶠ[𝓝 X] id :=
    Filter.eventually_of_mem (hp.1.mem_nhds hx) (fun _ hy => hp.2.2.1.1 hy)
  rw [deformationGradient_eq_toMatrix (he.comp X hd),
    deformationGradient_eq_toMatrix differentiableAt_id, heq.fderiv_eq]

theorem metric_at_image_c1 (hχ : IsDeformationC1On U χ) (hp : IsInverseChartC1 U χ ψ)
    (hx : X ∈ U) :
    spatialMetric ψ (χ X) = (leftCauchyGreen (deformationGradient χ X))⁻¹ := by
  rw [spatialMetric, inverse_gradient_c1 hχ hp hx, rivlin_inverse_metric]

theorem metric_continuous_of_chart_c1 {U : Set V} {χ ψ : V → V}
    (hχ : IsDeformationC1On U χ) (hp : IsInverseChartC1 U χ ψ) :
    ContinuousOn (spatialMetric ψ) (χ '' U) ∧
      ∀ x ∈ χ '' U, (spatialMetric ψ x).PosDef := by
  constructor
  · have hψ : ContinuousOn (deformationGradient ψ) (χ '' U) :=
      (deformationGradient_contDiffOn_succ (n := 0) hp.2.1 (by simpa using hp.2.2.2)).continuousOn
    exact (continuous_id.matrix_transpose.comp_continuousOn hψ).mul hψ
  · rintro _ ⟨Y, hy, rfl⟩
    rw [metric_at_image_c1 hχ hp hy]
    exact (leftCauchyGreen_posDef _ (hχ.2 Y hy).ne').inv

private theorem continuous_adjugate : Continuous (Matrix.adjugate : Mat → Mat) := by
  apply continuous_matrix
  intro i j
  exact (show Differentiable ℝ (fun a : Mat => a.adjugate i j) from
    fun a => adjugate_diff (a := fun A : Mat => A)
      (fun k l => (Reconstruction.entry k l).differentiableAt) i j).continuous

private theorem continuous_fluxCoeff (n : Fin 3) : Continuous (fun a : Mat => fluxCoeff a n) := by
  have hρ : Continuous (densityRatio : Mat → ℝ) := Real.continuous_sqrt.comp
    ((continuous_apply 2).comp smooth_invariants.continuous)
  have htrace : Continuous (fun a : Mat => a.trace) :=
    (continuous_apply 0).comp smooth_invariants.continuous
  have hadj : Continuous (fun a : Mat => a.adjugate.transpose) :=
    continuous_adjugate.matrix_transpose
  have hg : Continuous (fun a : Mat => invariantGradient a (Pi.single n 1)) := by
    unfold invariantGradient
    exact (continuous_const.add
      (((htrace.smul (continuous_const (y := (1 : Mat)))).sub continuous_id.matrix_transpose).const_smul
        ((Pi.single n 1 : V) 1))).add (hadj.const_smul ((Pi.single n 1 : V) 2))
  exact hρ.smul (hg.mul continuous_id)

theorem spatialStress_continuous_of_spatialLaw_one {D : Set V} {c : V → Mat} {W : V → ℝ}
    (hc : ContinuousOn c D) (hp : ∀ x ∈ D, (c x).PosDef) (hw : SpatialLaw 1 W) :
    ContinuousOn (spatialStress W c) D := by
  have hpartial (n : Fin 3) : ContinuousOn (fun x => partialDeriv W n (principalInvariants (c x))) D := by
    intro x hx
    have hd : ContinuousAt (partialDeriv W n) (principalInvariants (c x)) :=
      (((hw.at_metric (hp x hx)).fderiv_right (m := 0) (by simp)).clm_apply
        (contDiffAt_const (c := (Pi.single n 1 : V)))).continuousAt
    exact hd.comp_continuousWithinAt (f := principalInvariants ∘ c) (g := partialDeriv W n)
      ((smooth_invariants.continuous.comp_continuousOn hc) x hx)
  have hsum : ContinuousOn (fun x => ∑ n : Fin 3,
      partialDeriv W n (principalInvariants (c x)) • fluxCoeff (c x) n) D :=
    continuousOn_finsetSum _ fun n _ => (hpartial n).smul ((continuous_fluxCoeff n).comp_continuousOn hc)
  exact (hsum.const_smul (-2 : ℝ)).congr
    (fun x hx => stress_c1 (hp x hx) hw)

private theorem test_comp_of_inverse {U D : Opens V} {f g : V → V}
    (hf : ContDiffOn ℝ 1 f U) (hfg : Set.LeftInvOn g f U)
    (hg : ContinuousOn g D) (hgU : Set.MapsTo g D U)
    (v : 𝓓^{1}(D, V)) :
    ∃ w : 𝓓^{1}(U, V), Set.EqOn (w : V → V) (v ∘ f) U := by
  let w := (U : Set V).indicator (v ∘ f)
  let K := g '' tsupport v
  have hK : IsCompact K := v.hasCompactSupport.isCompact.image_of_continuousOn (hg.mono v.tsupport_subset)
  have hKU : K ⊆ U := by
    rintro _ ⟨z, hz, rfl⟩
    exact hgU (v.tsupport_subset hz)
  have hw : tsupport w ⊆ K := by
    refine closure_minimal (Function.support_subset_iff'.mpr fun x hx => ?_) hK.isClosed
    by_cases hxU : x ∈ (U : Set V)
    · rw [show w x = v (f x) from Set.indicator_of_mem hxU _]
      by_contra hne
      exact hx ⟨f x, subset_tsupport _ hne, hfg hxU⟩
    · exact Set.indicator_of_notMem hxU _
  have hc : ContDiff ℝ 1 w := contDiff_iff_contDiffAt.mpr fun x => by
    by_cases h : x ∈ (U : Set V)
    · exact (v.contDiff.contDiffAt.comp x (hf.contDiffAt (U.isOpen.mem_nhds h))).congr_of_eventuallyEq
        (eventually_of_mem (U.isOpen.mem_nhds h) fun _ h' => Set.indicator_of_mem h' _)
    · have hx : x ∉ tsupport w := fun h' => h (hKU (hw h'))
      exact (contDiffAt_const (c := (0 : V))).congr_of_eventuallyEq
        (notMem_tsupport_iff_eventuallyEq.mp hx)
  exact ⟨⟨w, hc, hK.of_isClosed_subset isClosed_closure hw, hw.trans hKU⟩,
    fun _ hx => Set.indicator_of_mem hx _⟩

private theorem contract_firstPiola_mul (F σ B : Mat) :
    contract (firstPiola F σ) (B * F) = jacobian F * contract σ B := by
  calc
    _ = contract (firstPiola F σ * F.transpose) B := by
      simp only [LeanSolid.Math.contract_eq_trace_mul_transpose, Matrix.transpose_mul, Matrix.mul_assoc]
    _ = _ := by rw [firstPiola_mul_transpose, contract_smul_left]

private theorem piola_test_integral {U : Set V} {χ ψ v w : V → V}
    {τ : V → Mat}
    (hχ : IsDeformationC1On U χ) (hp : IsInverseChartC1 U χ ψ)
    (hw : Differentiable ℝ w) (he : Set.EqOn v (w ∘ χ) U) :
    (∫ X in U, contract (firstPiola (deformationGradient χ X) (τ (χ X)))
      (deformationGradient v X)) = ∫ x in χ '' U, contract (τ x) (deformationGradient w x) := by
  have hd (X : V) (hx : X ∈ U) : DifferentiableAt ℝ χ X :=
    (hχ.1.contDiffAt (hp.1.mem_nhds hx)).differentiableAt (by simp)
  rw [integral_image_eq_integral_abs_det_fderiv_smul (volume : Measure V) hp.1.measurableSet
    (fun X hx => ((hd X hx).hasFDerivAt).hasFDerivWithinAt) hp.2.2.1.1.injOn]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) hp.1.measurableSet] with X hx
  have hgrad : deformationGradient v X = deformationGradient w (χ X) * deformationGradient χ X := by
    have hloc : v =ᶠ[𝓝 X] w ∘ χ := eventually_of_mem (hp.1.mem_nhds hx) fun _ h => he h
    rw [gradient_congr hloc, deformationGradient_comp (hd X hx) (hw (χ X))]
  have hdet : (fderiv ℝ χ X).det = jacobian (deformationGradient χ X) := by
    rw [jacobian, deformationGradient_eq_toMatrix (hd X hx), LinearMap.det_toMatrix']
  rw [hgrad, contract_firstPiola_mul, hdet, abs_of_pos (hχ.2 X hx), smul_eq_mul]

/-- First Piola pullback preserves distributional force balance on a C¹ inverse chart. -/
theorem weak_piola_iff {U : Set V} {χ ψ : V → V} {σ : V → Mat}
    (hχ : IsDeformationC1On U χ) (hp : IsInverseChartC1 U χ ψ)
    (hσ : ContinuousOn σ (χ '' U)) :
    IsWeakBalanceOn U (fun X => firstPiola (deformationGradient χ X) (σ (χ X))) ↔
      IsWeakBalanceOn (χ '' U) σ := by
  let P (X : V) := firstPiola (deformationGradient χ X) (σ (χ X))
  have hF : ContinuousOn (deformationGradient χ) U :=
    (deformationGradient_contDiffOn_succ (n := 0) hp.1 (by simpa using hχ.1)).continuousOn
  have hP : ContinuousOn P U := (hσ.comp hχ.1.continuousOn (fun _ hx => Set.mem_image_of_mem χ hx)).mul
    ((continuous_adjugate.matrix_transpose).comp_continuousOn hF)
  rw [weak_balance_iff_c1_tests hp.1 (weak_stress_locallyIntegrable hp.1 hP),
    weak_balance_iff_c1_tests hp.2.1 (weak_stress_locallyIntegrable hp.2.1 hσ)]
  constructor
  · intro h w
    have hmaps : Set.MapsTo ψ (χ '' U) U := by
      rintro _ ⟨X, hx, rfl⟩
      simpa only [hp.2.2.1.1 hx] using hx
    obtain ⟨v, hv⟩ := test_comp_of_inverse (U := ⟨U, hp.1⟩) hχ.1 hp.2.2.1.1 hp.2.2.2.continuousOn hmaps w
    rw [← piola_test_integral hχ hp (w.contDiff.differentiable (by simp)) hv]
    exact h v
  · intro h v
    obtain ⟨w, hw⟩ := test_comp_of_inverse (U := ⟨χ '' U, hp.2.1⟩) hp.2.2.2 hp.2.2.1.2 hχ.1.continuousOn
      (fun X hx => Set.mem_image_of_mem χ hx) v
    have hv : Set.EqOn (v : V → V) (w ∘ χ) U := by
      intro X hx
      have hh := hw (Set.mem_image_of_mem χ hx)
      change w (χ X) = v (ψ (χ X)) at hh
      simpa only [Function.comp_apply, hp.2.2.1.1 hx] using hh.symm
    rw [piola_test_integral hχ hp (w.contDiff.differentiable (by simp)) hv]
    exact h w

private theorem piola_pullback_of_chart_c1 {U : Set V} {χ ψ : V → V} {W : V → ℝ} {X : V}
    (hχ : IsDeformationC1On U χ) (hp : IsInverseChartC1 U χ ψ)
    (hw : SpatialLaw 1 W) (hx : X ∈ U) :
    piolaField (W ∘ reciprocalTriple) χ X =
      firstPiola (deformationGradient χ X) (spatialStress W (spatialMetric ψ) (χ X)) := by
  have hj := (hχ.2 X hx).ne'
  rw [spatialStress, metric_at_image_c1 hχ hp hx, stress_transform_c1 (hχ.2 X hx) hw,
    piolaField, firstPiola, cauchyFromPiola, Matrix.smul_mul, Matrix.mul_assoc,
    ← Matrix.transpose_mul, Matrix.adjugate_mul, Matrix.transpose_smul, Matrix.transpose_one,
    Matrix.mul_smul, mul_one, smul_smul,
    show (deformationGradient χ X).det = jacobian (deformationGradient χ X) by rfl,
    inv_mul_cancel₀ hj, one_smul]

theorem weak_equilibrium_iff_of_chart_c1 {U : Set V} {χ ψ : V → V} {W : V → ℝ}
    (hχ : IsDeformationC1On U χ) (hp : IsInverseChartC1 U χ ψ) (hw : SpatialLaw 2 W) :
    IsWeakBalanceOn U (piolaField (W ∘ reciprocalTriple) χ) ↔
      IsWeakBalanceOn (χ '' U) (spatialStress W (spatialMetric ψ)) := by
  have h := hw.lower (by decide : 1 ≤ 2)
  have hm := metric_continuous_of_chart_c1 hχ hp
  exact (weak_balance_congr (fun X hx => piola_pullback_of_chart_c1 hχ hp h hx)).trans
    (weak_piola_iff hχ hp (spatialStress_continuous_of_spatialLaw_one hm.1 hm.2 h))

theorem weak_material_equilibrium_iff_of_chart_c1 {U : Set V} {χ ψ : V → V} {W : V → ℝ}
    (hχ : IsDeformationC1On U χ) (hp : IsInverseChartC1 U χ ψ) (hw : MaterialLaw 2 W) :
    IsWeakBalanceOn U (piolaField W χ) ↔
      IsWeakBalanceOn (χ '' U)
        (spatialStress (W ∘ reciprocalTriple) (spatialMetric ψ)) := by
  have he := weak_equilibrium_iff_of_chart_c1 hχ hp ((material_energy_iff_c2 W).mp hw)
  have hs : Set.EqOn (piolaField ((W ∘ reciprocalTriple) ∘ reciprocalTriple) χ)
      (piolaField W χ) U := fun X hx => piola_twice W (hχ.2 X hx)
  exact (weak_balance_congr hs).symm.trans he

theorem weak_universal_c2_iff_spatial_of_chart_c1 {U : Set V} {χ ψ : V → V}
    (hχ : IsDeformationC1On U χ) (hp : IsInverseChartC1 U χ ψ) :
    IsWeakUniversalC2On U χ ↔ IsWeakSpatialUniversalC2On (χ '' U) (spatialMetric ψ) := by
  constructor
  · intro hu W hw
    exact (weak_equilibrium_iff_of_chart_c1 hχ hp hw).mp (hu _ ((reciprocal_iff 2 W).mp hw))
  · intro hu W hw
    exact (weak_material_equilibrium_iff_of_chart_c1 hχ hp hw).mpr
      (hu _ ((material_energy_iff_c2 W).mp hw))

/-- A first-order material law gives continuous Piola stress along a C¹ placement. -/
theorem piola_continuous_of_materialLaw_one {U : Set V} {χ : V → V} {W : V → ℝ}
    (ho : IsOpen U) (hχ : IsDeformationC1On U χ) (hw : MaterialLaw 1 W) :
    ContinuousOn (piolaField W χ) U := by
  let F := deformationGradient χ
  let c (X : V) := rightCauchyGreen (F X)
  let q (X : V) := principalInvariants (c X)
  let d (n : Fin 3) (X : V) := partialDeriv W n (q X)
  have hF : ContinuousOn F U :=
    (deformationGradient_contDiffOn_succ (n := 0) ho (by simpa using hχ.1)).continuousOn
  have hc : ContinuousOn c U := (continuous_id.matrix_transpose.comp_continuousOn hF).mul hF
  have hq : ContinuousOn q U := smooth_invariants.continuous.comp_continuousOn hc
  obtain ⟨D, hD, hqD, hW⟩ := hw
  have hd' (X : V) (hx : X ∈ U) : ContDiffAt ℝ 1 W (q X) :=
    hW.contDiffAt (hD.mem_nhds (hqD _ (hχ.2 X hx)))
  have hd (n : Fin 3) : ContinuousOn (d n) U := fun X hx =>
    ((((hd' X hx).fderiv_right (m := 0) (by simp)).clm_apply
      (contDiffAt_const (c := (Pi.single n 1 : V)))).continuousAt.comp_continuousWithinAt (hq X hx))
  have ht : ContinuousOn (fun X => (c X).trace) U :=
    (continuous_apply 0).comp_continuousOn hq
  have ha : ContinuousOn (fun X => (c X).adjugate.transpose) U :=
    continuous_adjugate.matrix_transpose.comp_continuousOn hc
  have hct : ContinuousOn (fun X => (c X).transpose) U :=
    continuous_id.matrix_transpose.comp_continuousOn hc
  have h₀ : ContinuousOn (fun X => d 0 X • (1 : Mat)) U := (hd 0).smul continuousOn_const
  have h₁ : ContinuousOn (fun X => d 1 X • ((c X).trace • (1 : Mat) - (c X).transpose)) U :=
    (hd 1).smul ((ht.smul continuousOn_const).sub hct)
  have hg : ContinuousOn (fun X => invariantGradient (c X) (fun n => d n X)) U :=
    (h₀.add h₁).add ((hd 2).smul ha)
  apply (hF.mul (hg.const_smul (2 : ℝ))).congr
  intro X hx
  exact firstPiola_invariantEnergy ((hd' X hx).differentiableAt (by simp))

/-- A first-order spatial law gives a continuous stress on any set of positive-definite matrices. -/
theorem paperStress_continuousOn_of_spatialLaw_one {S : Set Mat} {W : V → ℝ}
    (hs : ∀ a ∈ S, a.PosDef) (hw : SpatialLaw 1 W) :
    ContinuousOn (paperStress W) S := by
  have hp (n : Fin 3) : ContinuousOn (fun a => partialDeriv W n (principalInvariants a)) S := by
    intro a ha
    have hd : ContinuousAt (partialDeriv W n) (principalInvariants a) :=
      (((hw.at_metric (hs a ha)).fderiv_right (m := 0) (by simp)).clm_apply
        (contDiffAt_const (c := (Pi.single n 1 : V)))).continuousAt
    exact hd.comp_continuousWithinAt (f := principalInvariants) (g := partialDeriv W n)
      smooth_invariants.continuous.continuousWithinAt
  have hsum : ContinuousOn (fun a => ∑ n : Fin 3,
      partialDeriv W n (principalInvariants a) • fluxCoeff a n) S :=
    continuousOn_finsetSum _ fun n _ => (hp n).smul (continuous_fluxCoeff n).continuousOn
  exact (hsum.const_smul (-2 : ℝ)).congr (fun a ha => stress_c1 (hs a ha) hw)

end LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial
end
