module

public import LeanSolid.Constitutive.Hyperelasticity.Ericksen.Sobolev.Harmonic
import LeanSolid.Math.Calculus.Theorems
import Mathlib.Tactic.NormNum

/-! Weakly balanced Sobolev placements and affine rigidity in the reference configuration. -/

@[expose] public section

noncomputable section
namespace LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen

open LeanSolid.Math LeanSolid.ContinuumMechanics
open LeanSolid.ContinuumMechanics.Hyperelasticity
open Spatial.Representation.Finite
open MeasureTheory TopologicalSpace Set Filter
open scoped ContDiff Distributions Matrix Matrix.Norms.Operator Topology

private theorem weak_scalar_laplacian_of_gradient_balance {D : Set V} {χ : V → V} {F : V → Mat}
    (hF : HasSobolevGradientOn D χ F) (hb : IsWeakBalanceOn D F) (i : Fin 3)
    (v : 𝓓(⟨D, hF.1⟩, ℝ)) :
    ∫ x in D, χ x i * laplacian v x = 0 := by
  obtain ⟨_, hi, hFi, htest⟩ := hF.2 i
  obtain ⟨_, _, hbal⟩ := hb
  let w (j : Fin 3) : 𝓓(⟨D, hF.1⟩, ℝ) :=
    ⟨partialDeriv v j, contDiff_partial v.contDiff (by simp) j,
      v.hasCompactSupport.isCompact.of_isClosed_subset isClosed_closure (tsupport_partialDeriv_subset _ _),
      (tsupport_partialDeriv_subset _ _).trans v.tsupport_subset⟩
  have hui (j : Fin 3) : IntegrableOn (fun x => χ x i * partialDeriv (partialDeriv v j) j x) D volume := by
    let w' : 𝓓(⟨D, hF.1⟩, ℝ) :=
      ⟨partialDeriv (w j) j, contDiff_partial (w j).contDiff (by simp) j,
        (w j).hasCompactSupport.isCompact.of_isClosed_subset isClosed_closure (tsupport_partialDeriv_subset _ _),
        (tsupport_partialDeriv_subset _ _).trans (w j).tsupport_subset⟩
    change IntegrableOn (fun x => χ x i * w' x) D volume
    simpa only [smul_eq_mul, mul_comm] using (w'.integrable_smul hi).integrableOn (s := D)
  have hfi (j : Fin 3) : IntegrableOn (fun x => F x i j * partialDeriv v j x) D volume := by
    change IntegrableOn (fun x => F x i j * w j x) D volume
    simpa only [smul_eq_mul, mul_comm] using ((w j).integrable_smul (hFi j)).integrableOn (s := D)
  let vi : V → V := fun x => Pi.single i (v x)
  have hs : tsupport vi ⊆ tsupport v := tsupport_comp_subset (by simp) v
  let ψ : 𝓓(⟨D, hF.1⟩, V) := ⟨vi, contDiff_pi.mpr fun j => by
    by_cases h : i = j
    · subst j
      simpa [vi] using v.contDiff
    · simpa [vi, Pi.single_eq_of_ne (Ne.symm h)] using contDiff_const (c := (0 : ℝ)),
    v.hasCompactSupport.isCompact.of_isClosed_subset isClosed_closure hs, hs.trans v.tsupport_subset⟩
  have he (x : V) :
      contract (F x) (deformationGradient ψ x) = ∑ j, F x i j * partialDeriv v j x := by
    have hzero (k : Fin 3) (hk : k ≠ i) (j : Fin 3) : deformationGradient ψ x k j = 0 := by
      have hk' : (fun y => ψ y k) = fun _ => 0 := funext fun _ => Pi.single_eq_of_ne hk _
      simp [deformationGradient, hk', partial_const]
    have hi' (j : Fin 3) : deformationGradient ψ x i j = partialDeriv v j x := by
      have h : (fun y => ψ y i) = v := funext fun _ => Pi.single_eq_same i _
      simp only [deformationGradient, Matrix.of_apply, h]
    unfold contract
    rw [Finset.sum_eq_single i]
    · simp only [hi']
    · intro k _ hk
      simp [hzero k hk]
    · simp
  have hz := hbal ψ
  simp_rw [he] at hz
  simp only [laplacian, Finset.mul_sum, integral_finsetSum Finset.univ (fun j _ => hui j)]
  calc
    _ = ∑ j : Fin 3, -(∫ x in D, F x i j * partialDeriv v j x) :=
      Finset.sum_congr rfl (fun j _ => htest j (w j))
    _ = 0 := by
      rw [Finset.sum_neg_distrib, ← integral_finsetSum Finset.univ (fun j _ => hfi j), hz, neg_zero]

/-- Weak balance of the gradient gives a C² representative of both displacement and gradient. -/
theorem exists_c2_placement_of_weak_gradient_balance {D : Set V} {χ : V → V} {F : V → Mat}
    (hF : HasSobolevGradientOn D χ F) (hb : IsWeakBalanceOn D F) :
    ∃ ξ : V → V, ContDiffOn ℝ 2 ξ D ∧ χ =ᵐ[volume.restrict D] ξ ∧
      F =ᵐ[volume.restrict D] deformationGradient ξ := by
  have hi (i : Fin 3) : LocallyIntegrableOn (fun x => χ x i) D volume := (hF.2 i).choose_spec.1
  choose ξ hξ hχξ using fun i => exists_c2_representative_of_distributional_harmonicity hF.1 (hi i)
    (weak_scalar_laplacian_of_gradient_balance hF hb i)
  let v (x : V) : V := fun i => ξ i x
  have hv : ContDiffOn ℝ 2 v D := contDiffOn_pi.mpr hξ
  have he : χ =ᵐ[volume.restrict D] v := by
    filter_upwards [ae_all_iff.2 hχξ] with x h
    exact funext h
  exact ⟨v, hv, he, sobolev_gradient_unique_ae hF (hasSobolevGradientOn_of_contDiffOn hF.1
    (hv.of_le (by norm_num))) he⟩

private theorem body_ae_neBot {Ω : Set V} (hΩ : IsBody Ω) :
    (ae ((volume : Measure V).restrict Ω)).NeBot :=
  ae_neBot.mpr (mt Measure.restrict_eq_zero.mp (hΩ.1.measure_pos volume hΩ.2.nonempty).ne')

namespace FiniteTests

/-- Two weak tests give affine rigidity even when only almost-everywhere nonsingularity is known. -/
theorem affine_of_two_sobolev_tests_of_ae_nonsingular
    {Ω : Set V} {χ : V → V} {F : V → Mat} (hΩ : IsBody Ω)
    (hF : HasSobolevGradientOn Ω χ F)
    (hJ : ∀ᵐ X ∂(volume.restrict Ω), jacobian (F X) ≠ 0)
    (h₁ : IsWeakBalanceOn Ω (sobolevPiolaField (fun q => q 0) F))
    (h₂ : IsWeakBalanceOn Ω (sobolevPiolaField (fun q => (q 0)^2 / 2) F)) :
    ∃ (A : Mat) (b : V), jacobian A ≠ 0 ∧
      (χ =ᵐ[volume.restrict Ω] fun X => A.mulVec X + b) ∧
      F =ᵐ[volume.restrict Ω] fun _ => A := by
  obtain ⟨ξ, hξ, hχξ, hFξ⟩ := exists_c2_placement_of_weak_gradient_balance hF (sobolev_first_test_iff.mp h₁)
  have hgrad := deformationGradient_contDiffOn_succ (n := 1) hΩ.1 hξ
  have hq : ContDiffOn ℝ 1 (stretchSq ξ) Ω := by
    intro x hx
    rw [show stretchSq ξ = _ from funext (stretchSq_eq_sum ξ)]
    exact (ContDiffAt.sum (f := fun p Y => (entry ξ p Y)^2)
      (fun p _ => (entry_c1_of_contDiffAt (hξ.contDiffAt (hΩ.1.mem_nhds hx)) p).pow 2)
      ).contDiffWithinAt
  have transfer (W : V → ℝ) :
      IsWeakBalanceOn Ω (sobolevPiolaField W F) → IsWeakBalanceOn Ω (piolaField W ξ) :=
    (weak_balance_congr_ae (hFξ.mono fun _ h => congrArg (firstPiolaStress (storedEnergy W)) h)).mp
  have hfirst : ContDiffOn ℝ 1 (piolaField (fun q => q 0) ξ) Ω := by
    change ContDiffOn ℝ 1 (sobolevPiolaField (fun q => q 0) (deformationGradient ξ)) Ω
    rw [(sobolev_test_stresses (deformationGradient ξ)).1]
    exact hgrad.const_smul (2 : ℝ)
  have hsecond : ContDiffOn ℝ 1 (piolaField (fun q => (q 0)^2 / 2) ξ) Ω := by
    change ContDiffOn ℝ 1 (sobolevPiolaField (fun q => (q 0)^2 / 2) (deformationGradient ξ)) Ω
    rw [(sobolev_test_stresses (deformationGradient ξ)).2]
    exact ((contDiffOn_const (c := (2 : ℝ))).mul hq).smul hgrad
  obtain ⟨hd, hw⟩ := div_of_two_tests
    ((weak_balance_iff_reference_equilibrium hΩ.1 hfirst).mp (transfer _ h₁))
    ((weak_balance_iff_reference_equilibrium hΩ.1 hsecond).mp (transfer _ h₂))
  have hqc : ContinuousOn (coordinateGradient (stretchSq ξ)) Ω := by
    apply continuousOn_pi.mpr
    intro j x hx
    exact (((hq.contDiffAt (hΩ.1.mem_nhds hx)).fderiv_right (m := 0) (by simp)).clm_apply
      (contDiffAt_const (c := (Pi.single j 1 : V)))).continuousAt.continuousWithinAt
  have hqzero : coordinateGradient (stretchSq ξ) =ᵐ[volume.restrict Ω] 0 := by
    filter_upwards [ae_restrict_mem (μ := volume) hΩ.1.measurableSet, hJ, hFξ] with X hx hj he
    have hh := hw X hx
    rw [div_scaled_gradient_c2 hΩ.1 hξ hx
      ((hq.contDiffAt (hΩ.1.mem_nhds hx)).differentiableAt (by simp)), hd X hx, smul_zero, zero_add] at hh
    rw [he] at hj
    have hi := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hj)
    exact Matrix.mulVec_injective_of_isUnit hi (hh.trans (Matrix.mulVec_zero _).symm)
  have hqzero' := Measure.eqOn_open_of_ae_eq hqzero hΩ.1 hqc continuousOn_const
  obtain ⟨a, ha⟩ := constant_of_partials hΩ
    (fun X hx => (hq.contDiffAt (hΩ.1.mem_nhds hx)).differentiableAt (by simp))
    (fun X hx j => congrFun (hqzero' hx) j)
  have hz := gradient_partials_zero_of_harmonic_stretch hΩ.1 hξ hd ha
  obtain ⟨Y, hy⟩ := hΩ.2.nonempty
  let A := deformationGradient ξ Y
  have hA : Set.EqOn (deformationGradient ξ) (fun _ => A) Ω := by
    intro X hx
    ext i j
    obtain ⟨d, hd⟩ := constant_of_partials (f := entry ξ (i,j)) hΩ
      (fun Z hz' => (entry_c1_of_contDiffAt (hξ.contDiffAt (hΩ.1.mem_nhds hz')) (i,j)
        ).differentiableAt one_ne_zero) (fun Z hz' => hz Z hz' (i,j))
    exact (hd X hx).trans (hd Y hy).symm
  let L := fderiv ℝ ξ Y
  have hdiff : DifferentiableOn ℝ ξ Ω := hξ.differentiableOn (by simp)
  have hfd : EqOn (fderiv ℝ ξ) (fderiv ℝ L) Ω := by
    intro X hx
    rw [L.hasFDerivAt.fderiv]
    apply ContinuousLinearMap.coe_injective
    apply LinearMap.toMatrix'.injective
    have h := hA hx
    change deformationGradient ξ X = deformationGradient ξ Y at h
    rw [deformationGradient_eq_toMatrix (hdiff.differentiableAt (hΩ.1.mem_nhds hx)),
      deformationGradient_eq_toMatrix (hdiff.differentiableAt (hΩ.1.mem_nhds hy))] at h
    exact h
  obtain ⟨b, hb⟩ := hΩ.1.exists_eq_add_of_fderiv_eq hΩ.2.isPreconnected hdiff
    L.differentiable.differentiableOn hfd
  have hFA : F =ᵐ[volume.restrict Ω] fun _ => A :=
    hFξ.trans ((ae_restrict_mem (μ := volume) hΩ.1.measurableSet).mono fun _ h => hA h)
  have := body_ae_neBot hΩ
  have hjac : jacobian A ≠ 0 := by
    obtain ⟨X, hx, hAX⟩ := (hJ.and hFA).exists
    rwa [hAX] at hx
  refine ⟨A, b, hjac, hχξ.trans ?_, hFA⟩
  filter_upwards [ae_restrict_mem (μ := volume) hΩ.1.measurableSet] with X hx
  rw [show A = deformationGradient ξ Y from rfl,
    deformationGradient_eq_toMatrix (hdiff.differentiableAt (hΩ.1.mem_nhds hy)), LinearMap.toMatrix'_mulVec]
  exact hb hx

end FiniteTests

private theorem universal_of_ae_constant_gradient {D : Set V} {F : V → Mat} {A : Mat}
    (ho : IsOpen D) (hF : F =ᵐ[volume.restrict D] fun _ => A) : IsSobolevWeakUniversalC2On D F := by
  intro W _
  exact (weak_balance_congr_ae (hF.mono fun _ h => congrArg (firstPiolaStress (storedEnergy W)) h)).mpr
    (weak_balance_of_constant_on ho (fun _ _ => rfl))

namespace FiniteTests

/-- The full class of material laws gives the same condition as two polynomial tests. -/
theorem sobolev_weak_universal_c2_iff_two_tests
    {Ω : Set V} {χ : V → V} {F : V → Mat} (hΩ : IsBody Ω)
    (hF : HasSobolevGradientOn Ω χ F)
    (hJ : ∀ᵐ X ∂(volume.restrict Ω), 0 < jacobian (F X)) :
    IsSobolevWeakUniversalC2On Ω F ↔
      IsWeakBalanceOn Ω (sobolevPiolaField (fun q => q 0) F) ∧
      IsWeakBalanceOn Ω (sobolevPiolaField (fun q => (q 0)^2 / 2) F) := by
  constructor
  · intro hu
    exact ⟨hu _ (material_finite material_tests_smooth.1 2), hu _ (material_finite material_tests_smooth.2 2)⟩
  · rintro ⟨h₁, h₂⟩
    obtain ⟨A, _, _, _, h⟩ := affine_of_two_sobolev_tests_of_ae_nonsingular hΩ hF
      (hJ.mono fun _ h => h.ne') h₁ h₂
    exact universal_of_ae_constant_gradient hΩ.1 h

end FiniteTests

/-- The orientation-preserving affine classification for locally Sobolev placements. -/
theorem sobolev_weak_universal_c2_iff_ae_affine
    {Ω : Set V} {χ : V → V} {F : V → Mat} (hΩ : IsBody Ω)
    (hF : HasSobolevGradientOn Ω χ F)
    (hJ : ∀ᵐ X ∂(volume.restrict Ω), 0 < jacobian (F X)) :
    IsSobolevWeakUniversalC2On Ω F ↔ IsAEAffineOn Ω χ := by
  constructor
  · intro hu
    obtain ⟨h₁, h₂⟩ := (FiniteTests.sobolev_weak_universal_c2_iff_two_tests hΩ hF hJ).mp hu
    obtain ⟨A, b, _, hχ, hFA⟩ :=
      FiniteTests.affine_of_two_sobolev_tests_of_ae_nonsingular hΩ hF (hJ.mono fun _ h => h.ne') h₁ h₂
    have := body_ae_neBot hΩ
    obtain ⟨X, hx, he⟩ := (hJ.and hFA).exists
    rw [he] at hx
    exact ⟨A, b, hx, hχ⟩
  · rintro ⟨A, b, _, hχ⟩
    let ξ (x : V) := A.mulVec x + b
    have hξ : ContDiff ℝ 1 ξ := A.toLin'.toContinuousLinearMap.contDiff.add contDiff_const
    have hG := hasSobolevGradientOn_of_contDiffOn hΩ.1 hξ.contDiffOn
    have hg : (deformationGradient ξ) =ᵐ[volume.restrict Ω] fun _ => A :=
      (ae_restrict_mem (μ := volume) hΩ.1.measurableSet).mono fun x hx =>
        gradient_of_affine_on hΩ.1 (fun _ _ => rfl) hx
    exact universal_of_ae_constant_gradient hΩ.1 ((sobolev_gradient_unique_ae hF hG hχ).trans hg)

/-- Continuous representatives obey the affine formula at every point of the open domain. -/
theorem ae_affine_iff_affine_of_continuousOn {D : Set V} {χ : V → V}
    (ho : IsOpen D) (hχ : ContinuousOn χ D) :
    IsAEAffineOn D χ ↔ IsAffineOn D χ := by
  constructor
  · rintro ⟨A, b, hA, he⟩
    have h : Continuous (fun x : V => A.mulVec x + b) :=
      A.toLin'.toContinuousLinearMap.continuous.add continuous_const
    exact ⟨A, b, hA, Measure.eqOn_open_of_ae_eq he ho hχ h.continuousOn⟩
  · rintro ⟨A, b, hA, h⟩
    exact ⟨A, b, hA, (ae_restrict_mem (μ := volume) ho.measurableSet).mono fun _ hx => h _ hx⟩

end LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen
end
