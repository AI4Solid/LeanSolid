module

public import LeanSolid.Elastostatics.Eshelby.InteriorStress
import Mathlib.Tactic.Ring

/-! # Elastic energy of a general finite-volume inclusion -/

@[expose] public section

namespace LeanSolid.Elastostatics.Eshelby

open LeanSolid.Math MeasureTheory Sobolev

/-- Pointwise matrix representative of the weak strain. -/
noncomputable def weakStrainTensor (U : G 3) (x : Vector 3) : Tensor 3 :=
  Matrix.of (fun i j => strain U i j x)

theorem trace_weakStrainTensor_ae (U : G 3) :
    (fun x => (weakStrainTensor U x).trace) =ᵐ[volume] (div U : Vector 3 → ℝ) := by
  have hd (i : Fin 3) : strain U i i = grad U i i := by
    rw [strain_apply, ← two_smul ℝ, smul_smul]
    norm_num
  rw [Sobolev.div_apply]
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun i => grad U i i)] with x hx
  rw [hx, Finset.sum_apply]
  change (∑ i : Fin 3, strain U i i x) = ∑ i : Fin 3, grad U i i x
  simp only [hd]

private theorem integral_sq_L2 (f : L2 3) : (∫ x, f x ^ 2) = ‖f‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [Real.inner_apply, pow_two]

theorem integrable_energyDensity_weakStrainTensor (lam mu : ℝ) (U : G 3) :
    Integrable (fun x => LinearElasticity.energyDensity lam mu (weakStrainTensor U x)) := by
  have hd : Integrable (fun x => div U x ^ 2) :=
    (memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable _)).mp (Lp.memLp _)
  have ht : Integrable (fun x => (weakStrainTensor U x).trace ^ 2) :=
    hd.congr ((trace_weakStrainTensor_ae U).mono fun _ h => congrArg (· ^ 2) h.symm)
  have hs (i j : Fin 3) : Integrable (fun x => strain U i j x * strain U i j x) := by
    simpa only [pow_two] using
      (memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable (strain U i j))).mp (Lp.memLp _)
  unfold LinearElasticity.energyDensity contract weakStrainTensor
  simp only [Matrix.of_apply]
  exact ((ht.const_mul lam).div_const 2).add
    ((integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hs i j).const_mul mu)

/-- The global quadratic form is twice the integral of the energy density
of the compatible strain. -/
theorem integral_energyDensity_weakStrainTensor (lam mu : ℝ) (U : G 3) :
    (∫ x, LinearElasticity.energyDensity lam mu (weakStrainTensor U x)) =
      lameForm strain div mu lam U U / 2 := by
  have htrace : (fun x => (weakStrainTensor U x).trace ^ 2) =ᵐ[volume] fun x => div U x ^ 2 :=
    (trace_weakStrainTensor_ae U).mono fun _ h => congrArg (· ^ 2) h
  have hs (i j : Fin 3) : Integrable (fun x => strain U i j x ^ 2) :=
    (memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable _)).mp (Lp.memLp _)
  have hd : Integrable (fun x => div U x ^ 2) :=
    (memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable _)).mp (Lp.memLp _)
  have h₁ : Integrable (fun x => lam / 2 * (weakStrainTensor U x).trace ^ 2) :=
    (hd.congr htrace.symm).const_mul _
  have h₂ : Integrable (fun x => mu * ∑ i : Fin 3, ∑ j : Fin 3, strain U i j x ^ 2) :=
    (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hs i j).const_mul _
  have he (x : Vector 3) :
      LinearElasticity.energyDensity lam mu (weakStrainTensor U x) =
        lam / 2 * (weakStrainTensor U x).trace ^ 2 +
          mu * ∑ i : Fin 3, ∑ j : Fin 3, strain U i j x ^ 2 := by
    unfold LinearElasticity.energyDensity contract weakStrainTensor
    simp only [Matrix.of_apply, pow_two]
    ring
  simp_rw [he]
  rw [integral_add h₁ h₂, integral_const_mul, integral_const_mul,
    integral_congr_ae htrace, integral_sq_L2,
    integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hs i j))]
  have hsum : (∑ i : Fin 3, ∫ x, ∑ j : Fin 3, strain U i j x ^ 2) =
      ‖strain U‖ ^ 2 := by
    rw [norm_mat_sq]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_finsetSum _ (fun j _ => hs i j)]
    exact Finset.sum_congr rfl fun j _ => integral_sq_L2 (strain U i j)
  rw [hsum, lameForm_self]
  ring

noncomputable def regionStoredEnergy (s : Set (Vector 3)) (lam mu : ℝ)
    (εstar : Tensor 3) (U : WholeSpaceDisplacement) : ℝ :=
  ∫ x, LinearElasticity.energyDensity lam mu
    (weakStrainTensor U x - s.indicator (fun _ => εstar) x)

theorem regionStoredEnergy_eq (s : Set (Vector 3)) (hs : MeasurableSet s) (hv₀ : volume s ≠ ⊤) (lam mu : ℝ) (εstar : Tensor 3)
    (U : WholeSpaceDisplacement) :
    regionStoredEnergy s lam mu εstar U =
      lameForm strain div mu lam (U : G 3) U / 2 -
        constantStressWorkOn s hs hv₀ (LinearElasticity.stress lam mu εstar) U +
        volume.real s * LinearElasticity.energyDensity lam mu εstar := by
  let W : Tensor 3 → ℝ := LinearElasticity.energyDensity lam mu
  let τ := LinearElasticity.stress lam mu εstar
  let f (x : Vector 3) := W (weakStrainTensor U x)
  let g (x : Vector 3) := contract τ (weakStrainTensor U x)
  have hmeas := hs
  have hg : IntegrableOn g s := by
    unfold g contract weakStrainTensor
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      (integrableOn_Lp_of_measure_ne_top (strain (U : G 3) i j) (by norm_num)
        hv₀).const_mul _
  have hv : IntegrableOn (fun _ : Vector 3 => W εstar) s :=
    integrableOn_const (hs := hv₀)
  have he (x : Vector 3) :
      W (weakStrainTensor U x - s.indicator (fun _ => εstar) x) =
        f x - s.indicator g x + s.indicator (fun _ => W εstar) x := by
    by_cases hx : x ∈ s
    · simp only [Set.indicator_of_mem hx]
      have h := LinearElasticity.energyDensity_add_smul lam mu (-1) (weakStrainTensor U x) εstar
      rw [neg_one_smul, ← sub_eq_add_neg, LinearElasticity.stress_contract_comm lam mu
        (weakStrainTensor U x) εstar] at h
      simpa [W, f, g, τ, sub_eq_add_neg] using h
    · simp [Set.indicator_of_notMem hx, f]
  unfold regionStoredEnergy
  change (∫ x, W (weakStrainTensor U x - s.indicator (fun _ => εstar) x)) = _
  simp_rw [he]
  have hf : Integrable f := integrable_energyDensity_weakStrainTensor lam mu U
  rw [integral_add (f := fun x => f x - s.indicator g x)
    (hf.sub (hg.integrable_indicator hmeas)) (hv.integrable_indicator hmeas),
    integral_sub hf (hg.integrable_indicator hmeas), integral_indicator hmeas,
    integral_indicator hmeas, integral_const, measureReal_restrict_apply_univ, smul_eq_mul]
  rw [show (∫ x, f x) = _ from integral_energyDensity_weakStrainTensor lam mu U]
  rw [constantStressWorkOn_apply]
  rfl

/-- Equation (2.21) without the uniform-interior-stress specialization. -/
theorem regionStoredEnergy_fourier {s : Set (Vector 3)} (hs : MeasurableSet s)
    (hf : volume s ≠ ⊤) (lam mu : ℝ) (ε : Tensor 3) (he : ε.transpose = ε)
    (hm : mu ≠ 0) (hl : lam + 2 * mu ≠ 0) :
    let U := fourierRegionEigenstrainDisplacement hs hf lam mu ε hm hl
    regionStoredEnergy s lam mu ε U =
      -(∫ x in s, contract (LinearElasticity.stress lam mu (weakStrainTensor U x - ε)) ε) / 2 := by
  intro U
  let τ := LinearElasticity.stress lam mu ε
  let g := fun x => contract τ (weakStrainTensor U x)
  have hg : IntegrableOn g s := by
    unfold g contract weakStrainTensor
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      (integrableOn_Lp_of_measure_ne_top (strain (U : G 3) i j) (by norm_num) hf).const_mul _
  have hc : IntegrableOn (fun _ : Vector 3 => contract τ ε) s := integrableOn_const hf
  have h (x : Vector 3) : contract (LinearElasticity.stress lam mu (weakStrainTensor U x - ε)) ε =
      g x - contract τ ε := by
    rw [LinearElasticity.stress_contract_comm, sub_eq_add_neg, ← neg_one_smul ℝ ε,
      contract_add_right, contract_smul_right]
    change g x + -1 * contract τ ε = _
    ring
  have hw := fourierRegionEigenstrainDisplacement_equilibrium hs hf lam mu ε he hm hl U
  rw [regionStoredEnergy_eq s hs hf, hw, constantStressWorkOn_apply,
    LinearElasticity.energyDensity_eq_half_stress_contract]
  simp_rw [h]
  rw [integral_sub hg hc, setIntegral_const, smul_eq_mul]
  change (∫ x in s, g x) / 2 - (∫ x in s, g x) + volume.real s * (contract τ ε / 2) = _
  ring

theorem integrable_regionAdjustedEnergyDensity (s : Set (Vector 3)) (hs : MeasurableSet s) (hf : volume s ≠ ⊤) (lam mu : ℝ)
    (εstar : Tensor 3) (U : WholeSpaceDisplacement) :
    Integrable (fun x => LinearElasticity.energyDensity lam mu
      (weakStrainTensor U x - s.indicator (fun _ => εstar) x)) := by
  let W := LinearElasticity.energyDensity (n := 3) lam mu
  let τ := LinearElasticity.stress lam mu εstar
  let g (x : Vector 3) := contract τ (weakStrainTensor U x)
  have hg : IntegrableOn g s := by
    unfold g contract weakStrainTensor
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      (integrableOn_Lp_of_measure_ne_top (strain (U : G 3) i j) (by norm_num)
        hf).const_mul _
  have hv : IntegrableOn (fun _ : Vector 3 => W εstar) s :=
    integrableOn_const (hs := hf)
  have hm := hs
  refine (((integrable_energyDensity_weakStrainTensor lam mu U).sub
    (hg.integrable_indicator hm)).add (hv.integrable_indicator hm)).congr (ae_of_all _ fun x => ?_)
  by_cases hx : x ∈ s
  · have h := LinearElasticity.energyDensity_add_smul lam mu (-1) (weakStrainTensor U x) εstar
    rw [neg_one_smul, ← sub_eq_add_neg, LinearElasticity.stress_contract_comm lam mu
      (weakStrainTensor U x) εstar] at h
    simpa [Set.indicator_of_mem hx, W, τ, g, sub_eq_add_neg] using h.symm
  · simp [Set.indicator_of_notMem hx]

/-- Renormalized whole-space potential in a prescribed background strain
field. Subtract the background density and the work of its Cauchy stress
on the compatible strain increment pointwise before integrating. -/
noncomputable def regionBackgroundStressPotential (s : Set (Vector 3)) (lam mu : ℝ)
    (εstar : Tensor 3) (background : Vector 3 → Tensor 3) (U : WholeSpaceDisplacement) : ℝ :=
  ∫ x, LinearElasticity.energyDensity lam mu
      (background x + (weakStrainTensor U x - s.indicator (fun _ => εstar) x)) -
    LinearElasticity.energyDensity lam mu (background x) -
    contract (LinearElasticity.stress lam mu (background x)) (weakStrainTensor U x)

/-- The residual coupling with a nonuniform background stress is its
volume pairing with the transformation strain over the inclusion. Only
this local stress pairing needs to be integrable. -/
theorem regionBackgroundStressPotential_eq (s : Set (Vector 3)) (hs : MeasurableSet s) (hf : volume s ≠ ⊤) (lam mu : ℝ)
    (εstar : Tensor 3) (background : Vector 3 → Tensor 3) (U : WholeSpaceDisplacement)
    (hbackground : IntegrableOn (fun x =>
      contract (LinearElasticity.stress lam mu (background x)) εstar) s) :
    regionBackgroundStressPotential s lam mu εstar background U =
      regionStoredEnergy s lam mu εstar U -
        ∫ x in s, contract (LinearElasticity.stress lam mu (background x)) εstar := by
  let W := LinearElasticity.energyDensity (n := 3) lam mu
  let σ (x : Vector 3) := LinearElasticity.stress lam mu (background x)
  let f (x : Vector 3) := W (weakStrainTensor U x - s.indicator (fun _ => εstar) x)
  let c (x : Vector 3) := contract (σ x) εstar
  have hpoint (x : Vector 3) :
      W (background x + (weakStrainTensor U x - s.indicator (fun _ => εstar) x)) -
        W (background x) - contract (σ x) (weakStrainTensor U x) =
      f x - s.indicator c x := by
    let B := weakStrainTensor U x - s.indicator (fun _ => εstar) x
    have h := LinearElasticity.energyDensity_add_smul lam mu 1 (background x) B
    simp only [one_smul, one_mul, one_pow] at h
    change W (background x + B) = W (background x) + contract (σ x) B + W B at h
    change W (background x + B) - W (background x) - _ = _
    rw [h]
    by_cases hx : x ∈ s
    · simp only [B, f, Set.indicator_of_mem hx, sub_eq_add_neg, ← neg_one_smul ℝ εstar,
        contract_add_right, contract_smul_right, c]
      ring
    · simp only [B, f, Set.indicator_of_notMem hx, sub_zero]
      ring
  unfold regionBackgroundStressPotential
  change (∫ x, W _ - W (background x) - contract (σ x) (weakStrainTensor U x)) = _
  simp_rw [hpoint]
  rw [integral_sub (integrable_regionAdjustedEnergyDensity s hs hf lam mu εstar U)
    (hbackground.integrable_indicator hs),
    integral_indicator hs]
  rfl


end LeanSolid.Elastostatics.Eshelby
