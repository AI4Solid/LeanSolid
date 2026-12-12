module

public import LeanSolid.Elastostatics.Eshelby.SectionWork
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Group.Integral

/-! # Configurational force on a translated inclusion, equation (2.24) -/

@[expose] public section
namespace LeanSolid.Elastostatics.Eshelby
open LeanSolid.Math MeasureTheory
open scoped Topology

/-- Translate the inclusion through a fixed background stress. -/
noncomputable def translatedInteraction (s : Set (Vector 3)) (ε : Tensor 3)
    (σ : Vector 3 → Tensor 3) (a : Vector 3) : ℝ :=
  -(∫ x in {x | x - a ∈ s}, contract (σ x) ε)

theorem translatedInteraction_eq (s : Set (Vector 3)) (ms : MeasurableSet s)
    (ε : Tensor 3) (σ : Vector 3 → Tensor 3) (a : Vector 3) :
    translatedInteraction s ε σ a = -(∫ y in s, contract (σ (a + y)) ε) := by
  have hm : MeasurableSet {x | x - a ∈ s} := ms.preimage (measurable_id.sub measurable_const)
  unfold translatedInteraction
  rw [← integral_indicator hm, ← integral_indicator ms, ← integral_add_left_eq_self _ a]
  congr 1
  apply integral_congr_ae
  filter_upwards with y
  by_cases hy : y ∈ s
  · simp [Set.indicator, hy]
  · simp [Set.indicator, hy]

/-- Force as a covector acting on virtual translations. The stress
gradient is integrated over the reference inclusion. -/
noncomputable def translationForce (s : Set (Vector 3)) (ε : Tensor 3)
    (σ : Vector 3 → Tensor 3) (a : Vector 3) : Vector 3 →L[ℝ] ℝ :=
  ∫ y in s, fderiv ℝ (fun x => contract (σ x) ε) (a + y)

private theorem coupling_contDiff (ε : Tensor 3) (σ : Vector 3 → Tensor 3)
    (hc : ∀ i j, ContDiff ℝ 1 (fun x => σ x i j)) :
    ContDiff ℝ 1 (fun x => contract (σ x) ε) := by
  unfold contract
  exact ContDiff.sum fun i _ => ContDiff.sum fun j _ => (hc i j).mul contDiff_const

/-- The negative differential of the actual moving-domain interaction
energy equals the integrated derivative of the background stress pairing. -/
theorem hasFDerivAt_translatedInteraction {s : Set (Vector 3)} (ms : MeasurableSet s)
    (hs : Bornology.IsBounded s) (ε : Tensor 3) (σ : Vector 3 → Tensor 3)
    (hc : ∀ i j, ContDiff ℝ 1 (fun x => σ x i j)) (a : Vector 3) :
    HasFDerivAt (translatedInteraction s ε σ) (-translationForce s ε σ a) a := by
  let f := fun x => contract (σ x) ε
  have hf := coupling_contDiff ε σ hc
  have hv : volume s ≠ ⊤ := ((measure_mono subset_closure).trans_lt
    hs.isCompact_closure.measure_lt_top).ne
  have hd := hasFDerivAt_integral_of_contDiffOn (μ := volume) (𝕜 := ℝ)
    (f := fun z y => f (z + y)) (x₀ := a) Filter.univ_mem
    hs.isCompact_closure hv subset_closure (hf.comp (contDiff_fst.add contDiff_snd)).contDiffOn
  have he (y : Vector 3) : fderiv ℝ (fun z => f (z + y)) a = fderiv ℝ f (a + y) := by
    have h := (hf.differentiable one_ne_zero (a + y)).hasFDerivAt.comp a
      ((hasFDerivAt_id (𝕜 := ℝ) a).add_const y)
    exact h.fderiv
  simp_rw [he] at hd
  exact hd.neg.congr_of_eventuallyEq (Filter.Eventually.of_forall
    (translatedInteraction_eq s ms ε σ))

theorem translationForce_eq_neg_fderiv {s : Set (Vector 3)} (ms : MeasurableSet s)
    (hs : Bornology.IsBounded s) (ε : Tensor 3) (σ : Vector 3 → Tensor 3)
    (hc : ∀ i j, ContDiff ℝ 1 (fun x => σ x i j)) (a : Vector 3) :
    translationForce s ε σ a = -fderiv ℝ (translatedInteraction s ε σ) a := by
  rw [(hasFDerivAt_translatedInteraction ms hs ε σ hc a).fderiv, neg_neg]

theorem translationForce_uniform (s : Set (Vector 3)) (ε σ : Tensor 3) (a : Vector 3) :
    translationForce s ε (fun _ => σ) a = 0 := by
  simp [translationForce]

/-- At the reference position this is the load-dependent part of the
renormalized potential for every compatible displacement increment. -/
theorem translatedInteraction_zero {s : Set (Vector 3)} (ms : MeasurableSet s)
    (hs : Bornology.IsBounded s) (lam mu : ℝ) (ε : Tensor 3)
    (B : Vector 3 → Tensor 3) (U : WholeSpaceDisplacement)
    (hc : ∀ i j, ContDiff ℝ 1 (fun x => LinearElasticity.stress lam mu (B x) i j)) :
    translatedInteraction s ε (fun x => LinearElasticity.stress lam mu (B x)) 0 =
      regionBackgroundStressPotential s lam mu ε B U - regionStoredEnergy s lam mu ε U := by
  have hv : volume s ≠ ⊤ := ((measure_mono subset_closure).trans_lt
    hs.isCompact_closure.measure_lt_top).ne
  have hi : IntegrableOn (fun x => contract (LinearElasticity.stress lam mu (B x)) ε) s :=
    ((coupling_contDiff ε (fun x => LinearElasticity.stress lam mu (B x)) hc).continuous.continuousOn.integrableOn_compact hs.isCompact_closure).mono_set subset_closure
  rw [regionBackgroundStressPotential_eq s ms hv lam mu ε B U hi,
    translatedInteraction_eq s ms]
  simp

end LeanSolid.Elastostatics.Eshelby
