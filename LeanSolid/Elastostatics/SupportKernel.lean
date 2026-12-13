module

public import LeanSolid.Elastostatics.MixedEquilibrium

/-! The supported space as an actual trace kernel. -/
@[expose] public section
open MeasureTheory Set LeanSolid.Math
noncomputable section
namespace LeanSolid.Elastostatics.Sobolev.Domain
open VirtualWork
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {Ω : Set (Vector n)} {s : Measure (Vector n)}
  {hb : Bornology.IsBounded Ω} (τ : BoundaryTrace hb s) (Γ : Set (Vector n))

/-- Restrict to the complement of the loaded portion, i.e. the displacement support. -/
def supportComponent (i : Fin n) :
    H1 hb →L[ℝ] Lp ℝ 2 ((s.restrict (frontier Ω)).restrict Γᶜ) :=
  let μ := s.restrict (frontier Ω)
  let cut : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 (μ.restrict Γᶜ) :=
    Lp.LpToLpOfMeasureLeSMul (c := 1) (by simp) (by simpa using Measure.restrict_le_self)
  cut.comp ((PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin n => Lp ℝ 2 μ) i).comp τ.toMap)

def supportKernel : Submodule ℝ (H1 hb) :=
  ⨅ i, (supportComponent τ Γ i).ker

theorem supportKernel_closed : IsClosed (supportKernel τ Γ : Set (H1 hb)) := by
  simp only [supportKernel, Submodule.coe_iInf]
  exact isClosed_iInter fun i => (supportComponent τ Γ i).isClosed_ker

theorem mem_supportKernel (hm : MeasurableSet Γ) (w : H1 hb) :
    w ∈ supportKernel τ Γ ↔ Supported τ Γ w := by
  simp only [supportKernel, Submodule.mem_iInf, Supported]
  refine forall_congr' fun i => ?_
  let μ := (s.restrict (frontier Ω)).restrict Γᶜ
  have he : (supportComponent τ Γ i w : Vector n → ℝ) =ᵐ[μ] (τ.toMap w i : Vector n → ℝ) :=
    Lp.coeFn_LpToLpOfMeasureLeSMul _ _ _
  have hz := Lp.coeFn_zero ℝ 2 μ
  change supportComponent τ Γ i w = 0 ↔
    ∀ᵐ x ∂s.restrict (frontier Ω), x ∈ Γᶜ → τ.toMap w i x = 0
  rw [← ae_restrict_iff' hm.compl (p := fun x => τ.toMap w i x = 0)]
  constructor
  · intro h
    rw [h] at he
    exact he.symm.trans hz
  · intro h
    exact Lp.ext (he.trans (Filter.EventuallyEq.trans h hz.symm))

/-- The easy inclusion for mixed density, without assumptions on the interface. -/
theorem smooth_closure_le_supportKernel (hm : MeasurableSet Γ) :
    closure {w : H1 hb | ∃ f : smoothFields n, w = smoothInH1 hb f ∧
      ∀ i, ∀ᵐ x ∂s.restrict (frontier Ω), x ∉ Γ → f.val i x = 0} ⊆
      (supportKernel τ Γ : Set (H1 hb)) := by
  apply closure_minimal _ (supportKernel_closed τ Γ)
  rintro _ ⟨f, rfl, hf⟩
  rw [SetLike.mem_coe, mem_supportKernel τ Γ hm]
  intro i
  filter_upwards [τ.onSmooth f i, hf i] with x hx hy
  rw [hx]
  exact hy

/-- Body and traction work on the trace kernel. No density of mixed tests is used. -/
theorem betti_mixed (hm : MeasurableSet Γ)
    {L : GaussBoundary Ω s} {σ ρ : Vector n → Tensor n}
    {b g : VectorL2 Ω} {t r : VirtualWork.Field n (s.restrict (frontier Ω))}
    {C : TensorField n (volume.restrict Ω)} {u v : supportKernel τ Γ}
    (major : MajorSymmetric C)
    (H : CauchyState L Γ σ b t) (K : CauchyState L Γ ρ g r)
    (hu : RepresentsStress C (supportKernel τ Γ) u σ)
    (hv : RepresentsStress C (supportKernel τ Γ) v ρ) :
    (∑ i, ∫ x in Ω, displacementOn (supportKernel τ Γ) v i x * b i x) +
      (∑ i, ∫ y in frontier Ω, τ.toMap v.val i y * t i y ∂s) =
    (∑ i, ∫ x in Ω, displacementOn (supportKernel τ Γ) u i x * g i x) +
      (∑ i, ∫ y in frontier Ω, τ.toMap u.val i y * r i y ∂s) := by
  have hz (w : supportKernel τ Γ) := (mem_supportKernel τ Γ hm w.val).mp w.property
  exact betti_anisotropic _ C (τ.toMap.comp (supportKernel τ Γ).subtypeL) major b g t r
    (H.weak_of_supported hu τ hz) (K.weak_of_supported hv τ hz)

end LeanSolid.Elastostatics.Sobolev.Domain
