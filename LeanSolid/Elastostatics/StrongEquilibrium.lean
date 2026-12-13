module

public import LeanSolid.Elastostatics.Betti
public import LeanSolid.Elastostatics.Sobolev.Variational
public import LeanSolid.Math.GaussBoundary
import Mathlib.Tactic.Ring

/-! # From Cauchy equilibrium to weak work on a measured boundary -/

@[expose] public section
open MeasureTheory Set Filter LeanSolid.Math
open scoped InnerProductSpace ContDiff Matrix
noncomputable section

namespace LeanSolid.Elastostatics.Sobolev.Domain
open VirtualWork
variable {n : ℕ} {Ω : Set (Vector n)} {s : Measure (Vector n)}

/-- A geometric approximation to the body indicator. Its negative gradients
converge weakly to the outward oriented area measure. No mechanical fields enter. -/
structure BoundaryLayers (Ω : Set (Vector n)) (s : Measure (Vector n)) where
  normal : Vector n → Vector n
  cutoff : ℕ → Vector n → ℝ
  smooth : ∀ k, ContDiff ℝ 1 (cutoff k)
  compact : ∀ k, HasCompactSupport (cutoff k)
  bulk : ∀ f : Vector n → ℝ, Continuous f →
    Tendsto (fun k => ∫ x, f x * cutoff k x) atTop (nhds (∫ x in Ω, f x))
  area : ∀ (j : Fin n) (f : Vector n → ℝ), Continuous f →
    Tendsto (fun k => -(∫ x, f x * partialDeriv (cutoff k) j x)) atTop
      (nhds (∫ x in frontier Ω, f x * normal x j ∂s))
  finite : IsFiniteMeasure (s.restrict (frontier Ω))
  boundedNormal : ∀ j, ∀ᵐ x ∂s.restrict (frontier Ω), ‖normal x j‖ ≤ 1
  measurableNormal : ∀ j, AEStronglyMeasurable (fun x => normal x j) (s.restrict (frontier Ω))

section
variable (L : BoundaryLayers Ω s)

theorem BoundaryLayers.gauss (j : Fin n) (f : Vector n → ℝ) (hf : ContDiff ℝ 1 f) :
    (∫ x in Ω, partialDeriv f j x) = ∫ x in frontier Ω, f x * L.normal x j ∂s := by
  apply tendsto_nhds_unique (L.bulk _ (Korn.continuous_pd hf j))
  exact (L.area j f hf.continuous).congr fun k => by
    rw [Korn.integral_mul_pd' hf (L.smooth k) (L.compact k), neg_neg]

/-- Indicator approximation supplies the same flux API as a chart proof. -/
def BoundaryLayers.toGaussBoundary : GaussBoundary Ω s :=
  ⟨L.normal, L.gauss, L.finite, L.boundedNormal, L.measurableNormal⟩

instance : Coe (BoundaryLayers Ω s) (GaussBoundary Ω s) :=
  ⟨BoundaryLayers.toGaussBoundary⟩

theorem BoundaryLayers.green (hb : Bornology.IsBounded Ω) (j : Fin n)
    {f g : Vector n → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) :
    (∫ x in Ω, partialDeriv f j x * g x) + (∫ x in Ω, f x * partialDeriv g j x) =
      ∫ x in frontier Ω, f x * g x * L.normal x j ∂s :=
  L.toGaussBoundary.green hb j hf hg

end

variable (L : GaussBoundary Ω s)

private theorem bulkInt {f : Vector n → ℝ} (hf : Continuous f) (hb : Bornology.IsBounded Ω) :
    IntegrableOn f Ω :=
  (hf.continuousOn.integrableOn_compact hb.isCompact_closure).mono_set subset_closure

private theorem areaInt (hb : Bornology.IsBounded Ω) (j : Fin n)
    {f : Vector n → ℝ} (hf : Continuous f) :
    IntegrableOn (fun x => f x * L.normal x j) (frontier Ω) s := by
  let := L.finite
  have hi : IntegrableOn f (frontier Ω) s := by
    have hh : IntegrableOn f (frontier Ω) (s.restrict (frontier Ω)) :=
      (hf.continuousOn.integrableOn_compact hb.isCompact_closure).mono_set frontier_subset_closure
    simpa only [IntegrableOn, Measure.restrict_restrict measurableSet_frontier, inter_self] using hh
  refine hi.norm.mono' (hf.aestronglyMeasurable.mul (L.measurableNormal j)) ?_
  filter_upwards [L.boundedNormal j] with x hx
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) hx

variable {σ : Vector n → Tensor n}
  {b : VectorL2 Ω} {t : VirtualWork.Field n (s.restrict (frontier Ω))}

/-- Traction is prescribed on Γ. On its complement the test displacement vanishes. -/
structure CauchyState (L : GaussBoundary Ω s) (Γ : Set (Vector n))
    (σ : Vector n → Tensor n) (b : VectorL2 Ω)
    (t : VirtualWork.Field n (s.restrict (frontier Ω))) : Prop where
  smooth : ∀ i j, ContDiff ℝ 1 (fun x => σ x i j)
  symmetric : ∀ᵐ x ∂volume.restrict Ω, (σ x).transpose = σ x
  balance : ∀ i, ∀ᵐ x ∂volume.restrict Ω, tensorDivergence σ x i + b i x = 0
  traction : ∀ i, ∀ᵐ x ∂s.restrict (frontier Ω), x ∈ Γ → (σ x *ᵥ L.normal x) i = t i x

variable {L} {Γ : Set (Vector n)}

theorem CauchyState.row (H : CauchyState L Γ σ b t) (hb : Bornology.IsBounded Ω)
    (i : Fin n) {g : Vector n → ℝ} (hg : ContDiff ℝ 1 g)
    (hz : ∀ᵐ x ∂s.restrict (frontier Ω), x ∉ Γ → g x = 0) :
    (∑ j, ∫ x in Ω, σ x i j * partialDeriv g j x) =
      (∫ x in Ω, g x * b i x) + ∫ x in frontier Ω, g x * t i x ∂s := by
  have h1 : (∑ j, ∫ x in Ω, partialDeriv (fun y => σ y i j) j x * g x) =
      -(∫ x in Ω, g x * b i x) := by
    rw [← integral_finsetSum, ← integral_neg]
    · apply integral_congr_ae
      filter_upwards [H.balance i] with x hx
      rw [← Finset.sum_mul]
      change tensorDivergence σ x i * g x = _
      rw [eq_neg_of_add_eq_zero_left hx]
      ring
    · exact fun j _ => bulkInt ((Korn.continuous_pd (H.smooth i j) j).mul hg.continuous) hb
  have h2 : (∑ j, ∫ x in frontier Ω, σ x i j * g x * L.normal x j ∂s) =
      ∫ x in frontier Ω, g x * t i x ∂s := by
    rw [← integral_finsetSum]
    · apply integral_congr_ae
      filter_upwards [H.traction i, hz] with x hx hz'
      by_cases h : x ∈ Γ
      · rw [← hx h, Matrix.mulVec, dotProduct, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      · simp [hz' h]
    · exact fun j _ => areaInt L hb j ((H.smooth i j).continuous.mul hg.continuous)
  have he := Finset.sum_congr (s₁ := Finset.univ) rfl
    (fun j _ => L.green hb j (H.smooth i j) hg)
  rw [Finset.sum_add_distrib, h1, h2] at he
  exact (neg_add_eq_iff_eq_add.mp he)

variable {hΩ : Bornology.IsBounded Ω} {V : Submodule ℝ (H1 hΩ)}
  {C : TensorField n (volume.restrict Ω)} {u : V}

set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

/-- A classical representative of the L² constitutive stress C ε(u). -/
def RepresentsStress (C : TensorField n (volume.restrict Ω)) (V : Submodule ℝ (H1 hΩ))
    (u : V) (σ : Vector n → Tensor n) : Prop :=
  ∀ i j, (stress (V := ↥V) C (strainOn V) (i,j) u : Vector n → ℝ) =ᵐ[volume.restrict Ω]
    fun x => σ x i j

private theorem stress_gradient (H : CauchyState L Γ σ b t) (hc : RepresentsStress C V u σ)
    (w : V) :
    internal C (strainOn V) u w =
      ∑ i, ∑ j, ⟪stress C (strainOn V) (i,j) u, derivativeOn V i j w⟫_ℝ := by
  let P := fun i j => stress C (strainOn V) (i,j) u
  have ps (i j) : P i j = P j i := by
    apply Lp.ext
    filter_upwards [hc i j, hc j i, H.symmetric] with x hi hj hx
    exact hi.trans ((congrArg (fun A => A j i) hx).trans hj.symm)
  let F := fun i j => ⟪P i j, derivativeOn V i j w⟫_ℝ
  have he (i j) : ⟪P i j, strainOn V (i,j) w⟫_ℝ =
      (1 / 2 : ℝ) * (F i j + F j i) := by
    change ⟪P i j, (1 / 2 : ℝ) • (derivativeOn V i j w + derivativeOn V j i w)⟫_ℝ = _
    rw [real_inner_smul_right, inner_add_right]
    unfold F
    rw [ps i j]
  simp only [internal, sum_apply, ContinuousLinearMap.bilinearComp_apply,
    innerSL_apply_apply, Fintype.sum_prod_type]
  change (∑ i, ∑ j, ⟪P i j, strainOn V (i,j) w⟫_ℝ) = ∑ i, ∑ j, F i j
  simp_rw [he, ← Finset.mul_sum, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => F j i)]
  ring

/-- Smooth tests in the admissible space have zero displacement off Γ. -/
def SmoothTest (Γ : Set (Vector n)) (s : Measure (Vector n)) (w : V) : Prop :=
  ∃ f : smoothFields n, w.val = smoothInH1 hΩ f ∧
    ∀ i, ∀ᵐ x ∂s.restrict (frontier Ω), x ∉ Γ → f.val i x = 0

private theorem gradient_pair (hc : RepresentsStress C V u σ)
    (w : V) (f : smoothFields n) (hf : w.val = smoothInH1 hΩ f) (i j : Fin n) :
    ⟪stress C (strainOn V) (i,j) u, derivativeOn V i j w⟫_ℝ =
      ∫ x in Ω, σ x i j * partialDeriv (f.val i) j x := by
    rw [L2.inner_def]
    apply integral_congr_ae
    have hd : (derivativeOn V i j w : Vector n → ℝ) =ᵐ[volume.restrict Ω]
        partialDeriv (f.val i) j := by
      change (w.val.val.snd i j : Vector n → ℝ) =ᵐ[volume.restrict Ω] _
      rw [hf]
      exact (smoothDerivative hΩ f i j).coeFn_toLp
    filter_upwards [hc i j, hd] with x hx hy
    rw [Real.inner_apply, hx, hy, mul_comm]

theorem CauchyState.test (H : CauchyState L Γ σ b t) (hc : RepresentsStress C V u σ)
    (τ : BoundaryTrace hΩ s) (w : V) (hw : SmoothTest Γ s w) :
    internal C (strainOn V) u w =
      load (displacementOn V) (τ.toMap.comp V.subtypeL) b t w := by
  obtain ⟨f, hf, hz⟩ := hw
  rw [stress_gradient H hc, load, add_apply, work_eq, work_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Eq.trans ?_ ((H.row hΩ i ((f.property i).of_le (by simp)) (hz i)).trans ?_)
  · exact Finset.sum_congr rfl fun j _ => gradient_pair hc w f hf i j
  · apply congrArg₂ (· + ·)
    · apply integral_congr_ae
      have hd : (displacementOn V w i : Vector n → ℝ) =ᵐ[volume.restrict Ω] f.val i := by
        change (w.val.val.fst i : Vector n → ℝ) =ᵐ[volume.restrict Ω] _
        rw [hf]
        exact (smoothComponent hΩ f i).coeFn_toLp
      filter_upwards [hd] with x hx
      rw [hx]
    · simp only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, hf]
      apply integral_congr_ae
      filter_upwards [τ.onSmooth f i] with x hx
      rw [hx]

/-- Pass from local balance to all admissible tests by continuity. -/
theorem CauchyState.weak (H : CauchyState L Γ σ b t) (hc : RepresentsStress C V u σ)
    (τ : BoundaryTrace hΩ s) (hd : Dense {w : V | SmoothTest Γ s w}) :
    IsWeakSolution (internal C (strainOn V))
      (load (displacementOn V) (τ.toMap.comp V.subtypeL) b t) u := by
  intro w
  exact isClosed_eq (internal C (strainOn V) u).continuous
    (load (displacementOn V) (τ.toMap.comp V.subtypeL) b t).continuous |>.closure_subset_iff.mpr
      (fun z hz => H.test hc τ z hz) (hd w)

/-- Classical Betti with body forces and mixed homogeneous supports.
No weak equation, global work identity or solution operator is an input. -/
theorem betti_from_cauchy {v : V} {ρ : Vector n → Tensor n}
    {g : VectorL2 Ω} {r : VirtualWork.Field n (s.restrict (frontier Ω))}
    (τ : BoundaryTrace hΩ s) (hd : Dense {w : V | SmoothTest Γ s w})
    (major : MajorSymmetric C)
    (H : CauchyState L Γ σ b t) (K : CauchyState L Γ ρ g r)
    (hu : RepresentsStress C V u σ) (hv : RepresentsStress C V v ρ) :
    (∑ i, ∫ x in Ω, displacementOn V v i x * b i x) +
      (∑ i, ∫ y in frontier Ω, τ.toMap v.val i y * t i y ∂s) =
    (∑ i, ∫ x in Ω, displacementOn V u i x * g i x) +
      (∑ i, ∫ y in frontier Ω, τ.toMap u.val i y * r i y ∂s) :=
  betti_anisotropic V C (τ.toMap.comp V.subtypeL) major b g t r
    (H.weak hu τ hd) (K.weak hv τ hd)

/-- For a fully traction-loaded body the smooth-test density follows from
the construction of the graph. No Korn or Dirichlet condition is required. -/
theorem dense_free_tests (hb : Bornology.IsBounded Ω) (s : Measure (Vector n)) :
    Dense {w : (⊤ : Submodule ℝ (H1 hb)) | SmoothTest univ s w} := by
  let lift : H1 hb → (⊤ : Submodule ℝ (H1 hb)) := fun x => ⟨x, trivial⟩
  have hl : Continuous lift := continuous_id.subtype_mk _
  intro w
  have h := mem_closure_image hl.continuousAt (denseRange_smoothInH1 hb w.val)
  exact closure_mono (show lift '' range (smoothInH1 hb) ⊆
    {z : (⊤ : Submodule ℝ (H1 hb)) | SmoothTest univ s z} from by
      rintro _ ⟨_, ⟨f, rfl⟩, rfl⟩
      exact ⟨f, rfl, fun _ => Eventually.of_forall fun _ hx => (hx trivial).elim⟩) h

/-- Smooth surface-only work, without requiring a trace on the completed space. -/
theorem CauchyState.surface_test (H : CauchyState L univ σ 0 t)
    (hc : RepresentsStress C V u σ) (w : V) (f : smoothFields n)
    (hf : w.val = smoothInH1 hΩ f) :
    internal C (strainOn V) u w = ∑ i, ∫ y in frontier Ω, f.val i y * t i y ∂s := by
  rw [stress_gradient H hc]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine (Finset.sum_congr rfl fun j _ => gradient_pair hc w f hf i j).trans ?_
  have he := H.row hΩ i (g := f.val i) ((f.property i).of_le (by simp))
    (Eventually.of_forall fun _ hx => (hx trivial).elim)
  have hz : (∫ x in Ω, f.val i x * (0 : VectorL2 Ω) i x) = 0 := by
    change (∫ x in Ω, f.val i x * (0 : Scalar Ω) x) = 0
    suffices he : (fun x => f.val i x * (0 : Scalar Ω) x) =ᵐ[volume.restrict Ω] (fun _ => (0 : ℝ)) by
      rw [integral_congr_ae he, integral_zero]
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict Ω)] with x hx
    rw [hx, Pi.zero_apply, mul_zero]
  rw [hz, zero_add] at he
  exact he

/-- Betti (35) directly from the two local equilibrium and traction laws. -/
theorem betti_classical {v : V} {ρ : Vector n → Tensor n}
    {r : VirtualWork.Field n (s.restrict (frontier Ω))}
    (major : MajorSymmetric C)
    (H : CauchyState L univ σ 0 t) (K : CauchyState L univ ρ 0 r)
    (hu : RepresentsStress C V u σ) (hv : RepresentsStress C V v ρ)
    (f g : smoothFields n) (hf : u.val = smoothInH1 hΩ f) (hg : v.val = smoothInH1 hΩ g) :
    (∑ i, ∫ y in frontier Ω, g.val i y * t i y ∂s) =
      ∑ i, ∫ y in frontier Ω, f.val i y * r i y ∂s := by
  rw [← H.surface_test hu v g hg, ← K.surface_test hv u f hf, internal_comm C _ major]

end LeanSolid.Elastostatics.Sobolev.Domain
