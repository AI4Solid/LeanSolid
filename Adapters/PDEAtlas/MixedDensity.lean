import Adapters.PDEAtlas.Graph
import PDE.Spaces.Sobolev.Approximation.Density.Global
import LeanSolid.Math.BoundedApproximation
import LeanSolid.Elastostatics.SupportKernel

open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open LeanSolid.Elastostatics.Sobolev.Domain
noncomputable section
namespace LeanSolid.PDEAtlas
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
  (hb : Bornology.IsBounded (coordinates '' Ω))

def bulkValue : H1 hb →L[ℝ] VectorL2 (coordinates '' Ω) :=
  (WithLp.fstL 2 ℝ (VectorL2 _) (MatrixL2 _)).comp (H1 hb).subtypeL

/-- The completed domain graph contains no independent gradient over the
zero displacement. This uses uniqueness of distributional derivatives. -/
theorem bulkValue_injective (ho : IsOpen Ω) : Function.Injective (bulkValue hb) := by
  intro u v he
  change u.val.fst = v.val.fst at he
  let pull := Lp.compMeasurePreservingₗᵢ ℝ coordinates (coordinates_measurePreservingOn Ω)
    (p := 2) (E := ℝ)
  have eq (i : Fin n) : componentW12 Ω hb i u = componentW12 Ω hb i v := by
    apply WkpSpaceOn.ext_of_base_ae ho
    change ⇑(rowMap Ω i (baseIndex n 1) u.val) =ᵐ[_] ⇑(rowMap Ω i (baseIndex n 1) v.val)
    simp only [rowMap, firstOrderRows_baseIndex]
    change ⇑(pull (u.val.fst i)) =ᵐ[_] ⇑(pull (v.val.fst i))
    rw [he]
  apply Subtype.ext
  apply WithLp.ofLp_injective
  apply Prod.ext he
  apply PiLp.ext
  intro i
  apply PiLp.ext
  intro j
  have e := congrArg (fun w : WkpSpaceOn n 1 2 Ω => w.val (singleDerivIndex n j)) (eq i)
  change rowMap Ω i (singleDerivIndex n j) u.val =
    rowMap Ω i (singleDerivIndex n j) v.val at e
  simp only [rowMap, firstOrderRows_singleDerivIndex] at e
  exact pull.injective e

variable {s : Measure (Fin n → ℝ)} (τ : BoundaryTrace hb s) (Γ : Set (Fin n → ℝ))

/-- Reduction to bounded bulk approximation. The antecedent is an analytic
obligation on the actual trace kernel, independent of the definition of H¹. -/
theorem dense_supported_of_bounded_bulk (ho : IsOpen Ω) (hm : MeasurableSet Γ)
    (ha : ∀ u : supportKernel τ Γ, ∃ R : ℝ, ∀ ε : ℝ, 0 < ε →
      ∃ f : smoothFields n, (∀ i, ∀ᵐ x ∂s.restrict (frontier (coordinates '' Ω)),
        x ∉ Γ → f.val i x = 0) ∧ ‖smoothInH1 hb f‖ ≤ R ∧
        dist (bulkValue hb u.val) (bulkValue hb (smoothInH1 hb f)) < ε) :
    Dense {w : supportKernel τ Γ | SmoothTest Γ s w} := by
  let : InnerProductSpace ℝ (H1 hb) := Submodule.innerProductSpace (H1 hb)
  let S := (LinearMap.range (smoothInH1 hb)) ⊓ supportKernel τ Γ
  intro u
  obtain ⟨R,hR⟩ := ha u
  have h : u.val ∈ S.topologicalClosure := by
    apply LeanSolid.Math.mem_closure_of_bounded_image (bulkValue hb)
      (bulkValue_injective hb ho) S _ R
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨f,hf,hr,he⟩ := hR ε hε
    have hk : smoothInH1 hb f ∈ supportKernel τ Γ := by
      rw [mem_supportKernel τ Γ hm]
      intro i
      filter_upwards [τ.onSmooth f i, hf i] with x hx hy
      rw [hx]
      exact hy
    exact ⟨_, ⟨smoothInH1 hb f, ⟨⟨⟨f,rfl⟩,hk⟩,hr⟩,rfl⟩,he⟩
  rw [closure_subtype]
  change u.val ∈ closure _
  apply closure_mono (s := (S : Set (H1 hb))) _ h
  rintro w ⟨⟨f,rfl⟩,hw⟩
  refine ⟨⟨_,hw⟩, ⟨f,rfl,?_⟩,rfl⟩
  intro i
  have hz := (mem_supportKernel τ Γ hm _).mp hw i
  filter_upwards [τ.onSmooth f i, hz] with x hx hy
  rw [← hx]
  exact hy

/-- Two-scale reduction for the actual mixed trace kernel. -/
theorem dense_supported_of_paired_bulk (ho : IsOpen Ω) (hm : MeasurableSet Γ)
    (ha : ∀ u : supportKernel τ Γ, ∃ R : ℝ, ∀ ε : ℝ, 0 < ε →
      ∃ B : ℝ, ∀ δ : ℝ, 0 < δ → ∃ a f : smoothFields n, (∀ i, ∀ᵐ x ∂s.restrict (frontier (coordinates '' Ω)),
        x ∉ Γ → f.val i x = 0) ∧ ‖smoothInH1 hb a‖ ≤ R ∧ ‖smoothInH1 hb f‖ ≤ B ∧
        dist (bulkValue hb u.val) (bulkValue hb (smoothInH1 hb a)) < ε ∧
        dist (bulkValue hb (smoothInH1 hb a)) (bulkValue hb (smoothInH1 hb f)) < δ) :
    Dense {w : supportKernel τ Γ | SmoothTest Γ s w} := by
  let : InnerProductSpace ℝ (H1 hb) := Submodule.innerProductSpace (H1 hb)
  let S := (LinearMap.range (smoothInH1 hb)) ⊓ supportKernel τ Γ
  intro u
  obtain ⟨R,hR⟩ := ha u
  have h : u.val ∈ S.topologicalClosure := by
    apply LeanSolid.Math.mem_closure_of_paired_image (bulkValue hb)
      (bulkValue_injective hb ho) S _ R

    intro ε hε
    obtain ⟨B,hB⟩ := hR ε hε
    refine ⟨B, fun δ hδ => ?_⟩
    obtain ⟨a,f,hf,hr,hbnd,he,hclose⟩ := hB δ hδ
    have hk : smoothInH1 hb f ∈ supportKernel τ Γ := by
      rw [mem_supportKernel τ Γ hm]
      intro i
      filter_upwards [τ.onSmooth f i, hf i] with x hx hy
      rw [hx]
      exact hy
    exact ⟨smoothInH1 hb a, smoothInH1 hb f, ⟨⟨f,rfl⟩,hk⟩,hr,hbnd,he,hclose⟩
  rw [closure_subtype]
  change u.val ∈ closure _
  apply closure_mono (s := (S : Set (H1 hb))) _ h
  rintro w ⟨⟨f,rfl⟩,hw⟩
  refine ⟨⟨_,hw⟩, ⟨f,rfl,?_⟩,rfl⟩
  intro i
  have hz := (mem_supportKernel τ Γ hm _).mp hw i
  filter_upwards [τ.onSmooth f i, hz] with x hx hy
  rw [← hx]
  exact hy

end LeanSolid.PDEAtlas
