import Adapters.PDEAtlas.Overlap

open MeasureTheory Set
open scoped RealInnerProductSpace
namespace LeanSolid.PDEAtlas

variable {n : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin n)
variable {Ω : Set (EuclideanSpace ℝ (Fin n))}

/-- Insert patches by taking the new graph on its open region and keeping
the previous measure and normal on the complement. -/
theorem glue_patches (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (s : Finset (LeanSolid.Math.LipschitzPatch Ω)) :
    ∃ (μ : Measure X) (N : X → X), IsFiniteMeasure μ ∧ Measurable N ∧
      (∀ᵐ x ∂μ, x ∈ frontier Ω ∧ ‖N x‖ = 1) ∧
      ∀ p ∈ s, μ.restrict p.region = (graphArea p).restrict p.region ∧
        N =ᵐ[μ.restrict p.region] graphNormal p := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun _ => 0, inferInstance, measurable_const, by simp, by simp⟩
  | @insert p s _ ih =>
    obtain ⟨μ, N, hμ, hN, hfront, hlocal⟩ := ih
    let A := (graphArea p).restrict p.region
    let B := μ.restrict p.regionᶜ
    let F := p.region.piecewise (graphNormal p) N
    have hP := p.isOpen.measurableSet
    have ha : IsFiniteMeasure A := graphArea_finite_on p ho hb (Subset.refl _)
    have hb' : IsFiniteMeasure B := by unfold B; infer_instance
    have hap : ∀ᵐ x ∂A, x ∈ p.region := ae_restrict_mem hP
    have hbp : ∀ᵐ x ∂B, x ∉ p.region := ae_restrict_mem hP.compl
    refine ⟨A + B, F, inferInstance, (graphNormal_measurable p).piecewise hP hN, ?_, ?_⟩
    · apply ae_add_measure_iff.mpr
      constructor
      · filter_upwards [hap, ae_restrict_of_ae (graphArea_on_frontier p ho)] with x hx hf
        exact ⟨hf hx, by simp [F, hx, graphNormal, p.unitNormal_norm]⟩
      · filter_upwards [hbp, ae_restrict_of_ae hfront] with x hx hf
        simpa [F, hx] using hf
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hq
    · have he : (A + B).restrict q.region = A := by
        unfold A B
        rw [Measure.restrict_add, Measure.restrict_restrict hP,
          Measure.restrict_restrict hP]
        simp
      rw [he]
      refine ⟨rfl, ?_⟩
      filter_upwards [hap] with x hx
      simp [F, hx]
    obtain ⟨he, hn⟩ := hlocal q hq
    have hQ := q.isOpen.measurableSet
    obtain ⟨harea, hnormal⟩ := patch_agreement p q ho hb (q.isOpen.inter p.isOpen)
      inter_subset_right inter_subset_left
    constructor
    · rw [Measure.restrict_add]
      have h1 : A.restrict q.region = (μ.restrict q.region).restrict p.region := by
        unfold A
        rw [he, Measure.restrict_restrict hQ, Measure.restrict_restrict hP,
          inter_comm p.region, harea]
      have h2 : B.restrict q.region = (μ.restrict q.region).restrict p.regionᶜ := by
        unfold B
        rw [Measure.restrict_restrict hQ, Measure.restrict_restrict hP.compl, inter_comm]
      rw [h1, h2, Measure.restrict_add_restrict_compl hP, he]
    · rw [Measure.restrict_add]
      apply ae_add_measure_iff.mpr
      constructor
      · have h : graphNormal p =ᵐ[A.restrict q.region] graphNormal q := by
          unfold A
          rw [Measure.restrict_restrict hQ]
          exact hnormal
        filter_upwards [h, ae_restrict_of_ae hap] with x hx hp
        simpa [F, hp] using hx
      · unfold Filter.EventuallyEq at hn
        rw [ae_restrict_iff' hQ] at hn ⊢
        filter_upwards [hbp, ae_restrict_of_ae hn] with x hx h
        simpa [F, hx] using h

theorem lipschitz_surface (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : LeanSolid.Math.HasLipschitzGraphBoundary Ω) :
    ∃ (μ : Measure X) (N : X → X), IsFiniteMeasure μ ∧ Measurable N ∧
      (∀ᵐ x ∂μ, x ∈ frontier Ω ∧ ‖N x‖ = 1) ∧
      ∀ x ∈ frontier Ω, ∃ p : LeanSolid.Math.LipschitzPatch Ω, x ∈ p.region ∧
        μ.restrict p.region = (graphArea p).restrict p.region ∧
        N =ᵐ[μ.restrict p.region] graphNormal p := by
  obtain ⟨s, hs⟩ := hg.finite_cover hb
  obtain ⟨μ, N, hi, hm, hf, hl⟩ := glue_patches ho hb s
  refine ⟨μ, N, hi, hm, hf, ?_⟩
  intro x hx
  obtain ⟨p, hp, hpx⟩ := mem_iUnion₂.mp (hs hx)
  exact ⟨p, hpx, hl p hp⟩

end LeanSolid.PDEAtlas
