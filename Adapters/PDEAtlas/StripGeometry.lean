import Adapters.PDEAtlas.StripBound
import Adapters.PDEAtlas.LayerCover

open MeasureTheory Set Metric Filter
open scoped Topology NNReal
noncomputable section
namespace LeanSolid.PDEAtlas
variable {n : ℕ} {Ω D : Set (EuclideanSpace ℝ (Fin n))}
  (p : LeanSolid.Math.LipschitzPatch Ω)
local notation "X" => EuclideanSpace ℝ (Fin n)
local notation "Y" => EuclideanSpace ℝ (Fin (n-1))

def chartDepth (x : X) : ℝ := (p.coord x).2 - p.height (p.coord x).1

theorem chartDepth_lip : ∃ C : ℝ≥0, LipschitzWith C (chartDepth p) := by
  have h := p.coord.toContinuousLinearMap.lipschitzWith
  have h₁ : LipschitzWith 1 (Prod.fst : Y × ℝ → Y) := by
    apply LipschitzWith.of_dist_le_mul
    intro a b
    simp [Prod.dist_eq]
  have h₂ : LipschitzWith 1 (Prod.snd : Y × ℝ → ℝ) := by
    apply LipschitzWith.of_dist_le_mul
    intro a b
    simp [Prod.dist_eq]
  exact ⟨_,(h₂.comp h).sub (p.lip.comp (h₁.comp h))⟩

theorem chart_foot_dist (y : Y) (t : ℝ) :
    dist (stripChart p.coord p.height p.lip.continuous (y,t)) (stripFoot p y) ≤
      ‖p.coord.symm.toContinuousLinearMap‖ * |t| := by
  change dist (p.coord.symm (y,t + p.height y)) (p.coord.symm (y,p.height y)) ≤ _
  have h := p.coord.symm.toContinuousLinearMap.lipschitzWith.dist_le_mul
    (y,t + p.height y) (y,p.height y)
  simp only [Prod.dist_eq, dist_self, Real.dist_eq, add_sub_cancel_right,
    max_eq_right (abs_nonneg t), coe_nnNorm] at h
  exact h

theorem chart_reconstruct (x : X) :
    stripChart p.coord p.height p.lip.continuous ((p.coord x).1,chartDepth p x) = x := by
  change p.coord.symm ((p.coord x).1, (p.coord x).2 - p.height (p.coord x).1 +
    p.height (p.coord x).1) = x
  rw [sub_add_cancel, Prod.mk.eta, p.coord.symm_apply_apply]

theorem strip_inside {B : Set Y} (hb : IsCompact B)
    (hr : stripFoot p '' B ⊆ p.region) (L : ℝ) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, patchStrip p B (L*r) ⊆ Ω := by
  obtain ⟨δ,hδ,hsub⟩ := (hb.image (stripFoot_continuous p)).exists_cthickening_subset_open
    p.isOpen hr
  have hs : ∀ᶠ r : ℝ in 𝓝[>] 0, ‖p.coord.symm.toContinuousLinearMap‖ * (L*r) < δ :=
    ((continuous_const.mul (continuous_const.mul continuous_id) :
      Continuous (fun r : ℝ => ‖p.coord.symm.toContinuousLinearMap‖ * (L*r))).continuousAt
        (x := 0)).continuousWithinAt.eventually (gt_mem_nhds (by change ‖p.coord.symm.toContinuousLinearMap‖ * (L*0) < δ; simpa using hδ))
  filter_upwards [hs] with r h
  rintro x ⟨⟨y,t⟩,⟨hy,ht⟩,rfl⟩
  change 0 < t ∧ t ≤ L*r at ht
  have hd := chart_foot_dist p y t
  rw [abs_of_pos ht.1] at hd
  have hm := hsub (thickening_subset_cthickening _ _
    (mem_thickening_iff.mpr ⟨_,mem_image_of_mem _ hy,hd.trans_lt
      ((mul_le_mul_of_nonneg_left ht.2 (norm_nonneg _)).trans_lt h)⟩))
  apply (p.agrees _ hm).mpr
  change p.height (p.coord (p.coord.symm (y,t+p.height y))).1 <
    (p.coord (p.coord.symm (y,t+p.height y))).2
  simpa using ht.1

/-- A shrunken neighborhood controls both the nearest support point
and the vertical foot, even when the foot belongs to the traction side. -/
theorem local_strip_cover (ho : IsOpen Ω) (hd : IsClosed D) (hD : D ⊆ frontier Ω)
    {z : X} (hz : z ∈ frontier Ω) (hp : z ∈ p.region) :
    ∃ U : Set X, IsOpen U ∧ z ∈ U ∧ ∃ B : Set Y, IsCompact B ∧
      stripFoot p '' B ⊆ p.region ∩ D ∧ ∃ L : ℝ, 0 < L ∧ ∃ A : ℝ, 0 < A ∧
      ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ d ∈ D ∩ U, ∀ x ∈ Ω, dist x d < 5*r →
        x ∈ mixedTube Ω D (A*r) ∨ x ∈ patchStrip p B (L*r) := by
  let F := fun x => stripFoot p (p.coord x).1
  have hc : Continuous F := (stripFoot_continuous p).comp p.coord.continuous.fst
  have hf : F z = z := by
    unfold F stripFoot
    rw [(p.frontier_iff ho hp).mp hz,Prod.mk.eta,p.coord.symm_apply_apply]
  obtain ⟨a,ha,hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((p.isOpen.inter (p.isOpen.preimage hc)).mem_nhds
      (show z ∈ p.region ∩ F ⁻¹' p.region from ⟨hp,show F z ∈ _ by rwa [hf]⟩))
  let B := (fun x => (p.coord x).1) '' (closedBall z a ∩ F ⁻¹' D)
  have hb : IsCompact B :=
    ((isCompact_closedBall z a).inter_right (hd.preimage hc)).image p.coord.continuous.fst
  obtain ⟨C,hC⟩ := chartDepth_lip p
  let L := 5*((C : ℝ)+1)
  let V := ‖p.coord.symm.toContinuousLinearMap‖
  have hv : 0 ≤ V := norm_nonneg _
  have hL : 0 < L := by unfold L; positivity
  refine ⟨ball z (a/2),isOpen_ball,mem_ball_self (by positivity),B,hb,?_,L,hL,
    6+V*L,by positivity,?_⟩
  · rintro _ ⟨_,⟨x,⟨hx,hx'⟩,rfl⟩,rfl⟩
    exact ⟨(hball hx).2,hx'⟩
  have hsm : ∀ᶠ r : ℝ in 𝓝[>] 0, 5*r < a/2 :=
    ((continuous_const.mul continuous_id : Continuous (fun r : ℝ => 5*r)).continuousAt
      (x := 0)).continuousWithinAt.eventually (gt_mem_nhds (by simp [ha]))
  filter_upwards [hsm,self_mem_nhdsWithin] with r hsm' hr
  change 0 < r at hr
  intro d hd' x hx hdist
  have hdreg := (hball (show d ∈ closedBall z a from
    mem_closedBall.mpr ((mem_ball.mp hd'.2).le.trans (by linarith)))).1
  have hzero : chartDepth p d = 0 :=
    sub_eq_zero.mpr ((p.frontier_iff ho hdreg).mp (hD hd'.1)).symm
  have hdepth := hC.dist_le_mul x d
  rw [hzero,dist_zero_right,Real.norm_eq_abs] at hdepth
  have ht : |chartDepth p x| ≤ L*r := by
    refine (hdepth.trans (mul_le_mul_of_nonneg_left hdist.le C.coe_nonneg)).trans ?_
    unfold L
    linarith
  have hfoot := chart_foot_dist p (p.coord x).1 (chartDepth p x)
  rw [chart_reconstruct] at hfoot
  have hnear : dist x (F x) < (6+V*L)*r :=
    (hfoot.trans (mul_le_mul_of_nonneg_left ht hv)).trans_lt (by linarith)
  have hdx : dist x d < (6+V*L)*r := hdist.trans_le (by
    nlinarith [mul_nonneg hv hL.le])
  have hsmall := hsm'.le
  · have hxb : x ∈ closedBall z a := mem_closedBall.mpr
      ((dist_triangle x d z).trans (by linarith [mem_ball.mp hd'.2]))
    have hxreg := (hball hxb).1
    have hfreg : F x ∈ p.region := (hball hxb).2
    by_cases hy : F x ∈ D
    · right
      exact ⟨((p.coord x).1,chartDepth p x),
        ⟨⟨x,⟨hxb,hy⟩,rfl⟩,sub_pos.mpr ((p.agrees x hxreg).mp hx),
          (le_abs_self _).trans ht⟩,chart_reconstruct p x⟩
    left
    have hfr : F x ∈ frontier Ω := by
      apply (p.frontier_iff ho hfreg).mpr
      simp [F,stripFoot]
    exact ⟨⟨hx,mem_thickening_iff.mpr ⟨d,hd'.1,hdx⟩⟩,
      mem_thickening_iff.mpr ⟨F x,⟨hfr,hy⟩,hnear⟩⟩


end LeanSolid.PDEAtlas
