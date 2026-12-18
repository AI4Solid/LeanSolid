module

public import LeanSolid.Noether.Regular
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! Local integration in the reconstructed symmetry chart. -/

@[expose] public section
noncomputable section
open Filter Set Metric
open scoped ContDiff Topology
namespace LeanSolid.Noether

variable {E P V M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup V]
    {C : AmbientChart E M} {A : E → V} {L : E →L[ℝ] P} {F : P → E}

namespace SymmetryChart

/-- Parameter composition induced by the ambient chart. -/
def product (C : AmbientChart E M) (L : E →L[ℝ] P) (F : P → E) (w : P × P) :=
  L (C.mul (F w.1,F w.2))

/-- Parameter of the reverse transformation, near zero. -/
def reverse (C : AmbientChart E M) (L : E →L[ℝ] P) (F : P → E) (p : P) :=
  L (C.rev (F p))

theorem operations (h : SymmetryChart C A L F) :
    ContDiffAt ℝ ∞ (product C L F) 0 ∧ product C L F 0 = 0 ∧
    ContDiffAt ℝ ∞ (reverse C L F) 0 ∧ reverse C L F 0 = 0 := by
  have hm : ContDiffAt ℝ ∞ C.mul (F 0,F 0) := by rw [h.base]; exact C.smooth_mul
  have hr : ContDiffAt ℝ ∞ C.rev (F 0) := by rw [h.base]; exact C.smooth_rev
  refine ⟨?_,?_,?_,?_⟩
  · have hh : ContDiffAt ℝ ∞ (fun w : P × P => (F w.1,F w.2)) 0 :=
      (h.smooth.comp 0 contDiffAt_fst).prodMk (h.smooth.comp 0 contDiffAt_snd)
    exact L.contDiff.contDiffAt.comp _ (hm.comp (f := fun w : P × P => (F w.1,F w.2)) 0 hh)
  · simp [product,h.base,C.mul_zero]
  · exact L.contDiff.contDiffAt.comp _ (hr.comp _ h.smooth)
  · simp [reverse,h.base,C.rev_zero]

theorem unit_inverse (h : SymmetryChart C A L F) :
    let μ := product C L F
    let i := reverse C L F
    ∀ᶠ p in 𝓝 (0:P), μ (0,p) = p ∧ μ (p,0) = p ∧
      μ (i p,p) = 0 ∧ μ (p,i p) = 0 := by
  intro μ i
  obtain ⟨hs,hz,hr,h0⟩ := h.operations
  have hm : Tendsto μ (𝓝 0) (𝓝 0) := by simpa only [hz] using hs.continuousAt.tendsto
  have hi : Tendsto i (𝓝 0) (𝓝 0) := by simpa only [h0] using hr.continuousAt.tendsto
  have a := @tendsto_id P (𝓝 0)
  have b : Tendsto (fun _ : P => (0:P)) (𝓝 0) (𝓝 0) := tendsto_const_nhds
  have law {f g k : P → P} (hf : Tendsto f (𝓝 0) (𝓝 0))
      (hg : Tendsto g (𝓝 0) (𝓝 0)) (hk : Tendsto k (𝓝 0) (𝓝 0)) :
      ∀ᶠ p in 𝓝 (0:P), C.act (F (f p)) * C.act (F (g p)) = C.act (F (k p)) →
        μ (f p,g p) = k p := by
    have hh := hf.prodMk_nhds hg
    filter_upwards [hh.eventually h.composition,
      ((hm.comp hh).prodMk_nhds hk).eventually h.faithful] with p hp he
    exact fun ha => he (hp.trans ha)
  filter_upwards [law b a a,law a b a,law hi a b,law a hi b,h.inverse]
    with p hl hr' hi' hj hh
  have he : C.act (F (i p)) = (C.act (F p))⁻¹ := hh
  exact ⟨hl (by simp [h.base,C.base]),hr' (by simp [h.base,C.base]),
    hi' (by simp [he,h.base,C.base]),hj (by simp [he,h.base,C.base])⟩


/-- Every generator of the reconstructed chart integrates to an actual
local one-parameter symmetry. The time derivative is computed in the
original ambient coordinates. -/
theorem integrate [CompleteSpace P] (h : SymmetryChart C A L F) (a : P) :
    ∃ c : ℝ → E, c 0 = 0 ∧ HasDerivAt c (fderiv ℝ F 0 a) 0 ∧
      ∀ᶠ t in 𝓝 (0:ℝ), A (c t) = 0 ∧
        ∀ᶠ s in 𝓝 (0:ℝ), C.act (c (t+s)) = C.act (c t) * C.act (c s) := by
  let μ := product C L F
  have hs : ContDiffAt ℝ 2 μ 0 := h.operations.1.of_le (by simp)
  obtain ⟨r,hr,hu⟩ := Metric.eventually_nhds_iff_ball.mp
    (h.unit_inverse.and h.exactness)
  obtain ⟨δ,hδ,hd⟩ := Metric.eventually_nhds_iff_ball.mp
    ((hs.eventually (by simp)).and h.composition)
  obtain ⟨η,hη,hassoc⟩ := Metric.eventually_nhds_iff_ball.mp h.assoc
  let S := ball (0:P) r ∩ ball (0:P) δ ∩ ball (0:P) η
  have ho : IsOpen S := (isOpen_ball.inter isOpen_ball).inter isOpen_ball
  have hz : (0:P) ∈ S :=
    ⟨⟨mem_ball_self hr,mem_ball_self hδ⟩,mem_ball_self hη⟩
  have pair {u v : P} (hu : u ∈ S) (hv : v ∈ S) : (u,v) ∈ ball (0:P × P) δ := by
    rw [mem_ball,Prod.dist_eq,max_lt_iff]
    exact ⟨hu.1.2,hv.1.2⟩
  have ha (u : P) (hu : u ∈ S) (v : P) (hv : v ∈ S) :
      ∀ᶠ w in 𝓝 (0:P), μ (μ (u,v),w) = μ (u,μ (v,w)) := by
    filter_upwards [ho.mem_nhds hz] with w hw
    apply hassoc (u,v,w)
    rw [mem_ball,Prod.dist_eq,max_lt_iff]
    refine ⟨hu.2,?_⟩
    rw [Prod.dist_eq,max_lt_iff]
    exact ⟨hv.2,hw.2⟩
  obtain ⟨p,ε,he,hp,hp',hm,hl⟩ := exists_localOneParameter_of_chartMultiplication μ S ho hz
    (fun _ hx _ hy => (hd _ (pair hx hy)).1)
    (fun b hb => (hu b hb.1.1).1.1) (fun b hb => (hu b hb.1.1).1.2.1) ha a
  have hder : HasFDerivAt F (fderiv ℝ F 0) (p 0) := by
    rw [hp]
    exact (h.smooth.differentiableAt (by simp)).hasFDerivAt
  refine ⟨F ∘ p,by simp [hp,h.base],hder.comp_hasDerivAt 0 hp',?_⟩
  have hn := isOpen_Ioo.mem_nhds (show (0:ℝ) ∈ Ioo (-ε) ε from ⟨neg_lt_zero.mpr he,he⟩)
  filter_upwards [hn] with t ht
  refine ⟨(hu _ (hm t ht).1.1.1).2.2,?_⟩
  filter_upwards [hn,hl t ht] with s hs' hij
  simp only [Function.comp_apply,hij]
  exact (hd _ (pair (hm t ht).1 (hm s hs').1)).2

end SymmetryChart
end LeanSolid.Noether
