module

public import LeanSolid.Noether.Subgroups
public import LeanSolid.Noether.Induced
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Uniqueness and composition of induced transformations in a regular
chart in which the parameter reads the coordinate displacement. -/

@[expose] public section
noncomputable section
open Filter
open scoped ContDiff Topology
namespace LeanSolid.Noether

variable {E P V M D : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup V]
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    {C : AmbientChart E M} {A : E → V} {L : E →L[ℝ] P} {F : P → E}

/-- In an induced chart all the parameters are recoverable from the
base displacement. No pure vertical parameter is left over. -/
structure InducedProjection (C : AmbientChart E M) (L : E →L[ℝ] P) (D : Type*)
    [NormedAddCommGroup D] [NormedSpace ℝ D] where
  base : M → D
  onto : Function.Surjective base
  read : P →ₗ[ℝ] (D → D)
  faithful : Function.Injective read
  displacement : ∀ᶠ w in 𝓝 (0:E), ∀ z,
    base (C.act w z) = base z + read (L w) (base z)

namespace InducedProjection

theorem unique_lift (b : InducedProjection C L D) (h : SymmetryChart C A L F) :
    ∀ᶠ w in 𝓝 ((0:E),(0:E)), A w.1 = 0 → A w.2 = 0 →
      (∀ z, b.base (C.act w.1 z) = b.base (C.act w.2 z)) → w.1 = w.2 := by
  have ha : Tendsto Prod.fst (𝓝 ((0:E),(0:E))) (𝓝 0) := continuous_fst.continuousAt
  have hb : Tendsto Prod.snd (𝓝 ((0:E),(0:E))) (𝓝 0) := continuous_snd.continuousAt
  filter_upwards [ha.eventually b.displacement,hb.eventually b.displacement,
    ha.eventually h.covers,hb.eventually h.covers] with w h1 h2 hu hv
  intro hw hw' he
  have hl : L w.1 = L w.2 := by
    apply b.faithful
    funext x
    obtain ⟨z,rfl⟩ := b.onto x
    exact add_left_cancel ((h1 z).symm.trans ((he z).trans (h2 z)))
  exact (hu hw).symm.trans ((congrArg F hl).trans (hv hw'))

theorem projected (b : InducedProjection C L D) (h : SymmetryChart C A L F) :
    ∀ᶠ p in 𝓝 (0:P), ∀ z, b.base (C.act (F p) z) = b.base z + b.read p (b.base z) := by
  have hf : Tendsto F (𝓝 0) (𝓝 0) := by simpa only [h.base] using h.smooth.continuousAt.tendsto
  filter_upwards [hf.eventually b.displacement,h.exactness] with p hp he
  intro z
  rw [hp,he.1]

/-- The lift along the straight base path (18) exists near the identity.
The entire lifted transformation preserves the residual equation. -/
theorem straight_lift (b : InducedProjection C L D) (h : SymmetryChart C A L F) (p : P) :
    ∀ᶠ t in 𝓝 (0:ℝ), A (F (t • p)) = 0 ∧
      ∀ z, b.base (C.act (F (t • p)) z) = inducedBase (b.read p) t (b.base z) := by
  have hn : Tendsto (fun t : ℝ => t • p) (𝓝 0) (𝓝 0) := by
    have ht : Continuous (fun t : ℝ => t • p) := continuous_id.smul continuous_const
    simpa only [zero_smul] using ht.tendsto 0
  filter_upwards [hn.eventually (b.projected h),hn.eventually h.exactness] with t ht he
  exact ⟨he.2,fun z => by rw [ht,map_smul]; rfl⟩

/-- Composition on the full space agrees with substitution of the
base displacements, in the same order. -/
theorem composition (b : InducedProjection C L D) (h : SymmetryChart C A L F) :
    ∀ᶠ w in 𝓝 ((0:P),(0:P)), ∃ p, A (F p) = 0 ∧
      C.act (F p) = C.act (F w.1) * C.act (F w.2) ∧
      ∀ x, b.read p x = b.read w.2 x + b.read w.1 (x + b.read w.2 x) := by
  have hm : Tendsto (SymmetryChart.product C L F) (𝓝 0) (𝓝 0) := by
    simpa only [h.operations.2.1] using h.operations.1.continuousAt.tendsto
  have ha : Tendsto Prod.fst (𝓝 ((0:P),(0:P))) (𝓝 0) := continuous_fst.continuousAt
  have hb : Tendsto Prod.snd (𝓝 ((0:P),(0:P))) (𝓝 0) := continuous_snd.continuousAt
  filter_upwards [ha.eventually (b.projected h),hb.eventually (b.projected h),
    hm.eventually (b.projected h),hm.eventually h.exactness,h.composition]
    with w h1 h2 h3 he hc
  let p := SymmetryChart.product C L F w
  refine ⟨p,he.2,hc,?_⟩
  intro x
  obtain ⟨z,rfl⟩ := b.onto x
  have hh : b.base (C.act (F p) z) = b.base z + b.read p (b.base z) := h3 z
  change C.act (F p) = _ at hc
  rw [hc,Equiv.Perm.mul_apply,h1,h2,add_assoc] at hh
  exact (add_left_cancel hh).symm


theorem inversion (b : InducedProjection C L D) (h : SymmetryChart C A L F) :
    ∀ᶠ p in 𝓝 (0:P), ∃ q, A (F q) = 0 ∧ C.act (F q) = (C.act (F p))⁻¹ ∧
      ∀ x, b.read q (x + b.read p x) = -b.read p x := by
  have hi : Tendsto (SymmetryChart.reverse C L F) (𝓝 0) (𝓝 0) := by
    simpa only [h.operations.2.2.2] using h.operations.2.2.1.continuousAt.tendsto
  filter_upwards [b.projected h,hi.eventually (b.projected h),hi.eventually h.exactness,
    h.inverse] with p hp hq he hc
  let q := SymmetryChart.reverse C L F p
  refine ⟨q,he.2,hc,?_⟩
  intro x
  obtain ⟨z,rfl⟩ := b.onto x
  have hh := hq (C.act (F p) z)
  change C.act (F (SymmetryChart.reverse C L F p)) = _ at hc
  rw [hc,show (C.act (F p))⁻¹ (C.act (F p) z) = z from (C.act (F p)).symm_apply_apply z,hp,add_assoc] at hh
  exact eq_neg_of_add_eq_zero_right (add_left_cancel (hh.symm.trans (add_zero (b.base z)).symm))

end InducedProjection
end LeanSolid.Noether
