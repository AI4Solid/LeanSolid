module

public import LeanSolid.RigidBody.GraspingTrace
public import LeanSolid.RigidBody.GraspingPieces
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! From an oriented piecewise regular outline to four distinct fingers. -/
@[expose] public section
noncomputable section
namespace LeanSolid.RigidBody.Grasping

open LeanSolid.Math Filter Set Metric
open scoped RealInnerProductSpace Topology

local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "e₂" => EuclideanSpace.equiv (Fin 2) ℝ

/-- Euclidean speed in Cartesian plane coordinates. -/
def outlineSpeed (v : Vector 2) := Real.sqrt (v 0 ^ 2 + v 1 ^ 2)

/-- Inward unit normal to a nonzero tangent when the body lies on
the left of the parametrized boundary. -/
def leftNormal (v : Vector 2) : Vector 2 :=
  ![-v 1 / outlineSpeed v,v 0 / outlineSpeed v]

/-- Boundary data for a planar body. The curve on the unit interval is
closed and traverses the boundary with material to its left. Outside
finitely many joints it has nonvanishing continuous velocity. The final
condition is the regular-point finger rule in that orientation. -/
structure OrientedOutline (K : Set E₂) (A : E₂ → E₂ → Prop) where
  p : ℝ → Vector 2
  v : ℝ → Vector 2
  joints : Finset ℝ
  closed : p 0 = p 1
  continuous : ContinuousOn p (Icc 0 1)
  covers : p '' Icc 0 1 = (e₂) '' frontier K
  regular : ∀ t ∈ Ioo (0:ℝ) 1, t ∉ joints →
    HasDerivAt p (v t) t ∧ ContinuousAt v t ∧ v t ≠ 0
  finger : ∀ t ∈ Ioo (0:ℝ) 1, t ∉ joints →
    A ((e₂).symm (p t)) ((e₂).symm (leftNormal (v t)))

theorem outlineSpeed_pos {v : Vector 2} (hv : v ≠ 0) : 0 < outlineSpeed v := by
  apply Real.sqrt_pos.mpr
  by_contra! h
  apply hv
  funext i
  fin_cases i <;> simp <;> nlinarith [sq_nonneg (v 0),sq_nonneg (v 1)]

variable {K : Set E₂} {A : E₂ → E₂ → Prop}

/-- The oriented arclength frame is calculated from velocity. No data
on inscribed circles, curvature or contact pairs are needed. -/
def OrientedOutline.trace (T : OrientedOutline K A) : BoundaryTrace K where
  p := T.p
  normal := fun t => leftNormal (T.v t)
  speed := fun t => outlineSpeed (T.v t)
  regular := Ioo (0:ℝ) 1 \ (T.joints : Set ℝ)
  closed := T.closed
  continuous := T.continuous
  covers := T.covers
  open_regular := isOpen_Ioo.sdiff T.joints.isClosed
  inside := sdiff_subset
  finite_breaks := ⟨T.joints,fun _ ht hj => ⟨ht,hj⟩⟩
  unit := by
    intro t ht
    have hn := (outlineSpeed_pos (T.regular t ht.1 ht.2).2.2).ne'
    have he : outlineSpeed (T.v t) ^ 2 = T.v t 0 ^ 2 + T.v t 1 ^ 2 :=
      Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
    simp only [leftNormal,Matrix.cons_val_zero,Matrix.cons_val_one,div_pow,neg_sq]
    rw [← add_div,add_comm,← he,div_self (pow_ne_zero _ hn)]
  continuous_normal := by
    intro t ht
    have hh := T.regular t ht.1 ht.2
    have hn := (outlineSpeed_pos hh.2.2).ne'
    have hv := hh.2.1
    have hs : ContinuousAt (fun s => outlineSpeed (T.v s)) t :=
      ((continuousAt_pi.mp hv 0).pow 2 |>.add ((continuousAt_pi.mp hv 1).pow 2)).sqrt
    apply continuousAt_pi.mpr
    intro i
    fin_cases i
    · exact (continuousAt_pi.mp hv 1).neg.div hs hn
    · exact (continuousAt_pi.mp hv 0).div hs hn
  moving := fun t ht => outlineSpeed_pos (T.regular t ht.1 ht.2).2.2
  dx := by
    intro t ht
    have hh := T.regular t ht.1 ht.2
    simpa [leftNormal,mul_div_cancel₀ _ (outlineSpeed_pos hh.2.2).ne'] using
      hasDerivAt_pi.mp hh.1 0
  dy := by
    intro t ht
    have hh := T.regular t ht.1 ht.2
    simpa [leftNormal,mul_div_cancel₀ _ (outlineSpeed_pos hh.2.2).ne'] using
      hasDerivAt_pi.mp hh.1 1

theorem four_wrenches_distinct {w : Fin 4 → PlanarWrench} (h : IsFormClosure w) :
    Function.Injective w := by
  classical
  let u : Fin 4 → range w := Set.rangeFactorization w
  have hs : IsPositiveSpanning (fun x : range w => x.val) := by
    by_contra hn
    obtain ⟨f,hf,he⟩ := (not_positiveSpanning_iff_separator _).mp hn
    have hp := isPositiveSpanning_of_formClosure_subfamily w Finset.univ (by
      intro x
      obtain ⟨a,ha,hh⟩ := h x
      refine ⟨fun i => a i.val,fun i => ha _,?_⟩
      rw [Fintype.linearCombination_apply] at hh ⊢
      exact (Finset.sum_coe_sort _ (fun i => a i • w i)).trans hh)
    exact (not_positiveSpanning_iff_separator _).mpr ⟨f,hf,fun i => he (u i)⟩ hp
  obtain ⟨s,hc⟩ := exists_finite_formClosure _ hs
  have ha := four_le_card_of_planar_formClosure hc
  have hb := Fintype.card_le_of_injective (fun i : s => i.val) Subtype.val_injective
  have hu : Function.Surjective u := Set.rangeFactorization_surjective
  have he := Fintype.card_le_of_surjective u hu
  have hin := ((Fintype.bijective_iff_surjective_and_card u).mpr
    ⟨hu,by rw [Fintype.card_fin] at he ⊢; omega⟩).1
  exact fun _ _ h' => hin (Subtype.ext h')

theorem planar_four_of_outline (T : OrientedOutline K A)
    (hc : IsCompact K) (hi : (interior K).Nonempty)
    (hnd : ∀ o r, 0 < r → K ≠ closedBall o r) :
    ∃ f : Fin 4 ↪ FingerIndex A, (∀ i, (f i).val.1 ∈ frontier K) ∧
      IsFormClosure (fun i => planarFinger 0 (e₂ (f i).val.1) (e₂ (f i).val.2)) := by
  obtain ⟨t,ht,hf⟩ := planar_four_of_trace T.trace hc hi hnd
  let g := fun i => (⟨(_, _),T.finger (t i) (ht i).1 (ht i).2⟩ : FingerIndex A)
  let W := fun z : FingerIndex A => planarFinger 0 (e₂ z.val.1) (e₂ z.val.2)
  have hw : IsFormClosure (W ∘ g) := by
    simpa only [W,g,Function.comp_def,ContinuousLinearEquiv.apply_symm_apply,OrientedOutline.trace]
      using hf
  have hg : Function.Injective g := fun _ _ he =>
    four_wrenches_distinct hw (congrArg W he)
  refine ⟨⟨g,hg⟩,?_,hw⟩
  intro i
  have hm : T.p (t i) ∈ (e₂) '' frontier K := by
    rw [← T.covers]
    exact ⟨t i,Ioo_subset_Icc_self (ht i).1,rfl⟩
  obtain ⟨p,hp,he⟩ := hm
  change (e₂).symm (T.p (t i)) ∈ frontier K
  rwa [← he,ContinuousLinearEquiv.symm_apply_apply]

end LeanSolid.RigidBody.Grasping
