module

public import LeanSolid.RigidBody.GraspingInscribedBall
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Rigidity of a compact body carrying a constant quadratic boundary potential. -/
@[expose] public section
noncomputable section
namespace LeanSolid.RigidBody.Grasping

open LeanSolid.Math Filter Set Metric
open scoped RealInnerProductSpace Topology

local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "e₂" => EuclideanSpace.equiv (Fin 2) ℝ

variable {K : Set E₂}

/-- Primitive of the work of a fixed separating functional along a
counterclockwise arc, in Cartesian coordinates. -/
def graspPotential (a b c : ℝ) (x : Vector 2) : ℝ :=
  -a*x 1 + b*x 0 + c/2 * (x 0^2 + x 1^2)


private theorem potential_critical {a b c : ℝ} {x : E₂}
    (h : IsLocalExtr (fun y => graspPotential a b c (e₂ y)) x) :
    b + c * (e₂ x) 0 = 0 ∧ -a + c * (e₂ x) 1 = 0 := by
  let F := fun y => graspPotential a b c (e₂ y)
  have hd (v : Vector 2) :
      -a * v 1 + b * v 0 + c/2 * (2 * (e₂ x) 0 * v 0 + 2 * (e₂ x) 1 * v 1) = 0 := by
    let g := fun t : ℝ => (e₂).symm (e₂ x + t • v)
    have hg : ContinuousAt g 0 :=
      (e₂).symm.continuous.continuousAt.comp
        (continuousAt_const.add (continuousAt_id.smul continuousAt_const))
    have he : IsLocalExtr F (g 0) := by simpa only [g,F,zero_smul,add_zero,ContinuousLinearEquiv.symm_apply_apply] using h
    have h₀ (i : Fin 2) : HasDerivAt (fun t => e₂ (g t) i) (v i) 0 := by
      simpa [g] using ((hasDerivAt_id' (0:ℝ)).mul_const (v i)).const_add (e₂ x i)
    apply (he.comp_continuous hg).hasDerivAt_eq_zero
    apply ((((h₀ 1).const_mul (-a)).add ((h₀ 0).const_mul b)).add
      ((((h₀ 0).pow 2).add ((h₀ 1).pow 2)).const_mul (c/2))).congr_deriv
    simp [g]
  constructor
  · have hh := hd ![1,0]; simp at hh ⊢; linarith
  · have hh := hd ![0,1]; simp at hh ⊢; linarith

/-- A nonconstant separating potential can be constant on the entire
frontier of a compact body with interior only for a disk. -/
theorem disk_and_center_of_constant_potential (hc : IsCompact K) (hi : (interior K).Nonempty)
    {a b c k : ℝ} (hn : ¬ (a = 0 ∧ b = 0 ∧ c = 0))
    (h : ∀ x ∈ frontier K, graspPotential a b c (e₂ x) = k) :
    ∃ o r, 0 < r ∧ c ≠ 0 ∧ b + c * e₂ o 0 = 0 ∧ -a + c * e₂ o 1 = 0 ∧ K = closedBall o r := by
  let F := fun y => graspPotential a b c (e₂ y)
  have hxy (i : Fin 2) : Continuous (fun y => e₂ y i) :=
    (continuous_apply i).comp (e₂).continuous
  have hf : Continuous F := ((continuous_const.mul (hxy 1)).add
    (continuous_const.mul (hxy 0))).add (continuous_const.mul (((hxy 0).pow 2).add ((hxy 1).pow 2)))
  obtain ⟨l,hl,hmin⟩ := hc.exists_isMinOn (hi.mono interior_subset) hf.continuousOn
  obtain ⟨u,hu,hmax⟩ := hc.exists_isMaxOn (hi.mono interior_subset) hf.continuousOn
  have hex : ∃ o ∈ interior K, IsLocalExtr F o := by
    by_cases hv : l ∈ interior K
    · exact ⟨l,hv,Or.inl (hmin.isLocalMin (mem_interior_iff_mem_nhds.mp hv))⟩
    by_cases hw : u ∈ interior K
    · exact ⟨u,hw,Or.inr (hmax.isLocalMax (mem_interior_iff_mem_nhds.mp hw))⟩
    have eq : F l = F u := (h l ⟨subset_closure hl,hv⟩).trans (h u ⟨subset_closure hu,hw⟩).symm
    obtain ⟨o,ho⟩ := hi
    refine ⟨o,ho,Or.inl (IsMinOn.isLocalMin ?_ (mem_interior_iff_mem_nhds.mp ho))⟩
    exact fun y hy => (hmax (interior_subset ho)).trans (eq.ge.trans (hmin hy))
  obtain ⟨o,ho,he⟩ := hex
  obtain ⟨hb,ha⟩ := potential_critical he
  have hne : c ≠ 0 := by
    intro hz
    rw [hz] at hb ha
    exact hn ⟨by linarith,by linarith,hz⟩
  have heq (x : E₂) : F x - F o = c/2 * dist o x ^ 2 := by
    rw [dist_eq_norm,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]
    simp only [F,graspPotential,PiLp.sub_apply]
    change -a*x 1 + b*x 0 + c/2*(x 0^2+x 1^2) -
      (-a*o 1 + b*o 0 + c/2*(o 0^2+o 1^2)) = _
    change b + c * o 0 = 0 at hb
    change -a + c * o 1 = 0 at ha
    linear_combination (x 0 - o 0)*hb + (x 1 - o 1)*ha
  obtain ⟨p,hp⟩ := nonempty_frontier_iff.mpr ⟨hi.mono interior_subset,hc.ne_univ⟩
  have hr : 0 < dist o p := dist_pos.mpr (fun eq => hp.2 (eq ▸ ho))
  have hext (x : E₂) (hx : x ∈ K) (hm : IsExtrOn F K x) :
      dist o x ≤ dist o p := by
    by_cases hi' : x ∈ interior K
    · obtain ⟨h₀,h₁⟩ := potential_critical (hm.isLocalExtr (mem_interior_iff_mem_nhds.mp hi'))
      have eq : x = o := by
        apply (e₂).injective
        funext i
        apply mul_left_cancel₀ hne
        fin_cases i <;> simp only [Fin.zero_eta,Fin.mk_one] <;> linarith
      rw [eq,dist_self]; exact hr.le
    have hh : F x = F p := (h x ⟨subset_closure hx,hi'⟩).trans (h p hp).symm
    have hh' := heq x
    rw [hh,heq p] at hh'
    exact le_of_sq_le_sq (mul_left_cancel₀ (div_ne_zero hne two_ne_zero) hh'.symm).le hr.le
  refine ⟨o,dist o p,hr,hne,hb,ha,Subset.antisymm ?_ ?_⟩
  · intro x hx
    rw [mem_closedBall,dist_comm]
    have hl' := hext l hl (Or.inl hmin)
    have hu' := hext u hu (Or.inr hmax)
    rcases lt_or_gt_of_ne hne with hn'|hp'
    · apply le_trans _ hl'
      apply le_of_sq_le_sq _ dist_nonneg
      apply le_of_mul_le_mul_left _ (show 0 < -(c/2) by linarith)
      rw [neg_mul,neg_mul,← heq,← heq]
      linarith [show F l ≤ F x from hmin hx]
    · apply le_trans _ hu'
      apply le_of_sq_le_sq _ dist_nonneg
      apply le_of_mul_le_mul_left _ (half_pos hp')
      rw [← heq,← heq]
      linarith [show F x ≤ F u from hmax hx]
  · rw [← closure_ball o hr.ne']
    refine closure_minimal ((ball_subset_interior_of_le_dist_frontier K hc.isClosed ho hr ?_).trans
      interior_subset) hc.isClosed
    intro x hx
    have hh : F x = F p := (h x hx).trans (h p hp).symm
    have hh' := heq x
    rw [hh,heq p] at hh'
    exact le_of_sq_le_sq (mul_left_cancel₀ (div_ne_zero hne two_ne_zero) hh').le dist_nonneg

theorem disk_of_constant_potential (hc : IsCompact K) (hi : (interior K).Nonempty)
    {a b c k : ℝ} (hn : ¬ (a = 0 ∧ b = 0 ∧ c = 0))
    (h : ∀ x ∈ frontier K, graspPotential a b c (e₂ x) = k) :
    ∃ o r, 0 < r ∧ K = closedBall o r := by
  obtain ⟨o,r,hr,_,_,_,he⟩ := disk_and_center_of_constant_potential hc hi hn h
  exact ⟨o,r,hr,he⟩

end LeanSolid.RigidBody.Grasping
