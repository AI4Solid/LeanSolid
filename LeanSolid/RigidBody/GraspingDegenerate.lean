module

public import LeanSolid.RigidBody.GraspingMomentTilt
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Isolated contact does not imply nonsingular linearized moment.
A translated ellipsoid is cut by the opposite tangent plane. -/
@[expose] public section
noncomputable section
namespace LeanSolid.RigidBody.Grasping

open LeanSolid.Math Filter Set Metric
open scoped RealInnerProductSpace Topology
local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "e" => EuclideanSpace.equiv (Fin 3) ℝ

def capLevel (b x : V) : ℝ := 2 - 2 * ‖x‖^2 + (⟪b,x⟫-1)^2
def capGradient (b x : V) : V := (-4 : ℝ) • x + (2 * (⟪b,x⟫-1)) • b
def cutEllipsoid (b : V) := {x : V | -1 ≤ ⟪b,x⟫ ∧ 0 ≤ capLevel b x}

theorem cap_derivative (b x : V) :
    HasFDerivAt (capLevel b) (innerSL ℝ (capGradient b x)) x := by
  have h₁ := ((hasFDerivAt_id (𝕜 := ℝ) x).norm_sq.const_mul 2).const_sub 2
  have h₂ := (((innerSL ℝ b).hasFDerivAt (x := x)).sub_const 1).pow 2
  convert h₁.add h₂ using 1 <;> try rfl
  ext v
  simp [capGradient]
  ring

variable {b : V}

theorem cut_ball (hb : ‖b‖ = 1) : closedBall (0 : V) 1 ⊆ cutEllipsoid b := by
  intro x hx
  have h : ‖x‖ ≤ 1 := by simpa using hx
  constructor
  · have ht := abs_real_inner_le_norm b x
    rw [hb,one_mul] at ht
    exact (abs_le.mp (ht.trans h)).1
  · unfold capLevel
    nlinarith [norm_nonneg x,sq_nonneg (⟪b,x⟫-1)]

theorem cut_top (hb : ‖b‖ = 1) {x} (hx : x ∈ cutEllipsoid b) : ⟪b,x⟫ ≤ 1 := by
  have ht := abs_real_inner_le_norm b x
  rw [hb,one_mul] at ht
  have hh := pow_le_pow_left₀ (abs_nonneg _) ht 2
  rw [sq_abs] at hh
  have hg := hx.2
  unfold capLevel at hg
  by_contra! hn
  nlinarith

theorem cut_maximal (hb : ‖b‖ = 1) {c : V} {r : ℝ}
    (h : closedBall c r ⊆ cutEllipsoid b) : r ≤ 1 := by
  by_contra! hr
  have hh : 0 < r := by linarith
  have hu := cut_top hb (h (show c+r • b ∈ closedBall c r by
    simp [mem_closedBall,dist_eq_norm,norm_smul,hb,abs_of_pos hh]))
  have hl := (h (show c-r • b ∈ closedBall c r by
    simp [mem_closedBall,norm_smul,hb,abs_of_pos hh])).1
  simp [inner_add_right,inner_sub_right,real_inner_smul_right,hb] at hu hl
  linarith

theorem cut_isolated (hb : ‖b‖ = 1) : IsolatedTouch (cutEllipsoid b) 0 b := by
  have hs : ⟪b,b⟫ = 1 := by simp [hb]
  have hf : b ∈ frontier (cutEllipsoid b) := by
    refine ⟨subset_closure (cut_ball hb (by simpa using hb.le)),fun h => ?_⟩
    have hm : IsLocalMax (innerSL ℝ b) b := by
      filter_upwards [mem_interior_iff_mem_nhds.mp h] with x hx
      exact (cut_top hb hx).trans hs.ge
    have hz := hm.hasFDerivAt_eq_zero (innerSL ℝ b).hasFDerivAt
    have hh : ⟪b,b⟫ = 0 := DFunLike.congr_fun hz b
    linarith
  refine ⟨hf,by simp [hb],by rw [dist_zero_left,hb]; exact cut_ball hb,?_⟩
  have ht : Continuous (fun x : V => ⟪b,x⟫) := continuous_const.inner continuous_id
  filter_upwards [ht.continuousAt.eventually (lt_mem_nhds (show -1 < ⟪b,b⟫ by linarith))]
    with x hx
  intro hp hd
  simp only [dist_zero_left,hb] at hd
  by_contra hn
  have hne : ⟪b,x⟫-1 ≠ 0 := by
    intro he
    have hh := norm_sub_sq_real b x
    nlinarith [sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hn)))]
  have hc : Continuous (capLevel b) := by unfold capLevel; fun_prop
  have hpos : 0 < capLevel b x := by unfold capLevel; rw [hd]; nlinarith [sq_pos_of_ne_zero hne]
  apply hp.2
  rw [mem_interior_iff_mem_nhds]
  filter_upwards [ht.continuousAt.eventually (le_mem_nhds (show -1 < ⟪b,x⟫ from hx)),
    hc.continuousAt.eventually (le_mem_nhds hpos)] with y hy hz
  exact ⟨hy,hz⟩

/-- Even the unit normal has zero moment differential. -/
theorem cut_moment_zero (hb : ‖b‖ = 1) :
    HasFDerivAt (𝕜 := ℝ) (fun x => torque 0 (e x)
      (e (‖capGradient b x‖⁻¹ • capGradient b x))) 0 b := by
  let f := fun x => ‖capGradient b x‖⁻¹ * (2*(⟪b,x⟫-1))
  let g := fun x => continuousCrossProduct (e x) (e b)
  have hg : DifferentiableAt ℝ g b := by unfold g; fun_prop
  have hn : capGradient b b ≠ 0 := by
    simp [capGradient,hb,show b ≠ 0 from norm_ne_zero_iff.mp (by rw [hb]; exact one_ne_zero)]
  have hi : DifferentiableAt ℝ (fun x => 2*(⟪b,x⟫-1)) b :=
    (differentiableAt_const (2:ℝ)).mul ((innerSL ℝ b).differentiableAt.sub_const _)
  have hd : DifferentiableAt ℝ (capGradient b) b :=
    ((differentiableAt_const (-4:ℝ)).smul differentiableAt_id).add (hi.smul (differentiableAt_const b))
  have hf : DifferentiableAt ℝ f b :=
    ((hd.norm ℝ hn).inv (norm_ne_zero_iff.mpr hn)).mul hi
  have he : (fun x => torque 0 (e x) (e (‖capGradient b x‖⁻¹ • capGradient b x))) =
      fun x => f x • g x := by
    funext x
    change _ = f x • crossProduct (e x) (e b)
    simp [f,torque,map_smul,capGradient,cross_self,mul_smul]
  rw [he]
  have hf0 : f b = 0 := by simp [f,hb]
  have hg0 : g b = 0 := cross_self _
  have hh := hf.hasFDerivAt.smul hg.hasFDerivAt
  rw [hf0,hg0,zero_smul,ContinuousLinearMap.smulRight_zero,add_zero] at hh
  exact hh

end LeanSolid.RigidBody.Grasping
