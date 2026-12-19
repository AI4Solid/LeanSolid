module

public import LeanSolid.RigidBody.GraspingTilt
public import LeanSolid.RigidBody.GraspingContactCharts

/-! Moment limits in ray coordinates. The only change of strength is
positive, so all contacts are finally used at their admissible scale. -/
@[expose] public section
noncomputable section
namespace LeanSolid.RigidBody.Grasping

open LeanSolid.Math Filter Set Metric
open scoped Topology

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "e" => EuclideanSpace.equiv (Fin 3) ℝ
variable {K : Set V} {A : V → V → Prop} {b c : V}

/-- The moment about c is exactly linear in the displacement of the
center at each fixed contact position. -/
theorem shifted_torque (c p v : V) (t : ℝ) :
    torque (e c) (e p) (e (c + t • v - p)) =
      t • crossProduct (e (p - c)) (e v) := by
  rw [show c + t • v - p = -(p - c) + t • v by abel]
  simp [torque,map_sub,map_add,map_smul,cross_self]

theorem tilt_offset {x m : Vector 3} (hx : x ≠ 0) (hm : x ⬝ᵥ m = 0) :
    ∃ v : V, crossProduct x (e v) = m := by
  have hn : x ⬝ᵥ x ≠ 0 := fun h => hx (dotProduct_self_eq_zero.mp h)
  refine ⟨(e).symm (-(x ⬝ᵥ x)⁻¹ • crossProduct x m),?_⟩
  rw [ContinuousLinearEquiv.apply_symm_apply,map_smul,cross_cross_eq_smul_sub_smul',
    hm,zero_smul,zero_sub,smul_neg,neg_smul,neg_neg,inv_smul_smul₀ hn]

/-- Lemma 7 in positive ray coordinates. No Hessian or curvature
assumption. The contact selection need not be continuous away from zero. -/
theorem IsolatedTouch.moment (hb : IsolatedTouch K c b)
    (hc : IsClosed K) (h : ∀ x ∈ frontier K, HasLocalContactModel K A x)
    (m : Vector 3) (hm : e (b - c) ⬝ᵥ m = 0) :
    ∃ q n : ℝ → V, ∃ M : ℝ → Vector 3,
      Tendsto q (𝓝 0) (𝓝 b) ∧ Tendsto n (𝓝 0) (𝓝 (c - b)) ∧
      Tendsto M (𝓝 0) (𝓝 m) ∧
      (∀ t, torque (e c) (e (q t)) (e (n t)) = t • M t) ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), q t ∈ frontier K ∧
        ∃ a : ℝ, 0 < a ∧ A (q t) (a • n t) := by
  have hn : e (b - c) ≠ 0 := by
    rw [map_ne_zero_iff _ (e).injective,sub_ne_zero]
    exact (dist_pos.mp hb.2.1).symm
  obtain ⟨v,hv⟩ := tilt_offset hn hm
  obtain ⟨q,hq,ha⟩ := hb.tilt hc h v
  refine ⟨q,fun t => c + t • v - q t,fun t => crossProduct (e (q t - c)) (e v),
    hq,?_,?_,fun t => shifted_torque c (q t) v t,ha⟩
  · simpa using (tendsto_const_nhds (x := c) |>.add
      ((show Tendsto (fun t : ℝ => t) (𝓝 0) (𝓝 0) from tendsto_id).smul (tendsto_const_nhds (x := v)))).sub hq
  · rw [← hv]
    have hf : Continuous (fun x : V => continuousCrossProduct (e (x - c)) (e v)) := by
      fun_prop
    exact (hf.tendsto b).comp hq

end LeanSolid.RigidBody.Grasping
