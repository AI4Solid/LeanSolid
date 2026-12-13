import Adapters.PDEAtlas.Betti
import PDE.Spaces.Sobolev.Boundary.Atlas.Geometric.RegularLevel
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith

open Set Metric SobolevSpace.Boundary LeanSolid.PDEAtlas
namespace LeanSolid.Examples

private abbrev E := EuclideanSpace ℝ (Fin 3)

theorem ball_graph (r : ℝ) (hr : 0 < r) :
    HasC1GraphBoundary (ball (0 : E) r) := by
  have norm_eq (x : E) (hx : x ∈ frontier (ball (0 : E) r)) : ‖x‖ = r := by
    rwa [frontier_ball 0 hr.ne', mem_sphere, dist_zero_right] at hx
  apply hasContDiffGraphBoundary_one_iff.mp
  refine hasContDiffGraphBoundary_of_regular_level (U := univ) (c := -(r ^ 2))
    (f := fun x : E => -(‖x‖ ^ 2)) ((contDiff_norm_sq ℝ (E := E)).neg.contDiffOn)
    isOpen_univ le_rfl ?_ ?_ ?_
  · exact fun x hx => ⟨mem_univ _, by rw [norm_eq x hx]⟩
  · intro x hx hz
    change fderiv ℝ (-(fun x : E => ‖x‖ ^ 2)) x = 0 at hz
    rw [(hasStrictFDerivAt_norm_sq x).hasFDerivAt.neg.fderiv] at hz
    have he := congrArg (fun A : E →L[ℝ] ℝ => A x) hz
    simp [norm_eq x hx, hr.ne'] at he
  · intro x _
    rw [mem_ball, dist_zero_right, neg_lt_neg_iff]
    exact (sq_lt_sq₀ (norm_nonneg x) hr.le).symm

#check betti_body_surface (show IsOpen (ball (0 : E) 1) from isOpen_ball)
  (Metric.isBounded_ball) (ball_graph 1 one_pos)
#check betti_surface_smooth (show IsOpen (ball (0 : E) 1) from isOpen_ball)
  (Metric.isBounded_ball) (ball_graph 1 one_pos)
#print axioms ball_graph
end LeanSolid.Examples
