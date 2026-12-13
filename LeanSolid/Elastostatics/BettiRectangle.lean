module

public import LeanSolid.Elastostatics.VirtualWork
public import LeanSolid.Elastostatics.Sobolev.RectangleAveraging

public section
open MeasureTheory
open scoped InnerProductSpace
namespace LeanSolid.Elastostatics.Rectangle
open VirtualWork

set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

/-- Bottom clamped, top loaded, sides free. Both states are constructed. -/
theorem betti_rectangle {a b L μ lam : ℝ} (hab : a < b) (hL : 0 < L)
    (hμ : 0 < μ) (hlam : 0 ≤ lam)
    (f g : Vec (Interior a b L)) (t r : Vec (Edge a b)) :
    ∃ u v : bottomFixedSpace a b L,
      IsRectangleWeakSolution hL μ lam t (work rectangleDisplacement f) u ∧
      IsRectangleWeakSolution hL μ lam r (work rectangleDisplacement g) v ∧
      (∑ i, ∫ x, rectangleDisplacement v i x * f i x ∂bulkMeasure a b L) +
      (∑ i, ∫ y in Set.Icc a b, topTrace hL v i y * t i y) =
      (∑ i, ∫ x, rectangleDisplacement u i x * g i x ∂bulkMeasure a b L) +
      (∑ i, ∫ y in Set.Icc a b, topTrace hL u i y * r i y) := by
  obtain ⟨u, hu, _⟩ := existsUnique_rectangle_weak_solution hab hL hμ hlam t
    (work rectangleDisplacement f)
  obtain ⟨v, hv, _⟩ := existsUnique_rectangle_weak_solution hab hL hμ hlam r
    (work rectangleDisplacement g)
  refine ⟨u, v, hu, hv, ?_⟩
  refine reciprocal rectangleDisplacement (topTrace hL) f g t r
    (a := rectangleLameForm μ lam) (u := u) (v := v)
    (Sobolev.lameForm_comm _ _ μ lam) ?_ ?_
  · intro w
    rw [hu w, topTractionLoad_apply]
    rfl
  · intro w
    rw [hv w, topTractionLoad_apply]
    rfl

end LeanSolid.Elastostatics.Rectangle
