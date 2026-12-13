import LeanSolid.Elastostatics.Corollaries

open LeanSolid.Elastostatics

example {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {a : V →L[ℝ] V →L[ℝ] ℝ} {f g : V →L[ℝ] ℝ} {u v : V}
    (symmetric : ∀ x y, a x y = a y x)
    (first : IsWeakSolution a f u) (second : IsWeakSolution a g v) :
    f v = g u :=
  betti symmetric first second

#print axioms LeanSolid.Elastostatics.betti
