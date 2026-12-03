module

public import LeanSolid.Math.Calculus.Theorems

/-! # Cartesian calculus with independent coordinate and field dimensions -/

@[expose] public section

namespace LeanSolid.Math

variable {n : ℕ}

/-- Cartesian divergence of a vector field on the base. -/
noncomputable def coordinateDivergence (q : Vector n → Vector n) (x : Vector n) : ℝ :=
  ∑ j, partialDeriv (fun y => q y j) j x

/-- Cartesian derivative array, with field components in rows and coordinate directions in columns. -/
noncomputable def fieldGradient {m : ℕ} (u : Vector n → Vector m) (x : Vector n) :
    Fin m → Fin n → ℝ :=
  fun i j => partialDeriv (fun y => u y i) j x

/-- Sum of the entrywise products of two Cartesian derivative arrays of the same shape. -/
def fieldGradientPair {m : ℕ} (A B : Fin m → Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, A i j * B i j

/-- Row-wise divergence of a rectangular array field on Cartesian space. -/
noncomputable def fieldGradientDivergence {m : ℕ}
    (A : Vector n → Fin m → Fin n → ℝ) (x : Vector n) : Vector m :=
  fun i => ∑ j, partialDeriv (fun y => A y i j) j x

end LeanSolid.Math
