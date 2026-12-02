module

public import LeanSolid.ContinuumMechanics.Definitions
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-! # Cartesian box divergence and oriented face fluxes -/

@[expose] public section

open MeasureTheory Set LeanSolid.Math

namespace LeanSolid.ContinuumMechanics

noncomputable section

variable {n : ℕ}

/-- Cartesian divergence of a spatial vector field. -/
def spatialDivergence (v : Vector n → Vector n) (x : Vector n) : ℝ :=
  (deformationGradient v x).trace

/-- Net outward flux over a Cartesian box, given by integrals on opposite faces. -/
def boxBoundaryFlux (a b : Vector (n + 1)) (w : Vector (n + 1) → Vector (n + 1)) : ℝ :=
  ∑ i : Fin (n + 1),
    ((∫ y in Icc (a ∘ i.succAbove) (b ∘ i.succAbove), w (i.insertNth (b i) y) i) -
      ∫ y in Icc (a ∘ i.succAbove) (b ∘ i.succAbove), w (i.insertNth (a i) y) i)

theorem integral_spatialDivergence_box {a b : Vector (n + 1)} (hab : a ≤ b)
    (w : Vector (n + 1) → Vector (n + 1))
    (hw : ∀ i, Differentiable ℝ (fun x => w x i))
    (hInt : IntegrableOn (spatialDivergence w) (Icc a b)) :
    (∫ x in Icc a b, spatialDivergence w x) = boxBoundaryFlux a b w := by
  have h := integral_divergence_of_hasFDerivAt_off_countable' a b hab
    (fun i x => w x i) (fun i x => fderiv ℝ (fun y => w y i) x)
    ∅ Set.countable_empty (fun i => (hw i).continuous.continuousOn)
    (fun x _ i => (hw i x).hasFDerivAt) hInt
  exact h

/-- The signed integral of one upper or lower reference face. -/
noncomputable def boxFaceFlux (a b : Vector 3) (w : Vector 3 → Vector 3)
    (i : Fin 3) (upper : Bool) : ℝ :=
  if upper then
    ∫ y in Icc (a ∘ i.succAbove) (b ∘ i.succAbove), w (i.insertNth (b i) y) i
  else
    -(∫ y in Icc (a ∘ i.succAbove) (b ∘ i.succAbove), w (i.insertNth (a i) y) i)

theorem boxBoundaryFlux_eq_sum_boxFaceFlux (a b : Vector 3) (w : Vector 3 → Vector 3) :
    boxBoundaryFlux a b w = ∑ p : Fin 3 × Bool, boxFaceFlux a b w p.1 p.2 := by
  rw [Fintype.sum_prod_type]
  unfold boxBoundaryFlux
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [boxFaceFlux, sub_eq_add_neg, add_comm]

/-- Shared upper and lower faces cancel when they have a common parameter
domain and the two coordinate flux integrands agree there. -/
theorem boxFaceFlux_upper_eq_neg_lower
    (a b c d : Vector 3) (w z : Vector 3 → Vector 3) (i : Fin 3)
    (hDomain : Icc (a ∘ i.succAbove) (b ∘ i.succAbove) =
      Icc (c ∘ i.succAbove) (d ∘ i.succAbove))
    (hFlux : ∀ y ∈ Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
      w (i.insertNth (b i) y) i = z (i.insertNth (c i) y) i) :
    boxFaceFlux a b w i true = -boxFaceFlux c d z i false := by
  simp only [boxFaceFlux, Bool.false_eq_true, ite_false, ite_true, neg_neg]
  rw [← hDomain]
  exact setIntegral_congr_fun measurableSet_Icc hFlux

end

end LeanSolid.ContinuumMechanics
