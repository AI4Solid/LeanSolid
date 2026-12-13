module

public import LeanSolid.Elastostatics.Corollaries
public import LeanSolid.Elastostatics.ElasticForm.Theorems
public import LeanSolid.Elastostatics.Sobolev.Mixed

/-! # External virtual work on a common space of admissible variations -/

@[expose] public section
open MeasureTheory
open scoped InnerProductSpace
namespace LeanSolid.Elastostatics.VirtualWork

variable {V X Y : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [MeasurableSpace X] [MeasurableSpace Y] {n : ℕ} {m : Measure X} {s : Measure Y}

abbrev Field (n : ℕ) {X : Type} [MeasurableSpace X] (m : Measure X) :=
  PiLp 2 (fun _ : Fin n => Lp ℝ 2 m)

noncomputable def work (D : V →L[ℝ] Field n m) (b : Field n m) : V →L[ℝ] ℝ :=
  (innerSL ℝ b).comp D

variable (D : V →L[ℝ] Field n m) (T : V →L[ℝ] Field n s)
  (b g : Field n m) (t r : Field n s)

/-- Displacement and boundary trace are independent of the applied loads. -/
noncomputable def load (b : Field n m) (t : Field n s) : V →L[ℝ] ℝ :=
  work D b + work T t

theorem work_eq (w : V) :
    work D b w = ∑ i, ∫ x, D w i x * b i x ∂m := by
  change ⟪b, D w⟫_ℝ = _
  rw [real_inner_comm]
  simp only [PiLp.inner_apply, L2.inner_def, Real.inner_apply]

theorem reciprocal {a : V →L[ℝ] V →L[ℝ] ℝ} (ha : ∀ u v, a u v = a v u)
    {u v : V} (hu : IsWeakSolution a (load D T b t) u)
    (hv : IsWeakSolution a (load D T g r) v) :
    (∑ i, ∫ x, D v i x * b i x ∂m) + (∑ i, ∫ y, T v i y * t i y ∂s) =
    (∑ i, ∫ x, D u i x * g i x ∂m) + (∑ i, ∫ y, T u i y * r i y ∂s) := by
  simpa only [load, add_apply, work_eq] using betti ha hu hv

/-- Surface work alone, as in Betti (35). No coercivity or support is required. -/
theorem surface {a : V →L[ℝ] V →L[ℝ] ℝ} (ha : ∀ u v, a u v = a v u)
    {u v : V} (hu : IsWeakSolution a (work T t) u)
    (hv : IsWeakSolution a (work T r) v) :
    (∑ i, ∫ y, T v i y * t i y ∂s) = ∑ i, ∫ y, T u i y * r i y ∂s := by
  simpa only [work_eq] using betti ha hu hv

end LeanSolid.Elastostatics.VirtualWork
