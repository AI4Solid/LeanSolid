module

public import LeanSolid.Constitutive.Hyperelasticity.Ericksen.Spatial.Representation.Finite.Even
import LeanSolid.Math.Calculus.Theorems
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # A differential operator for square-root charts -/

@[expose] public section

noncomputable section
namespace LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial.Representation.Finite

open LeanSolid.Math LeanSolid.ContinuumMechanics
open LeanSolid.ContinuumMechanics.Hyperelasticity
open scoped ContDiff Matrix.Norms.Operator Topology
open Filter
variable {f : V → ℝ}

/-- Derivative along axis i after the last coordinate is replaced by its square. -/
def descend (f : V → ℝ) (i : Fin 3) : V → ℝ :=
  if i = 2 then normal f else partialDeriv f i

theorem descend_regular {n : ℕ} (hf : ContDiff ℝ ((n + 2 : ℕ) : ℕ∞ω) f)
    (i : Fin 3) : ContDiff ℝ n (descend f i) := by
  unfold descend
  split
  · exact normal_regular hf
  · exact contDiff_partial hf (by norm_cast; omega) i

theorem SymLast.descend_even (he : SymLast f) (hf : ContDiff ℝ 2 f)
    (i : Fin 3) : SymLast (descend f i) := by
  have hd := hf.differentiable (by norm_num)
  unfold descend
  split
  · exact he.normal_even hd ((contDiff_partial hf (k := 1) (by norm_num) 2).differentiable
      one_ne_zero)
  next hi =>
    funext x
    simpa [factor, hi] using (he.partial hd i x).symm

/-- Replacement of the last coordinate by the square root of c times its value. -/
def rootAt (c : ℝ) (u : V) : V := ![u 0, u 1, Real.sqrt (c * u 2)]

/-- The coordinate functional on axis i. -/
def axis (i : Fin 3) : V →L[ℝ] ℝ := ContinuousLinearMap.proj i

theorem rootAt_deriv {c : ℝ} {x : V} (hx : 0 < c * x 2) :
    HasFDerivAt (rootAt c)
      (ContinuousLinearMap.pi (fun i =>
        factor (c / (2 * Real.sqrt (c * x 2))) i • axis i)) x := by
  apply (hasFDerivAt_pi (φ := fun i v => rootAt c v i)).mpr
  intro i
  fin_cases i
  · simpa [factor, rootAt] using! (axis 0).hasFDerivAt (x := x)
  · simpa [factor, rootAt] using! (axis 1).hasFDerivAt (x := x)
  · have h : HasFDerivAt (fun u : V => c * u 2) (c • axis 2) x :=
      (axis 2).hasFDerivAt.const_smul c
    simpa [rootAt, factor, smul_smul, div_eq_inv_mul] using h.sqrt hx.ne'

theorem rootAt_basis {c : ℝ} {x : V} (hx : 0 < c * x 2) (i : Fin 3) :
    fderiv ℝ (rootAt c) x (Pi.single i 1) =
      factor (c / (2 * Real.sqrt (c * x 2))) i • (Pi.single i 1 : V) := by
  rw [(rootAt_deriv hx).fderiv]
  funext j
  change factor (c / (2 * Real.sqrt (c * x 2))) j * (Pi.single i 1 : V) j = factor (c / (2 * Real.sqrt (c * x 2))) i * (Pi.single i 1 : V) j
  by_cases h : j = i
  · rw [h]
  · simp [h]

theorem SymLast.rootAt_partial (he : SymLast f) (hf : ContDiff ℝ 2 f)
    {c : ℝ} {x : V} (hx : 0 < c * x 2) (i : Fin 3) :
    partialDeriv (f ∘ rootAt c) i x = factor c i * descend f i (rootAt c x) := by
  have hd := hf.differentiable (by norm_num)
  rw [partialDeriv, fderiv_comp x (hd _) (rootAt_deriv hx).differentiableAt,
    ContinuousLinearMap.comp_apply, rootAt_basis hx, map_smul, smul_eq_mul]
  change _ * partialDeriv f i (rootAt c x) = _
  by_cases hi : i = 2
  · subst i
    rw [he.normal_identity hf]
    have hp := Real.sqrt_pos.mpr hx
    simp only [factor, ↓reduceIte, descend]
    change c / (2 * Real.sqrt (c * x 2)) *
      (2 * Real.sqrt (c * x 2) * normal f (rootAt c x)) = _
    field_simp
  · simp [factor, hi, descend]

/-- The linear functional with Cartesian components v. -/
def covector (v : V) : V →L[ℝ] ℝ := ∑ i, v i • axis i

theorem covector_basis (v : V) (i : Fin 3) :
    covector v (Pi.single i 1) = v i := by
  simp [covector, sum_apply, smul_apply, axis, Pi.single_apply]

theorem partials_deriv {v x : V} (h : DifferentiableAt ℝ f x)
    (hp : ∀ i, partialDeriv f i x = v i) :
    HasFDerivAt f (covector v) x := by
  have he : fderiv ℝ f x = covector v := by
    ext z
    have hz : z = ∑ i, z i • (Pi.single i 1 : V) := by
      funext j
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hz, map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul, map_smul, covector_basis, ← hp]
    rfl
  rw [← he]
  exact h.hasFDerivAt

theorem covector_regular {n : ℕ} {g : Fin 3 → V → ℝ} (hg : ∀ i, ContDiff ℝ n (g i)) :
    ContDiff ℝ n (fun x => covector fun i => g i x) :=
  ContDiff.sum fun i _ => (hg i).smul (contDiff_const (c := axis i))

theorem across_plane {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F : V → G} {d : V → V →L[ℝ] G} (i : Fin 3)
    (hc : Continuous F) (hd : Continuous d)
    (h : ∀ x : V, x i ≠ 0 → HasFDerivAt F (d x) x) (x : V) :
    HasFDerivAt F (d x) x := by
  have side {s : Set V} (hs : Convex ℝ s) (ho : IsOpen s) (hn : ∀ y ∈ s, y i ≠ 0) :
      HasFDerivWithinAt F (d x) (closure s) x := by
    apply hasFDerivWithinAt_closure_of_tendsto_fderiv
      (fun y hy => (h y (hn y hy)).differentiableAt.differentiableWithinAt)
      hs ho (fun _ _ => hc.continuousWithinAt)
    apply (hd.continuousWithinAt (s := s) (x := x)).congr'
    filter_upwards [self_mem_nhdsWithin] with y hy using (h y (hn y hy)).fderiv.symm
  have hi : IsLinearMap ℝ (fun y : V => y i) := (axis i).toLinearMap.isLinear
  have hp := side (convex_halfSpace_gt hi 0) (isOpen_lt continuous_const (continuous_apply i))
    (fun _ hy => ne_of_gt hy)
  have hm := side (convex_halfSpace_lt hi 0) (isOpen_lt (continuous_apply i) continuous_const)
    (fun _ hy => ne_of_lt hy)
  apply (hp.union hm).hasFDerivAt
  have he : IsOpenMap (fun y : V => y i) := isOpenMap_eval i
  filter_upwards with y
  rcases le_total 0 (y i) with hy | hy
  · exact Or.inl (he.preimage_closure_subset_closure_preimage (s := Set.Ioi (0 : ℝ))
      (show y i ∈ closure (Set.Ioi (0 : ℝ)) by simpa using hy))
  · exact Or.inr (he.preimage_closure_subset_closure_preimage (s := Set.Iio (0 : ℝ))
      (show y i ∈ closure (Set.Iio (0 : ℝ)) by simpa using hy))

end LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial.Representation.Finite
