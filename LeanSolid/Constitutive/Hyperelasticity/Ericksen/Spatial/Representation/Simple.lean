module

public import LeanSolid.Constitutive.Hyperelasticity.Ericksen.Spatial.Representation.Orbit
import LeanSolid.Math.Calculus.Theorems
import LeanSolid.ContinuumMechanics.Theorems
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-! # Smooth restrictions and local coordinates at a simple spectrum -/

@[expose] public section

noncomputable section
namespace LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial.Representation

open LeanSolid.Math LeanSolid.ContinuumMechanics
open LeanSolid.ContinuumMechanics.Hyperelasticity LeanSolid.RigidBody
open Filter
open scoped ContDiff Matrix.Norms.Operator Topology

theorem axes_invariant {E : Mat → ℝ} (hi : IsIsotropic E) :
    PermInvariantOn positive (onAxes E) := by
  intro u hu σ
  obtain ⟨Q, hQ, he⟩ := axes_rotation σ
  unfold onAxes
  rw [← he, hi _ (Matrix.PosDef.diagonal hu) Q hQ]

theorem representation_of_axes {E : Mat → ℝ} {W : V → ℝ}
    (hi : IsIsotropic E) (hw : ∀ u ∈ positive, onAxes E u = W (elementary u)) :
    Represents E W := by
  intro a ha
  obtain ⟨u, Q, hu, hQ, rfl⟩ := positive_frame ha
  rw [hi _ (Matrix.PosDef.diagonal hu) Q hQ, invariantEnergy_conjugate W Q _ hQ.1]
  exact hw u hu

theorem smooth_diagonal : ContDiff ℝ ∞ (Matrix.diagonal : V → Mat) :=
  (Matrix.diagonalLinearMap (Fin 3) ℝ ℝ).toContinuousLinearMap.contDiff

theorem smooth_axes {E : Mat → ℝ} (he : ContDiffOn ℝ ∞ E metrics) :
    ContDiffOn ℝ ∞ (onAxes E) positive :=
  he.comp smooth_diagonal.contDiffOn fun _ hu => Matrix.PosDef.diagonal hu

theorem smooth_invariants : ContDiff ℝ ∞ (principalInvariants : Mat → V) := by
  have he (i j : Fin 3) : ContDiff ℝ ∞ (fun a : Mat => a i j) :=
    (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap.contDiff
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;>
    simp [principalInvariants, invariant₁, invariant₂, invariant₃, Matrix.trace,
      Matrix.mul_apply, Fin.sum_univ_three, Matrix.det_fin_three, pow_two, div_eq_mul_inv]
  all_goals
    repeat' first | exact he _ _ | exact contDiff_const | apply ContDiff.add
                  | apply ContDiff.mul | apply ContDiff.neg

theorem smooth_of_representation {E : Mat → ℝ} {W : V → ℝ}
    (hw : IsSpatialEnergy W) (hr : Represents E W) :
    ContDiffOn ℝ ∞ E metrics := by
  obtain ⟨O, _, hs, hd⟩ := hw
  exact (hd.comp smooth_invariants.contDiffOn (s := metrics) (fun _ ha => hs _ ha)).congr hr

theorem smooth_elementary : ContDiff ℝ ∞ elementary :=
  smooth_invariants.comp smooth_diagonal

theorem positive_open : IsOpen positive := by
  simp only [positive, Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)

theorem elementary_gradient (u : V) :
    deformationGradient elementary u =
      !![1, 1, 1; u 1 + u 2, u 0 + u 2, u 0 + u 1;
          u 1 * u 2, u 0 * u 2, u 0 * u 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp (disch := fun_prop) [deformationGradient, elementary, rivlin_diagonal_invariants,
      partial_add, partial_mul, partial_coord, Pi.single_apply] <;> ring

theorem elementary_det (u : V) :
    (deformationGradient elementary u).det =
      (u 0 - u 1) * (u 0 - u 2) * (u 1 - u 2) := by
  rw [elementary_gradient, Matrix.det_fin_three]
  simp
  ring

theorem elementary_det_ne_zero {u : V} (hd : Function.Injective u) :
    (deformationGradient elementary u).det ≠ 0 := by
  rw [elementary_det]
  exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (hd.ne (by decide)))
    (sub_ne_zero.mpr (hd.ne (by decide)))) (sub_ne_zero.mpr (hd.ne (by decide)))

theorem elementary_derivative_equiv {u : V}
    (hd : (deformationGradient elementary u).det ≠ 0) :
    ∃ L : V ≃L[ℝ] V, HasFDerivAt elementary (L : V →L[ℝ] V) u := by
  have he := smooth_elementary.differentiable (by simp) u
  have hu := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hd)
  rw [deformationGradient_eq_toMatrix he] at hu
  let A := (fderiv ℝ elementary u).toLinearMap
  have hA : Function.Injective A := by
    intro x y h
    apply Matrix.mulVec_injective_of_isUnit hu
    simpa only [LinearMap.toMatrix'_mulVec] using h
  let L := LinearEquiv.ofBijective A ⟨hA, LinearMap.injective_iff_surjective.mp hA⟩
  exact ⟨L.toContinuousLinearEquiv, he.hasFDerivAt⟩

theorem elementary_local_section {u : V} (hu : u ∈ positive) (hd : Function.Injective u) :
    ∃ (O : Set V) (g : V → V), IsOpen O ∧ elementary u ∈ O ∧ ContDiffOn ℝ ∞ g O ∧
      Set.MapsTo g O positive ∧ ∀ s ∈ O, elementary (g s) = s := by
  obtain ⟨L, hL⟩ := elementary_derivative_equiv (elementary_det_ne_zero hd)
  have hf := smooth_elementary.contDiffAt (x := u)
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  let e := hf.toOpenPartialHomeomorph elementary hL hn
  let D := positive ∩ {v | (deformationGradient elementary v).det ≠ 0}
  have hopen : IsOpen D := by
    apply positive_open.inter
    apply isOpen_ne_fun _ continuous_const
    simp only [elementary_det]
    fun_prop
  have hs : u ∈ e.source := hf.mem_toOpenPartialHomeomorph_source hL hn
  refine ⟨e.target ∩ e.symm ⁻¹' D, e.symm, e.symm.isOpen_inter_preimage hopen,
    ⟨e.map_source hs, ?_⟩, ?_, fun _ h => h.2.1, fun _ h => e.right_inv h.1⟩
  · change e.symm (e u) ∈ D
    rw [e.left_inv hs]
    exact ⟨hu, elementary_det_ne_zero hd⟩
  · intro s h
    obtain ⟨A, hA⟩ := elementary_derivative_equiv h.2.2
    exact (e.contDiffAt_symm h.1 (f₀' := A) hA smooth_elementary.contDiffAt).contDiffWithinAt

theorem local_smooth_simple {E : Mat → ℝ} (hi : IsIsotropic E)
    (he : ContDiffOn ℝ ∞ E metrics) {u : V} (hu : u ∈ positive)
    (hd : Function.Injective u) :
    ∃ (O : Set V) (W : V → ℝ), IsOpen O ∧ elementary u ∈ O ∧
      ContDiffOn ℝ ∞ W O ∧
      ∀ a ∈ metrics, principalInvariants a ∈ O → E a = invariantEnergy W a := by
  obtain ⟨O, g, ho, hs, hg, hpos, hr⟩ := elementary_local_section hu hd
  refine ⟨O, onAxes E ∘ g, ho, hs, (smooth_axes he).comp hg hpos, ?_⟩
  intro a ha hx
  have hD : Matrix.diagonal (g (principalInvariants a)) ∈ metrics :=
    Matrix.PosDef.diagonal (hpos hx)
  obtain ⟨Q, hQ, hQa⟩ := (invariants_eq_iff_rotation hD ha).mp (hr _ hx)
  exact (congrArg E hQa).trans (hi _ hD Q hQ)

end LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial.Representation
