module

public import LeanSolid.Constitutive.Hyperelasticity.Ericksen.Spatial.Reconstruction.Connection
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Matrix.Normed
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Module
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.UniformSpace.CompactConvergence
import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Topology.UnitInterval
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Tactic.NoncommRing
import Mathlib.Topology.Order.ProjIcc

@[expose] public section

noncomputable section
namespace LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial.Reconstruction

open LeanSolid.Math LeanSolid.ContinuumMechanics LeanSolid.RigidBody

variable {D : Set V} {c : V → Mat} {ψ φ : V → V}
variable {x : V} {A : Mat} {r : ℝ} {G : V → Mat}

open Filter
open scoped Topology Matrix ContDiff
open scoped Matrix.Norms.Operator unitInterval
open Set MeasureTheory

/-- Matrix-valued continuous paths on the compact time interval. -/
abbrev PathSpace (E : Type) [NormedAddCommGroup E] := C(I, E)

/-- Continuous matrix-valued paths on the unit interval. -/
abbrev Tracks := PathSpace Mat

/-- Extension of a path to the real line by its endpoint values. -/
def prolong (h : Tracks) (s : ℝ) : Mat := h (projIcc 0 1 zero_le_one s)

theorem prolong_cont (h : Tracks) : Continuous (prolong h) :=
  h.continuous.comp continuous_projIcc

theorem prolong_at (h : Tracks) (s : I) : prolong h s = h s := by
  unfold prolong
  rw [projIcc_of_mem _ s.property]

/-- The path of integrals from zero to t. -/
def primitivePath (h : Tracks) : Tracks where
  toFun t := ∫ s in (0 : ℝ)..(t : ℝ), prolong h s
  continuous_toFun := by
    have hd : Differentiable ℝ (fun t : ℝ => ∫ s in (0 : ℝ)..t, prolong h s) :=
      fun t => ((prolong_cont h).integral_hasStrictDerivAt 0 t).hasDerivAt.differentiableAt
    exact hd.continuous.comp continuous_subtype_val

theorem primitive_bound (h : Tracks) : ‖primitivePath h‖ ≤ ‖h‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
  intro t
  have hb : ‖∫ s in (0 : ℝ)..(t : ℝ), prolong h s‖ ≤ ‖h‖ * |(t : ℝ) - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun _ _ => h.norm_coe_le_norm _
  rw [sub_zero, abs_of_nonneg t.property.1] at hb
  exact hb.trans (mul_le_of_le_one_right (norm_nonneg _) t.property.2)

/-- Integration from zero as a bounded linear operator on paths. -/
def primitive : Tracks →L[ℝ] Tracks :=
  LinearMap.mkContinuous
    { toFun := primitivePath
      map_add' := by
        intro f g
        ext t : 1
        exact intervalIntegral.integral_add ((prolong_cont f).intervalIntegrable _ _)
          ((prolong_cont g).intervalIntegrable _ _)
      map_smul' := by
        intro a f
        ext t : 1
        exact intervalIntegral.integral_smul a (prolong f) }
    1 (fun f => by rw [one_mul]; exact primitive_bound f)

/-- For a coefficient path B, the operator that sends G to the integral of `G * B`, linear in B.
-/
def volterra : Tracks →L[ℝ] (Tracks →L[ℝ] Tracks) :=
  (ContinuousLinearMap.compL ℝ Tracks Tracks Tracks primitive).comp
    (ContinuousLinearMap.mul ℝ Tracks).flip

/-- The operator `1 - volterra B` whose inverse solves the linear path equation. -/
def pathOperator (B : Tracks) : Tracks →L[ℝ] Tracks := 1 - volterra B

/-- The constant path with value A. -/
def steady (A : Mat) : Tracks := ⟨fun _ => A, continuous_const⟩

/-- Solution of `G' = G * B` on the unit interval with initial value A. -/
def solution (A : Mat) (B : Tracks) : Tracks :=
  Ring.inverse (pathOperator B) (steady A)

theorem pathOperator_apply (B h : Tracks) :
    pathOperator B h = h - primitive (h * B) := rfl

theorem pathOperator_zero : pathOperator 0 = 1 := by
  rw [pathOperator, map_zero, sub_zero]

theorem solution_eq (A : Mat) {B : Tracks} (hu : IsUnit (pathOperator B)) :
    solution A B = steady A + primitive (solution A B * B) := by
  have he : pathOperator B (solution A B) = steady A := by
    change (pathOperator B * Ring.inverse (pathOperator B)) (steady A) = _
    rw [Ring.mul_inverse_cancel _ hu]
    rfl
  rw [pathOperator_apply] at he
  exact sub_eq_iff_eq_add.mp he

theorem tracks_complete : CompleteSpace Tracks :=
  ContinuousMap.instCompleteSpaceOfCompactlyCoherentSpace (α := I) (β := Mat)

theorem operator_diff {B : V → Tracks} (hd : DifferentiableAt ℝ B x) :
    DifferentiableAt ℝ (fun y => pathOperator (B y)) x := by
  have h := ((-volterra).hasFDerivAt.comp x hd.hasFDerivAt)
  have e (y : V) : pathOperator (B y) - pathOperator (B x) =
      ((-volterra) ∘ B) y - ((-volterra) ∘ B) x := by
    unfold pathOperator
    rw [sub_eq_add_neg 1, sub_eq_add_neg 1, add_sub_add_left_eq_sub]
    rfl
  refine ⟨(-volterra).comp (fderiv ℝ B x), ?_⟩
  rw [hasFDerivAt_iff_isLittleOTVS]
  simp only [e]
  exact h.isLittleOTVS

set_option backward.isDefEq.respectTransparency false in
theorem solution_diff (A : Mat) {B : V → Tracks} (hd : DifferentiableAt ℝ B x)
    (hu : IsUnit (pathOperator (B x))) :
    DifferentiableAt ℝ (fun y => solution A (B y)) x := by
  let _ : CompleteSpace Tracks := tracks_complete
  have hl := operator_diff hd
  have hi := DifferentiableAt.inverse (𝕜 := ℝ) (R := Tracks →L[ℝ] Tracks)
    (h := fun y => pathOperator (B y)) hl hu
  refine DifferentiableAt.clm_apply (𝕜 := ℝ) (E := V) (G := Tracks) (H := Tracks)
    (c := fun y => Ring.inverse (pathOperator (B y))) (u := fun _ => steady A) (x := x) ?_ ?_
  · exact hi
  · exact differentiableAt_const _

set_option backward.isDefEq.respectTransparency false in
theorem pathOperator_near {B : V → Tracks} (hd : DifferentiableAt ℝ B x)
    (hu : IsUnit (pathOperator (B x))) : ∀ᶠ y in 𝓝 x, IsUnit (pathOperator (B y)) := by
  let _ : CompleteSpace Tracks := tracks_complete
  have ho : IsOpen {L : Tracks →L[ℝ] Tracks | IsUnit L} :=
    Units.isOpen (R := Tracks →L[ℝ] Tracks)
  have hm : pathOperator (B x) ∈ {L : Tracks →L[ℝ] Tracks | IsUnit L} := hu
  exact (operator_diff hd).continuousAt.preimage_mem_nhds (ho.mem_nhds hm)

set_option backward.isDefEq.respectTransparency false in
theorem solution_variation (A : Mat) {B : V → Tracks} (hd : DifferentiableAt ℝ B x)
    (hu : IsUnit (pathOperator (B x))) (v : V) :
    let H := fun y => solution A (B y)
    fderiv ℝ H x v = primitive
      (H x * fderiv ℝ B x v + fderiv ℝ H x v * B x) := by
  let H := fun y => solution A (B y)
  have hh : DifferentiableAt ℝ H x := solution_diff A hd hu
  have he : H =ᶠ[𝓝 x] fun y => steady A + primitive ((H * B) y) :=
    (pathOperator_near hd hu).mono fun _ h => solution_eq A h
  have ht := (primitive.hasFDerivAt.comp x
    (hh.hasFDerivAt.mul' hd.hasFDerivAt)).const_add (steady A)
  exact congrArg (fun L : V →L[ℝ] Tracks => L v)
    (hh.hasFDerivAt.unique (ht.congr_of_eventuallyEq he))

theorem variation_unique {B d h u w : Tracks} (hu : IsUnit (pathOperator B))
    (he : u = primitive (h * d + u * B)) (hw : w = primitive (h * d + w * B)) : u = w := by
  rw [map_add, ← sub_eq_iff_eq_add] at he hw
  have eq : pathOperator B u = pathOperator B w := he.trans hw.symm
  have hi := congrArg (fun T : Tracks => Ring.inverse (pathOperator B) T) eq
  change (Ring.inverse (pathOperator B) * pathOperator B) u =
    (Ring.inverse (pathOperator B) * pathOperator B) w at hi
  rw [Ring.inverse_mul_cancel _ hu] at hi
  exact hi

theorem primitive_unique (f : ℝ → Mat) (d w : Tracks) (hz : f 0 = 0)
    (hw : ∀ t : I, f t = w t) (hd : ∀ t : I, HasDerivAt f (d t) t) :
    w = primitive d := by
  apply ContinuousMap.ext
  intro t
  have h (s : ℝ) (hs : s ∈ uIcc (0 : ℝ) (t : ℝ)) : HasDerivAt f (prolong d s) s := by
    rw [uIcc_of_le t.property.1] at hs
    let z : I := ⟨s, hs.1, hs.2.trans t.property.2⟩
    change HasDerivAt f (prolong d z) z
    rw [prolong_at]
    exact hd z
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt h
    ((prolong_cont d).intervalIntegrable _ _)
  rw [hz, sub_zero, hw t] at hi
  exact hi.symm

/-- Extension of the solution path to real times by its integral equation. -/
def timeExtension (A : Mat) (B : Tracks) (s : ℝ) : Mat :=
  A + ∫ t in (0 : ℝ)..s, prolong (solution A B * B) t

theorem extension_at (A : Mat) {B : Tracks} (hu : IsUnit (pathOperator B)) (t : I) :
    timeExtension A B t = solution A B t :=
  congrArg (fun P : Tracks => P t) (solution_eq A hu).symm

theorem extension_deriv (A : Mat) (B : Tracks) (t : I) :
    HasDerivAt (timeExtension A B) (solution A B t * B t) (t : ℝ) := by
  have he := ((prolong_cont (solution A B * B)).integral_hasStrictDerivAt 0 t).hasDerivAt
  rw [prolong_at] at he
  exact he.const_add A

end LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial.Reconstruction
