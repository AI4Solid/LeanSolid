module

public import LeanSolid.Constitutive.Hyperelasticity.Ericksen.Spatial.Reconstruction.Grid
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Module
import Mathlib.Tactic.Abel
import Mathlib.Analysis.Normed.Module.Connected
import LeanSolid.ContinuumMechanics.Theorems
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FinCases
import LeanSolid.ContinuumMechanics.Polar

@[expose] public section

noncomputable section
namespace LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial.Reconstruction

open LeanSolid.Math LeanSolid.ContinuumMechanics LeanSolid.RigidBody

variable {D : Set V} {c : V → Mat} {ψ φ : V → V}
variable {x : V} {A : Mat} {r : ℝ} {G : V → Mat}

open Filter
open scoped Topology Matrix ContDiff
open scoped Matrix.Norms.Operator

set_option backward.isDefEq.respectTransparency false

theorem identity_reconstruction :
    IsReconstructionOn Set.univ (fun _ => 1) Set.univ id id := by
  refine ⟨isBody_univ, isDeformationOn_id _, ⟨isOpen_univ, ?_, ⟨fun _ _ => rfl,
    fun _ _ => rfl⟩, contDiffOn_id⟩, Set.image_id _, ?_⟩
  · rw [Set.image_id]
    exact isOpen_univ
  · intro x _
    simp [spatialMetric, rightCauchyGreen, deformationGradient_id]

theorem wrap_smooth : ContDiff ℝ 3 wrapMap := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp [wrapMap] <;> fun_prop

theorem wrap_gradient (x : V) :
    deformationGradient wrapMap x =
      !![Real.exp (x 0) * Real.cos (x 1), -(Real.exp (x 0) * Real.sin (x 1)), 0;
         Real.exp (x 0) * Real.sin (x 1), Real.exp (x 0) * Real.cos (x 1), 0;
         0, 0, 1] := by
  have h := hasFDerivAt_apply (𝕜 := ℝ) 0 x
  have k := hasFDerivAt_apply (𝕜 := ℝ) 1 x
  have h0 := (h.exp.mul k.cos).fderiv
  have h1 := (h.exp.mul k.sin).fderiv
  have h2 := (hasFDerivAt_apply (𝕜 := ℝ) 2 x).fderiv
  simp only [Pi.mul_def] at h0 h1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [deformationGradient, wrapMap, partialDeriv, h0, h1, h2] <;> ring

theorem wrap_norm (x : V) :
    (Real.exp (x 0) * Real.cos (x 1)) ^ 2 + (Real.exp (x 0) * Real.sin (x 1)) ^ 2 =
      Real.exp (2 * x 0) := by
  rw [mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one,
    two_mul, Real.exp_add, sq]

theorem wrap_jacobian (x : V) : jacobian (deformationGradient wrapMap x) =
    Real.exp (2 * x 0) := by
  rw [wrap_gradient, jacobian, Matrix.det_fin_three, ← wrap_norm]
  simp
  ring

theorem wrap_gram (x : V) : spatialMetric wrapMap x = wrapMetric x := by
  rw [spatialMetric, wrap_gradient, rightCauchyGreen, wrapMetric, ← wrap_norm]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

theorem wrap_overlap : ¬ Set.InjOn wrapMap Set.univ := by
  intro h
  let y : V := ![0, 2 * Real.pi, 0]
  have he : wrapMap 0 = wrapMap y := by
    simp [wrapMap, y, Real.sin_two_pi, Real.cos_two_pi]
  have e : (0 : V) = y := h (Set.mem_univ _) (Set.mem_univ _) he
  have h1 : (0 : ℝ) = 2 * Real.pi := congrFun e 1
  exact Real.two_pi_pos.ne h1

theorem wrap_development :
    IsDevelopmentOn Set.univ wrapMetric wrapMap ∧ ¬ Set.InjOn wrapMap Set.univ := by
  exact ⟨⟨isOpen_univ, ⟨wrap_smooth.contDiffOn,fun z _ => by
    rw [wrap_jacobian]
    exact Real.exp_pos _⟩, fun z _ => wrap_gram z⟩,wrap_overlap⟩

theorem metric_of_development (hp : IsDevelopmentOn D c ψ) : IsMetricOn D c := by
  refine ⟨hp.1, ?_, ?_⟩
  · intro y hy
    rw [← hp.2.2 hy]
    exact rightCauchyGreen_posDef _ (hp.2.1.2 y hy).ne'
  intro i j y hy
  have h (l k : Fin 3) : ContDiffAt ℝ 2 (fun z => deformationGradient ψ z l k) y :=
    (entry l k).contDiff.contDiffAt.comp y (dev_c2 hp hy)
  apply ContDiffAt.contDiffWithinAt
  have he : (fun z => c z i j) =ᶠ[𝓝 y] (fun z => spatialMetric ψ z i j) :=
    (dev_metric hp hy).mono fun _ e => congrArg (fun M : Mat => M i j) e
  apply ContDiffAt.congr_of_eventuallyEq _ he
  simp only [spatialMetric, rightCauchyGreen, Matrix.mul_apply, Matrix.transpose_apply]
  exact ContDiffAt.sum (f := fun k z => deformationGradient ψ z k i * deformationGradient ψ z k j)
    (fun k _ => (h k i).mul (h k j))

theorem wrap_obstruction :
    IsMetricOn Set.univ wrapMetric ∧ IsFlatOn Set.univ wrapMetric ∧
    ¬ ∃ (Ω : Set V) (χ ψ : V → V), IsReconstructionOn Set.univ wrapMetric Ω χ ψ := by
  obtain ⟨hg,hni⟩ := wrap_development
  have hc := metric_of_development hg
  refine ⟨hc,dev_flat hc hg,?_⟩
  rintro ⟨Ω,χ,ψ,hψ⟩
  obtain ⟨hp,hi⟩ := (reconstruction_iff_injective (c := wrapMetric) isConnected_univ ψ).mp
    ⟨Ω,χ,hψ⟩
  exact hni (dev_inj_transfer isConnected_univ hc hp hi hg)

end LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial.Reconstruction
