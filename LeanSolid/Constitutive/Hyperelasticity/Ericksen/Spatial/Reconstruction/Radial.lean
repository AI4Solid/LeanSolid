module

public import LeanSolid.Constitutive.Hyperelasticity.Ericksen.Spatial.Reconstruction.Paths
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Module
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.UnitInterval
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Tactic.NoncommRing
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.UniformSpace.CompactConvergence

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

set_option backward.isDefEq.respectTransparency false

/-- A path of linear maps viewed as one linear map into the space of paths. -/
def liftLinear (d : PathSpace (V →L[ℝ] Mat)) : V →L[ℝ] Tracks :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => ⟨fun t => d t v, by fun_prop⟩
      map_add' := fun u v => ContinuousMap.ext fun t => map_add (d t) u v
      map_smul' := fun a v => ContinuousMap.ext fun t => map_smul (d t) a v }

/-- A uniform first order estimate on the compact time interval. -/
theorem track_deriv {f : V → Tracks} (d : C(V × I, V →L[ℝ] Mat))
    (hd : ∀ v t, HasFDerivAt (fun w => f w t) (d (v,t)) v) (v : V) :
    HasFDerivAt f (liftLinear (d.curry v)) v := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ,hδ,hb⟩ := Metric.mem_nhds_iff.mp
    (d.curry.continuous.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds (d.curry v) hε))
  filter_upwards [Metric.ball_mem_nhds v hδ] with w hw
  apply (ContinuousMap.norm_le_of_nonempty _).mpr
  intro t
  have hbound (z : V) (hz : z ∈ Metric.ball v δ) : ‖d (z,t) - d (v,t)‖ ≤ ε := by
    have h : dist (d.curry z) (d.curry v) < ε := hb hz
    have ht : dist (d (z,t)) (d (v,t)) ≤ ε :=
      (ContinuousMap.dist_apply_le_dist (f := d.curry z) (g := d.curry v) t).trans h.le
    exact (dist_eq_norm (d (z,t)) (d (v,t))) ▸ ht
  exact (convex_ball v δ).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (f := fun z => f z t) (f' := fun z => d (z,t)) (φ := d (v,t))
    (fun z _ => (hd z t).hasFDerivWithinAt) hbound (Metric.mem_ball_self hδ) hw

/-- Values of a matrix field on the segment from a with direction v. -/
def along (a : V) (f : V → Mat) (hf : ContDiff ℝ 1 f) (v : V) : Tracks where
  toFun t := f (a + (t : ℝ) • v)
  continuous_toFun := hf.continuous.comp (by fun_prop : Continuous (fun t : I => a + (t : ℝ) • v))

theorem along_deriv (a : V) {f : V → Mat} (hf : ContDiff ℝ 1 f) (v : V) :
    HasFDerivAt (along a f hf)
      (liftLinear (⟨fun t => (t : ℝ) • fderiv ℝ f (a + (t : ℝ) • v),
        by have _h := hf.continuous_fderiv one_ne_zero; fun_prop⟩)) v := by
  let d : C(V × I, V →L[ℝ] Mat) :=
    ⟨fun p => (p.2 : ℝ) • fderiv ℝ f (a + (p.2 : ℝ) • p.1),
      by have _h := hf.continuous_fderiv one_ne_zero; fun_prop⟩
  refine track_deriv (f := along a f hf) d ?_ v
  intro u t
  have hr := (((hasFDerivAt_id (𝕜 := ℝ) u).const_smul (t : ℝ)).const_add a)
  have he := ((hf.differentiable one_ne_zero (a + (t : ℝ) • u)).hasFDerivAt).comp u hr
  convert he using 1 <;> try rfl
  apply ContinuousLinearMap.ext
  intro w
  change (t : ℝ) • fderiv ℝ f (a + (t : ℝ) • u) w =
    fderiv ℝ f (a + (t : ℝ) • u) ((t : ℝ) • w)
  exact (map_smul _ _ _).symm

variable {Γ : Fin 3 → V → Mat}

/-- Coefficient of the parallel transport equation along a radius. -/
def radial (a : V) (hΓ : ∀ i, ContDiff ℝ 1 (Γ i)) (v : V) : Tracks :=
  ∑ i, v i • along a (Γ i) (hΓ i) v

theorem radial_zero (a : V) (hΓ : ∀ i, ContDiff ℝ 1 (Γ i)) :
    radial a hΓ 0 = 0 := by simp [radial]

theorem radial_diff (a : V) (hΓ : ∀ i, ContDiff ℝ 1 (Γ i)) (v : V) :
    DifferentiableAt ℝ (radial a hΓ) v :=
  DifferentiableAt.fun_sum fun i _ =>
    (hasFDerivAt_apply i v).differentiableAt.smul (along_deriv a (hΓ i) v).differentiableAt

theorem radial_at (a : V) (hΓ : ∀ i, ContDiff ℝ 1 (Γ i)) (v : V) (t : I) :
    radial a hΓ v t = ∑ i, v i • Γ i (a + (t : ℝ) • v) := by
  change ContinuousMap.evalCLM ℝ t (radial a hΓ v) = _
  rw [radial, map_sum]
  exact Finset.sum_congr rfl fun i _ => map_smul (ContinuousMap.evalCLM ℝ t) _ _

theorem radial_partial (a : V) (hΓ : ∀ i, ContDiff ℝ 1 (Γ i)) (v : V)
    (t : I) (j : Fin 3) :
    fderiv ℝ (radial a hΓ) v (Pi.single j 1) t =
      Γ j (a + (t : ℝ) • v) +
        (t : ℝ) • ∑ i, v i • matrixPartial (Γ i) j (a + (t : ℝ) • v) := by
  have hh (i : Fin 3) := (hasFDerivAt_apply (𝕜 := ℝ) i v).smul (along_deriv a (hΓ i) v)
  have h := HasFDerivAt.fun_sum (u := Finset.univ) (fun i _ => hh i)
  let e : Tracks →L[ℝ] Mat := ContinuousMap.evalCLM ℝ t
  have hv := congrArg (fun L : V →L[ℝ] Tracks => e (L (Pi.single j 1))) h.fderiv
  change e (fderiv ℝ (radial a hΓ) v (Pi.single j 1)) = _
  refine hv.trans ?_
  rw [sum_apply, map_sum]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply, map_add, map_smul,
    Finset.sum_add_distrib]
  have hdiag (f : Fin 3 → Mat) : (∑ i, (Pi.single j (1 : ℝ) : V) i • f i) = f j := by
    simp [Pi.single_apply, ite_smul]
  rw [hdiag (fun i => e (along a (Γ i) (hΓ i) v)), add_comm, Finset.smul_sum]
  refine congrArg (fun M : Mat => Γ j (a + (t : ℝ) • v) + M) ?_
  apply Finset.sum_congr rfl
  intro i _
  rw [mp_eq ((hΓ i).differentiable one_ne_zero _)]
  exact smul_comm (v i) (t : ℝ) (fderiv ℝ (Γ i) (a + (t : ℝ) • v) (Pi.single j 1))

theorem direction_sum (f : V → Mat) (y v : V) (hf : DifferentiableAt ℝ f y) :
    fderiv ℝ f y v = ∑ i, v i • matrixPartial f i y := by
  have hb : v = ∑ i : Fin 3, v i • (Pi.single i (1 : ℝ) : V) := by
    funext i
    simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite]
  conv_lhs => rw [hb]
  simp only [map_sum, map_smul, mp_eq hf]

theorem radial_commute (a : V) (hΓ : ∀ i, ContDiff ℝ 1 (Γ i)) (v : V)
    (t : I) (j : Fin 3)
    (hf : ∀ i, matrixPartial (Γ i) j (a + (t : ℝ) • v) =
      matrixPartial (Γ j) i (a + (t : ℝ) • v) +
      Γ i (a + (t : ℝ) • v) * Γ j (a + (t : ℝ) • v) -
      Γ j (a + (t : ℝ) • v) * Γ i (a + (t : ℝ) • v)) :
    let y := a + (t : ℝ) • v
    fderiv ℝ (radial a hΓ) v (Pi.single j 1) t = Γ j y +
      (t : ℝ) • (fderiv ℝ (Γ j) y v + radial a hΓ v t * Γ j y - Γ j y * radial a hΓ v t) := by
  dsimp only
  rw [radial_partial, direction_sum _ _ _ ((hΓ j).differentiable one_ne_zero _), radial_at]
  simp only [hf, smul_sub, smul_add, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul,
    Matrix.mul_smul, Finset.sum_sub_distrib, Finset.sum_add_distrib]

theorem variation_algebra (H B K L : Mat) (s : ℝ) :
    s • (H * B * K + H * L) + (1 : ℝ) • (H * K) =
      H * (K + s • (L + B * K - K * B)) + (s • (H * K)) * B := by
  simp only [one_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.mul_sub,
    Matrix.mul_assoc]
  module

/-- Proposed derivative of the transported frame along axis j at each time of the radius. -/
def candidate (a : V) (hΓ : ∀ i, ContDiff ℝ 1 (Γ i)) (A : Mat) (v : V)
    (j : Fin 3) : Tracks where
  toFun t := (t : ℝ) • (solution A (radial a hΓ v) t * Γ j (a + (t : ℝ) • v))
  continuous_toFun := by
    have hg := (hΓ j).continuous
    fun_prop

theorem radial_variation (a : V) (hΓ : ∀ i, ContDiff ℝ 1 (Γ i))
    (A : Mat) (v : V) (j : Fin 3)
    (hu : IsUnit (pathOperator (radial a hΓ v)))
    (hf : ∀ (t : I) i, matrixPartial (Γ i) j (a + (t : ℝ) • v) =
      matrixPartial (Γ j) i (a + (t : ℝ) • v) +
      Γ i (a + (t : ℝ) • v) * Γ j (a + (t : ℝ) • v) -
      Γ j (a + (t : ℝ) • v) * Γ i (a + (t : ℝ) • v)) :
    fderiv ℝ (fun w => solution A (radial a hΓ w)) v (Pi.single j 1) =
      candidate a hΓ A v j := by
  let B := radial a hΓ v
  let f := fun s : ℝ => s • (timeExtension A B s * Γ j (a + s • v))
  apply variation_unique hu (solution_variation A (radial_diff a hΓ v) hu (Pi.single j 1))
  refine primitive_unique f _ _ (by simp [f]) ?_ ?_
  · intro t
    simp only [f, extension_at A hu, B]
    rfl
  · intro t
    let y := a + (t : ℝ) • v
    have hr : HasDerivAt (fun s : ℝ => a + s • v) v (t : ℝ) := by
      simpa using ((hasDerivAt_id (t : ℝ)).smul_const v).const_add a
    have hg := ((hΓ j).differentiable one_ne_zero y).hasFDerivAt.comp_hasDerivAt (t : ℝ) hr
    have he := (hasDerivAt_id (t : ℝ)).smul ((extension_deriv A B t).mul hg)
    have hB : timeExtension A B t = solution A B t := extension_at A hu t
    simp only [Pi.mul_apply, Function.comp_apply, id_eq, hB] at he
    change HasDerivAt f (solution A B t *
      (fderiv ℝ (radial a hΓ) v (Pi.single j 1) t) +
      ((t : ℝ) • (solution A B t * Γ j y)) * B t) (t : ℝ)
    rw [radial_commute a hΓ v t j (hf t)]
    refine he.congr_deriv ?_
    exact variation_algebra (solution A B t) (B t) (Γ j y) (fderiv ℝ (Γ j) y v) t

end LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial.Reconstruction
