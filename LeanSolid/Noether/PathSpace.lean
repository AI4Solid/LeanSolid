module

public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Tactic.FunProp

/-! Smooth substitution on a compact space of paths. -/

@[expose] public section
noncomputable section
open Filter Set
open scoped ContDiff Topology
namespace LeanSolid.Noether

universe u
variable {K : Type*} {E F : Type u} [TopologicalSpace K] [CompactSpace K]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]


/-- Pointwise application of a continuous family of linear maps to
a continuous trajectory on a compact parameter domain. -/
def pathApply : C(K,E →L[ℝ] F) →L[ℝ] C(K,E) →L[ℝ] C(K,F) := by
  let A : C(K,E →L[ℝ] F) →ₗ[ℝ] C(K,E) →ₗ[ℝ] C(K,F) := {
    toFun := fun f => {
      toFun := fun u => ⟨fun x => f x (u x), f.continuous.clm_apply u.continuous⟩
      map_add' := by intro u v; ext x; simp
      map_smul' := by intro c u; ext x; simp }
    map_add' := by intro u v; ext f x; rfl
    map_smul' := by intro c u; ext f x; rfl }
  refine LinearMap.mkContinuous₂ (E := C(K,E →L[ℝ] F)) (F := C(K,E)) (G := C(K,F)) (σ₁₃ := RingHom.id ℝ) (σ₂₃ := RingHom.id ℝ) A 1 ?_
  intro f u
  rw [one_mul]
  apply (ContinuousMap.norm_le (A f u) (mul_nonneg (norm_nonneg f) (norm_nonneg u))).mpr
  intro x
  exact ((f x).le_opNorm (u x)).trans
    (mul_le_mul (f.norm_coe_le_norm x) (u.norm_coe_le_norm x) (norm_nonneg _) (norm_nonneg _))

theorem path_substitution_derivative (f : C(E,F)) (hf : ContDiff ℝ 1 f)
    (u : C(K,E)) :
    HasFDerivAt (fun v : C(K,E) => f.comp v)
      (pathApply (ContinuousMap.comp
        (⟨fderiv ℝ f,hf.continuous_fderiv (by simp)⟩ : C(E,E →L[ℝ] F)) u)) u := by
  let D : C(E,E →L[ℝ] F) := ⟨fderiv ℝ f,hf.continuous_fderiv (by simp)⟩
  rw [hasFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨r,hr,h⟩ := (Metric.continuousAt_iff (f := fun w : C(K,E) => D.comp w) (a := u)).mp
    (D.continuous_postcomp.continuousAt (x := u)) ε hε
  filter_upwards [Metric.ball_mem_nhds u hr] with v hv
  apply (ContinuousMap.norm_le _ (mul_nonneg hε.le (norm_nonneg _))).mpr
  intro x
  have hb (y : E) (hy : y ∈ Metric.ball (u x) r) :
      ‖fderiv ℝ f y - fderiv ℝ f (u x)‖ ≤ ε := by
    let w : C(K,E) := u + ContinuousMap.const K (y - u x)
    have hw : dist w u < r := by
      rw [dist_eq_norm]
      apply lt_of_le_of_lt _ (show ‖y-u x‖ < r by rwa [← dist_eq_norm])
      apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
      intro z
      simp [w]
    have hd := h hw
    have hd' : ‖D.comp w - D.comp u‖ < ε := (dist_eq_norm (D.comp w) (D.comp u)).symm.trans_lt hd
    have hn := ((D.comp w - D.comp u).norm_coe_le_norm x).trans hd'.le
    simpa [D,w] using hn
  have hm : v x ∈ Metric.ball (u x) r := by
    rw [Metric.mem_ball,dist_eq_norm]
    exact lt_of_le_of_lt ((v-u).norm_coe_le_norm x) (by rwa [← dist_eq_norm])
  exact ((convex_ball (u x) r).norm_image_sub_le_of_norm_fderiv_le'
    (fun y _ => hf.differentiable (by simp) y) hb (Metric.mem_ball_self hr) hm).trans
      (mul_le_mul_of_nonneg_left ((v-u).norm_coe_le_norm x) hε.le)

theorem smooth_path_substitution (f : C(E,F)) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun u : C(K,E) => f.comp u) := by
  rw [contDiff_infty]
  intro n
  induction n generalizing F with
  | zero => exact contDiff_zero.mpr f.continuous_postcomp
  | succ n ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv]
    have hd := path_substitution_derivative (K := K) f (hf.of_le (by simp))
    refine ⟨fun u => (hd u).differentiableAt,by simp,?_⟩
    let D : C(E,E →L[ℝ] F) := ⟨fderiv ℝ f,hf.continuous_fderiv (by simp)⟩
    have he : fderiv ℝ (fun u : C(K,E) => f.comp u) =
        fun u => pathApply (D.comp u) := funext fun u => (hd u).fderiv
    rw [he]
    exact pathApply.contDiff.comp (ih D (hf.fderiv_right (m := ∞) (by simp)))
end LeanSolid.Noether
