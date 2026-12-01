module

public import LeanSolid.ContinuumMechanics.Spherical
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Spherical stress fields regular at the center -/

@[expose] public section

namespace LeanSolid.ContinuumMechanics.Spherical

open LeanSolid.Math Filter
open scoped Topology

/-- Squared radius in the fixed orthonormal Cartesian basis. -/
noncomputable def squaredRadius (x : LeanSolid.Math.Vector 3) : ℝ := ∑ j, x j ^ 2

/-- Cartesian reconstruction from scalar profiles of squared radius. -/
noncomputable def regularCenterStress (a d : ℝ → ℝ) (x : LeanSolid.Math.Vector 3) : Tensor 3 :=
  a (squaredRadius x) • 1 + d (squaredRadius x) • Matrix.vecMulVec x x

/-- Smooth scalar profiles give a continuously differentiable Cartesian stress. -/
theorem regularCenterStress_contDiff (a d : ℝ → ℝ) (ha : ContDiff ℝ 1 a)
    (hd : ContDiff ℝ 1 d) (i j : Fin 3) :
    ContDiff ℝ 1 (fun x => regularCenterStress a d x i j) := by
  change ContDiff ℝ 1 (fun x : LeanSolid.Math.Vector 3 =>
    a (∑ k : Fin 3, x k ^ 2) * (1 : Tensor 3) i j +
      d (∑ k : Fin 3, x k ^ 2) * (x i * x j))
  fun_prop

/-- At the center the stress is isotropic. -/
@[simp] theorem regularCenterStress_zero (a d : ℝ → ℝ) :
    regularCenterStress a d 0 = a 0 • (1 : Tensor 3) := by
  ext i j
  simp [regularCenterStress, squaredRadius]

/-- In the spherical frame, the stress difference has a factor of the squared radius. -/
theorem regularCenterStress_position (a d : ℝ → ℝ) (r theta phi : ℝ) :
    regularCenterStress a d (position r theta phi) =
      sphericalStress (a (r ^ 2) + r ^ 2 * d (r ^ 2)) (a (r ^ 2)) theta phi := by
  have hsq : squaredRadius (position r theta phi) = r ^ 2 := by
    simp [squaredRadius, position, radial, Fin.sum_univ_succ]
    linear_combination (r ^ 2 * Real.sin theta ^ 2) * Real.sin_sq_add_cos_sq phi +
      r ^ 2 * Real.sin_sq_add_cos_sq theta
  rw [regularCenterStress, hsq, sphericalStress, position]
  ext i j
  simp [Matrix.vecMulVec_apply, smul_eq_mul, pow_two]
  ring

private theorem partial_regularCenterStress (a d : ℝ → ℝ)
    (x : LeanSolid.Math.Vector 3) (ha : DifferentiableAt ℝ a (squaredRadius x))
    (hd : DifferentiableAt ℝ d (squaredRadius x)) (i j k : Fin 3) :
    partialDeriv (fun y => regularCenterStress a d y i j) k x =
      deriv a (squaredRadius x) * (2 * x k) * (1 : Tensor 3) i j +
      (deriv d (squaredRadius x) * (2 * x k) * (x i * x j) +
        d (squaredRadius x) * ((Pi.single k (1 : ℝ) : LeanSolid.Math.Vector 3) i * x j +
          x i * (Pi.single k (1 : ℝ) : LeanSolid.Math.Vector 3) j)) := by
  have hq := HasFDerivAt.fun_sum (u := Finset.univ) fun l _ =>
    (hasFDerivAt_apply (𝕜 := ℝ) l x).pow 2
  change HasFDerivAt squaredRadius _ x at hq
  have h1 := (ha.hasDerivAt.comp_hasFDerivAt x hq).mul_const ((1 : Tensor 3) i j)
  have h2 := (hd.hasDerivAt.comp_hasFDerivAt x hq).mul
    ((hasFDerivAt_apply (𝕜 := ℝ) i x).mul (hasFDerivAt_apply (𝕜 := ℝ) j x))
  have h := h1.add h2
  change HasFDerivAt (fun y => regularCenterStress a d y i j) _ x at h
  unfold partialDeriv
  rw [h.fderiv]
  by_cases hik : i = k <;> by_cases hjk : j = k <;>
    simp [Pi.single_apply, mul_ite, hik, hjk] <;> ring

/-- Cartesian divergence of the regular spherical stress, valid also at zero. -/
theorem tensorDivergence_regularCenterStress (a d : ℝ → ℝ) (x : LeanSolid.Math.Vector 3)
    (ha : DifferentiableAt ℝ a (squaredRadius x))
    (hd : DifferentiableAt ℝ d (squaredRadius x)) :
    tensorDivergence (regularCenterStress a d) x =
      (2 * deriv a (squaredRadius x) + 4 * d (squaredRadius x) +
        2 * squaredRadius x * deriv d (squaredRadius x)) • x := by
  funext i
  simp only [tensorDivergence, partial_regularCenterStress a d x ha hd, Pi.smul_apply, smul_eq_mul]
  fin_cases i <;> simp [Fin.sum_univ_succ, Matrix.one_apply, squaredRadius] <;> ring

private theorem continuous_tensorDivergence_regularCenterStress (a d : ℝ → ℝ)
    (ha : ContDiff ℝ 1 a) (hd : ContDiff ℝ 1 d) :
    Continuous (tensorDivergence (regularCenterStress a d)) := by
  have hq : Continuous squaredRadius := by unfold squaredRadius; fun_prop
  have hda := ha.continuous_deriv_one
  have hdd := hd.continuous_deriv_one
  have hd0 := hd.continuous
  rw [show tensorDivergence (regularCenterStress a d) = fun x =>
    (2 * deriv a (squaredRadius x) + 4 * d (squaredRadius x) +
      2 * squaredRadius x * deriv d (squaredRadius x)) • x from funext fun x =>
    tensorDivergence_regularCenterStress a d x (ha.differentiable (by decide) _)
      (hd.differentiable (by decide) _)]
  fun_prop

/-- Smooth squared-radius profiles give the spherical divergence formula at every
nonzero radius, including on the polar axis. -/
theorem tensorDivergence_regularCenterStress_spherical (a d : ℝ → ℝ)
    (ha : ContDiff ℝ 1 a) (hd : ContDiff ℝ 1 d)
    (r theta phi : ℝ) (hr : r ≠ 0) (hTheta : theta ∈ Set.Icc 0 Real.pi) :
    let rr := fun t : ℝ => a (t ^ 2) + t ^ 2 * d (t ^ 2)
    tensorDivergence (regularCenterStress a d) (position r theta phi) =
      (deriv rr r + 2 * (rr r - a (r ^ 2)) / r) • radial theta phi := by
  dsimp only
  have hrr : DifferentiableAt ℝ (fun t : ℝ => a (t ^ 2) + t ^ 2 * d (t ^ 2)) r := by
    have ha' := ha.differentiable (by decide)
    have hd' := hd.differentiable (by decide)
    fun_prop
  funext i
  exact tensorDivergence_spherical_closedAngles (regularCenterStress a d) _
    (fun t => a (t ^ 2)) r theta phi hr hTheta i
    (regularCenterStress_contDiff a d ha hd i)
    (Filter.Eventually.of_forall fun t u v => regularCenterStress_position a d t u v) hrr

/-- The off-center spherical divergence converges to the Cartesian value zero
at the center for continuously differentiable squared-radius profiles. -/
theorem sphericalDivergence_tendsto_center (a d : ℝ → ℝ)
    (ha : ContDiff ℝ 1 a) (hd : ContDiff ℝ 1 d)
    (theta phi : ℝ) (hTheta : theta ∈ Set.Icc 0 Real.pi) :
    let rr := fun t : ℝ => a (t ^ 2) + t ^ 2 * d (t ^ 2)
    Tendsto (fun r : ℝ => (deriv rr r + 2 * (rr r - a (r ^ 2)) / r) • radial theta phi)
      (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 0) := by
  dsimp only
  have hDiv := continuous_tensorDivergence_regularCenterStress a d ha hd
  have h := hDiv.continuousAt.comp' (hasDerivAt_position_radius 0 theta phi).continuousAt
  have hZero : tensorDivergence (regularCenterStress a d) (position 0 theta phi) = 0 := by
    rw [tensorDivergence_regularCenterStress a d _
      (ha.differentiable (by decide) _) (hd.differentiable (by decide) _)]
    simp [position]
  have hLimit : Tendsto (fun r => tensorDivergence (regularCenterStress a d) (position r theta phi))
      (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 0) := by
    rw [← hZero]
    exact h.continuousWithinAt.tendsto
  apply hLimit.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact tensorDivergence_regularCenterStress_spherical a d ha hd r theta phi
    (show 0 < r from hr).ne' hTheta

/-- With zero center body force the regular stress satisfies center equilibrium. -/
theorem centerEquilibrium_regularCenterStress (a d : ℝ → ℝ)
    (b : LeanSolid.Math.Vector 3 → LeanSolid.Math.Vector 3)
    (ha : DifferentiableAt ℝ a 0) (hd : DifferentiableAt ℝ d 0) (hb : b 0 = 0) :
    tensorDivergence (regularCenterStress a d) 0 + b 0 = 0 := by
  rw [tensorDivergence_regularCenterStress a d 0, hb, smul_zero, add_zero]
  · simpa [squaredRadius] using ha
  · simpa [squaredRadius] using hd

/-- For smooth stress profiles and continuous body force, balance approaching
the center along a radial ray implies the Cartesian equilibrium at the center. -/
theorem centerEquilibrium_of_radialBalance (a d : ℝ → ℝ)
    (b : LeanSolid.Math.Vector 3 → LeanSolid.Math.Vector 3)
    (ha : ContDiff ℝ 1 a) (hd : ContDiff ℝ 1 d) (hb : ContinuousAt b 0)
    (hBal : ∀ᶠ r : ℝ in 𝓝[Set.Ioi (0 : ℝ)] 0,
      tensorDivergence (regularCenterStress a d) (position r 0 0) + b (position r 0 0) = 0) :
    tensorDivergence (regularCenterStress a d) 0 + b 0 = 0 := by
  have hDiv := continuous_tensorDivergence_regularCenterStress a d ha hd
  have hPath : position 0 0 0 = 0 := by simp [position]
  have hRes : ContinuousAt (fun r =>
      tensorDivergence (regularCenterStress a d) (position r 0 0) + b (position r 0 0)) 0 := by
    refine ContinuousAt.comp' (f := fun r : ℝ => position r 0 0)
      (g := fun x => tensorDivergence (regularCenterStress a d) x + b x) (x := (0 : ℝ)) ?_
      (hasDerivAt_position_radius 0 0 0).continuousAt
    rw [hPath]
    exact hDiv.continuousAt.add hb
  exact tendsto_nhds_unique (hRes.continuousWithinAt.tendsto.congr' hBal)
    tendsto_const_nhds |> fun h => by simpa only [hPath] using h

end LeanSolid.ContinuumMechanics.Spherical
