module

public import LeanSolid.Math.FirstVariation
public import LeanSolid.Math.HigherVariation
public import LeanSolid.Math.ParametricField
public import LeanSolid.Noether.ActionInvariance
public import LeanSolid.Noether.TransformedField
public import LeanSolid.Noether.LocalGroup
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-! # Local first-order Noether identity on Cartesian domains

This module separates the coordinate space from the field components and uses
only the Cartesian variation calculus. See equations (9)–(12) of Noether
(1918), https://arxiv.org/abs/physics/0503066.
-/

@[expose] public section

open Filter Set LeanSolid.Math
open scoped ContDiff Matrix Topology
open MeasureTheory

namespace LeanSolid.Noether

variable {n m : ℕ}

/-- Negative of the fixed-coordinate field variation for coordinate generator
`ξ` and field generator `η`, in the sign convention of `current`. -/
noncomputable def negativeFixedCoordinateVariation (u η : Vector n → Vector m)
    (ξ : Vector n → Vector n) (x : Vector n) : Vector m :=
  fun i => (∑ j, fieldGradient u x i j * ξ x j) - η x i

/-- The fixed-coordinate generator computed from a smooth moving field,
with the sign convention used by the Noether current. -/
theorem fieldRate_eq_neg_fixedCoordinateVariation
    (U : ℝ × Vector n → Vector m) (χ : ℝ → Vector n → Vector n)
    (ξ : Vector n → Vector n) (η : Vector n → Vector m) (x : Vector n)
    (hχ₀ : χ 0 x = x) (hχ : HasDerivAt (fun ε => χ ε x) (ξ x) 0)
    (hU : DifferentiableAt ℝ U (0, x))
    (hη : HasDerivAt (fun ε => U (ε, χ ε x)) (η x) 0) (i : Fin m) :
    deriv (fun ε => U (ε, x) i) 0 =
      -negativeFixedCoordinateVariation (fun y => U (0, y)) η ξ x i := by
  let u (y : Vector n) := U (0, y)
  have hu : DifferentiableAt ℝ u x :=
    (hU.hasFDerivAt.comp x ((hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) x).prodMk
      (hasFDerivAt_id x))).differentiableAt
  have hrate := fixedCoordinateRate_of_movingField U χ x (ξ x) (η x) hχ₀ hχ hU hη
  have hd := hU.hasFDerivAt.comp_hasDerivAt 0
    ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const 0 x))
  have hscalar := (hasDerivAt_pi.mp hd i).deriv
  change deriv (fun ε => U (ε, x) i) 0 = (fderiv ℝ U (0, x) (1, 0)) i at hscalar
  rw [hscalar, hrate]
  have hgrad : (fderiv ℝ u x (ξ x)) i = ∑ j, fieldGradient u x i j * ξ x j := by
    let D := fderiv ℝ (fun y => u y i) x
    have hv : ξ x = ∑ j : Fin n, ξ x j • (Pi.single j (1 : ℝ) : Vector n) := by
      ext k
      simp [Finset.sum_apply, Pi.single_apply, mul_ite]
    have hD : (fderiv ℝ u x (ξ x)) i = D (ξ x) := by
      unfold D
      rw [fderiv_apply hu]
      rfl
    rw [hD]
    conv_lhs => rw [hv]
    simp only [map_sum, map_smul, smul_eq_mul, D, fieldGradient, partialDeriv, mul_comm]
  change η x i - (fderiv ℝ u x (ξ x)) i =
    -((∑ j, fieldGradient u x i j * ξ x j) - η x i)
  rw [hgrad, neg_sub]

/-- Noether current for a density `W` per unit coordinate volume,
its gradient derivative `P`, the negative fixed-coordinate variation `v`,
and the coordinate generator `ξ`. -/
def current (W : Vector n → ℝ) (P : Vector n → Fin m → Fin n → ℝ)
    (v : Vector n → Vector m) (ξ : Vector n → Vector n) (x : Vector n) : Vector n :=
  fun j => (W x • ξ x) j - ∑ i, P x i j * v x i

/-- Product-rule expansion of the Noether current for rectangular field gradients. -/
theorem divergence_current (W : Vector n → ℝ) (P : Vector n → Fin m → Fin n → ℝ)
    (v : Vector n → Vector m) (ξ : Vector n → Vector n)
    (hW : Differentiable ℝ W) (hP : ∀ i j, Differentiable ℝ (fun x => P x i j))
    (hv : ∀ i, Differentiable ℝ (fun x => v x i))
    (hξ : ∀ i, Differentiable ℝ (fun x => ξ x i)) (x : Vector n) :
    coordinateDivergence (current W P v ξ) x =
      (coordinateDivergence (fun y => W y • ξ y) x - fieldGradientPair (P x) (fieldGradient v x)) -
        v x ⬝ᵥ fieldGradientDivergence P x := by
  have hsum (j : Fin n) :
      partialDeriv (fun y => ∑ i, P y i j * v y i) j x =
        ∑ i, (partialDeriv (fun y => P y i j) j x * v x i +
          P x i j * partialDeriv (fun y => v y i) j x) := by
    have hd : ∀ i ∈ (Finset.univ : Finset (Fin m)),
        DifferentiableAt ℝ (fun y => P y i j * v y i) x :=
      fun i _ => ((hP i j).mul (hv i)) x
    have he : partialDeriv (fun y => ∑ i, P y i j * v y i) j x =
        ∑ i, partialDeriv (fun y => P y i j * v y i) j x :=
      (congrArg (fun f : Vector n →L[ℝ] ℝ => f (Pi.single j 1))
        (fderiv_fun_sum hd)).trans (sum_apply _ _ _)
    rw [he]
    exact Finset.sum_congr rfl fun i _ => congrFun (partial_mul (hP i j) (hv i) j) x
  have hsub (j : Fin n) := congrFun
    (partial_sub (f := fun y => (W y • ξ y) j) (g := fun y => ∑ i, P y i j * v y i)
      (hW.mul (hξ j)) (Differentiable.fun_sum fun i _ => (hP i j).mul (hv i)) j) x
  simp only [coordinateDivergence, current, hsub, Finset.sum_sub_distrib, hsum]
  rw [Finset.sum_comm (f := fun j i => _ + _)]
  simp only [fieldGradientPair, fieldGradientDivergence, fieldGradient, dotProduct,
    Finset.sum_add_distrib, Finset.mul_sum, mul_comm]
  abel

/-- Local first Noether identity for a first-order Cartesian Lagrangian.
The local invariance equation includes the coordinate term `div (W ξ)`.
The result holds before the Euler–Lagrange equation is imposed. -/
theorem firstOrderNoether_of_local_invariance
    (L : FirstOrderState n m → ℝ) (u v : Vector n → Vector m) (ξ : Vector n → Vector n)
    (hW : Differentiable ℝ (fun x => L (firstOrderState u x)))
    (hP : ∀ i j, Differentiable ℝ (fun x => firstOrderGradientDerivative L u x i j))
    (hv : ∀ i, Differentiable ℝ (fun x => v x i))
    (hξ : ∀ i, Differentiable ℝ (fun x => ξ x i)) (x : Vector n)
    (hinv : coordinateDivergence (fun y => L (firstOrderState u y) • ξ y) x =
      v x ⬝ᵥ firstOrderFieldDerivative L u x +
        fieldGradientPair (firstOrderGradientDerivative L u x) (fieldGradient v x)) :
    coordinateDivergence (current (fun y => L (firstOrderState u y))
      (firstOrderGradientDerivative L u) v ξ) x =
      v x ⬝ᵥ (firstOrderFieldDerivative L u x -
        fieldGradientDivergence (firstOrderGradientDerivative L u) x) := by
  rw [divergence_current _ _ v ξ hW hP hv hξ, hinv, add_sub_cancel_right, dotProduct_sub]

/-- Compute the fixed-coordinate density rate from the first-order state rate
of the transformed field. The negative sign matches the convention in `current`. -/
theorem fixedDensityRate_of_jet_rate
    (L : FirstOrderState n m → ℝ) (u v : Vector n → Vector m) (x : Vector n)
    (W : ℝ × Vector n → ℝ) (s : ℝ → FirstOrderState n m)
    (hL : DifferentiableAt ℝ L (firstOrderState u x))
    (hW : DifferentiableAt ℝ W (0, x))
    (hs₀ : s 0 = firstOrderState u x)
    (hs : HasDerivAt s ((-1 : ℝ) • (0, v x, fieldGradient v x)) 0)
    (hpath : ∀ᶠ ε : ℝ in nhds 0, W (ε, x) = L (s ε)) :
    fderiv ℝ W (0, x) (1, 0) =
      -(v x ⬝ᵥ firstOrderFieldDerivative L u x +
        fieldGradientPair (firstOrderGradientDerivative L u x) (fieldGradient v x)) := by
  have h₁ := hW.hasFDerivAt.comp_hasDerivAt 0
    ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const 0 x))
  have h₂ := HasDerivAt.congr_of_eventuallyEq
    (hasDerivAt_firstOrderDensity_along L u v x s (-1) hL hs₀ hs) hpath
  simpa using h₁.unique h₂

/-- Obtain the fixed-coordinate density rate from a smooth field family.
Only the field rate is specified. The gradient rate follows from commutation
of the parameter derivative with the spatial derivatives. -/
theorem fixedDensityRate_of_smooth_field
    (L : FirstOrderState n m → ℝ) (U : ℝ × Vector n → Vector m)
    (v : Vector n → Vector m) (x : Vector n)
    (hU : ∀ i, ContDiff ℝ ∞ (fun z => U z i))
    (hL : DifferentiableAt ℝ L (firstOrderState (fun y => U (0, y)) x))
    (hW : DifferentiableAt ℝ (fun z => L (firstOrderState (fun y => U (z.1, y)) z.2))
      (0, x))
    (hv : ∀ y i, deriv (fun ε => U (ε, y) i) 0 = -v y i) :
    fderiv ℝ (fun z => L (firstOrderState (fun y => U (z.1, y)) z.2)) (0, x) (1, 0) =
      -(v x ⬝ᵥ firstOrderFieldDerivative L (fun y => U (0, y)) x +
        fieldGradientPair (firstOrderGradientDerivative L (fun y => U (0, y)) x)
          (fieldGradient v x)) := by
  let w (y : Vector n) (i : Fin m) := deriv (fun ε => U (ε, y) i) 0
  have hw : w = fun y => -v y := by
    funext y i
    exact hv y i
  have hs := hasDerivAt_firstOrderState_family U hU 0 x
  change HasDerivAt (fun ε => firstOrderState (fun y => U (ε, y)) x)
    (0, w x, fieldGradient w x) 0 at hs
  have he : ((0 : Vector n), w x, fieldGradient w x) =
      (-1 : ℝ) • ((0 : Vector n), v x, fieldGradient v x) := by
    rw [hw]
    apply Prod.ext
    · simp
    · apply Prod.ext
      · ext i
        simp
      · ext i j
        simp [fieldGradient, partial_neg]
  exact fixedDensityRate_of_jet_rate L (fun y => U (0, y)) v x _
    (fun ε => firstOrderState (fun y => U (ε, y)) x) hL hW rfl
    (hs.congr_deriv he) (Eventually.of_forall fun _ => rfl)

/-- Connect the differentiated action of a moving domain to the first Noether
identity. The density rate is the derivative at fixed coordinates, with
`v` the negative fixed-coordinate field variation. -/
theorem firstOrderNoether_of_density_invariance
    (L : FirstOrderState n m → ℝ) (u v : Vector n → Vector m) (ξ : Vector n → Vector n)
    (W : ℝ × Vector n → ℝ)
    (hW₀ : (fun y => W (0, y)) = fun y => L (firstOrderState u y))
    (hW : Differentiable ℝ (fun y => L (firstOrderState u y)))
    (hP : ∀ i j, Differentiable ℝ (fun y => firstOrderGradientDerivative L u y i j))
    (hv : ∀ i, Differentiable ℝ (fun y => v y i))
    (hξ : ∀ i, Differentiable ℝ (fun y => ξ y i)) (x : Vector n)
    (hRate : fderiv ℝ W (0, x) (1, 0) =
      -(v x ⬝ᵥ firstOrderFieldDerivative L u x +
        fieldGradientPair (firstOrderGradientDerivative L u x) (fieldGradient v x)))
    (hinv : fderiv ℝ W (0, x) (1, 0) +
      coordinateDivergence (fun y => W (0, y) • ξ y) x = 0) :
    coordinateDivergence (current (fun y => L (firstOrderState u y))
      (firstOrderGradientDerivative L u) v ξ) x =
      v x ⬝ᵥ (firstOrderFieldDerivative L u x -
        fieldGradientDivergence (firstOrderGradientDerivative L u) x) := by
  apply firstOrderNoether_of_local_invariance L u v ξ hW hP hv hξ x
  have hFlux : (fun y => W (0, y) • ξ y) = fun y => L (firstOrderState u y) • ξ y :=
    congrArg (fun w : Vector n → ℝ => fun y => w y • ξ y) hW₀
  rw [hRate, hFlux] at hinv
  apply sub_eq_zero.mp
  simpa only [sub_eq_add_neg, add_comm] using hinv

/-- Local higher-order first Noether identity in jet-slot form. Each term
of the fixed-coordinate variation is paired with its formal-adjoint
coefficient, and the displayed two divergence terms give the current with
the sign convention of Noether's equation (12). -/
theorem higherOrderNoether_of_local_invariance {ι : Type*}
    (slots : Finset ι) (dirs : ι → List (Fin n))
    (A f : ι → Vector n → ℝ) (Q : Vector n → Vector n)
    (hA : ∀ i ∈ slots, ContDiff ℝ ∞ (A i))
    (hf : ∀ i ∈ slots, ContDiff ℝ ∞ (f i)) (x : Vector n)
    (hinv : (∑ i ∈ slots, A i x * iteratedPartial (dirs i) (f i) x) +
      coordinateDivergence Q x = 0) :
    (∑ i ∈ slots, formalAdjointPartial (dirs i) (A i) x * f i x) =
      -(coordinateDivergence (fun y j =>
        ∑ i ∈ slots, partialBoundaryCurrent (dirs i) (A i) (f i) y j) x +
        coordinateDivergence Q x) := by
  rw [sum_iteratedPartial_mul_eq_adjoint_add_divergence slots dirs A f hA hf x] at hinv
  linarith only [hinv]

/-- The forward conservation law for a smooth finite transformation family
and a smooth Lagrangian with finitely many slots of arbitrary spatial order.
The Euler–Lagrange expressions sum the formal adjoints by field component.
The identity holds off shell, and the current has zero divergence on shell. -/
theorem higherOrder_conservation_of_movingAction_germ {ι : Type*} [Fintype ι] [DecidableEq ι]
    (χ : ℝ × Vector n → Vector n) (U : ℝ × Vector n → Vector m)
    (L : Vector n × (ι → ℝ) → ℝ) (owner : ι → Fin m) (dirs : ι → List (Fin n))
    (hχ₀ : ∀ x, χ (0, x) = x) (hχ : ∀ x, ContDiffAt ℝ ∞ χ (0, x))
    (hU : ∀ x, ContDiffAt ℝ ∞ U (0, x)) (hL : ContDiff ℝ ∞ L) :
      let Z (p : ℝ × Vector n) (i : ι) :=
        iteratedPartial (dirs i) (fun y => U (p.1, y) (owner i)) p.2
      let W (p : ℝ × Vector n) := L (p.2, Z p)
      let A (i : ι) (x : Vector n) := fderiv ℝ L (x, Z (0, x)) (0, Pi.single i 1)
      let v (a : Fin m) (x : Vector n) := deriv (fun ε => U (ε, x) a) 0
      let E (a : Fin m) (x : Vector n) :=
        ∑ i ∈ Finset.univ.filter (fun i => owner i = a), formalAdjointPartial (dirs i) (A i) x
      let J (x : Vector n) (j : Fin n) :=
        (∑ i, partialBoundaryCurrent (dirs i) (A i) (v (owner i)) x j) +
          W (0, x) * fderiv ℝ χ (0, x) (1, 0) j
      (∀ c r, ∀ᶠ ε : ℝ in 𝓝 0,
        (∫ y in (fun x => χ (ε, x)) '' Metric.closedBall c r, W (ε, y)) =
          ∫ y in (fun x => χ (0, x)) '' Metric.closedBall c r, W (0, y)) →
      ∀ x, (∑ a, E a x * v a x) = -coordinateDivergence J x ∧
        ((∀ a, E a x = 0) → coordinateDivergence J x = 0) := by
  intro Z W A v E J hinv x
  let Q (y : Vector n) := W (0, y) • fderiv ℝ χ (0, y) (1, 0)
  let B (y : Vector n) (j : Fin n) :=
    ∑ i, partialBoundaryCurrent (dirs i) (A i) (v (owner i)) y j
  have hZ : ContDiff ℝ ∞ (fun y => Z (0, y)) := by
    apply contDiff_pi.mpr
    intro i
    change ContDiff ℝ ∞ (iteratedPartial (dirs i) (fun y => U (0, y) (owner i)))
    apply contDiff_iteratedPartial
    apply contDiff_iff_contDiffAt.mpr
    intro y
    exact (contDiffAt_pi.mp (hU y) (owner i)).comp y
      (contDiffAt_const.prodMk contDiffAt_id)
  have hA (i : ι) : ContDiff ℝ ∞ (A i) :=
    ((hL.fderiv_right (by simp)).comp (contDiff_id.prodMk hZ)).clm_apply contDiff_const
  have hv (a : Fin m) : ContDiff ℝ ∞ (v a) := by
    let F (p : ℝ × Vector n) := U p a
    have hs (y : Vector n) : ContDiffAt ℝ ∞ F (0, y) := contDiffAt_pi.mp (hU y) a
    have he : v a = fun y => fderiv ℝ F (0, y) (1, 0) := by
      funext y
      have hd : HasFDerivAt F (fderiv ℝ F (0, y)) (0, y) :=
        ((hs y).differentiableAt (by simp)).hasFDerivAt
      exact (hd.comp_hasDerivAt 0
        ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) y))).deriv
    rw [he]
    apply contDiff_iff_contDiffAt.mpr
    intro y
    exact (((hs y).fderiv_right (by simp)).comp y
      (contDiffAt_const.prodMk contDiffAt_id)).clm_apply contDiffAt_const
  have hrate := hasDerivAt_higherOrderDensity_family_at L U owner dirs 0 x (hU x)
    ((hL.differentiable (by simp)) _)
  have hd : HasDerivAt (fun ε => W (ε, x)) (fderiv ℝ W (0, x) (1, 0)) 0 := by
    have hs := contDiffAt_higherOrderDensity_family L U owner dirs
      (hL.of_le (by simp)) (0, x) (hU x)
    have hD : HasFDerivAt W (fderiv ℝ W (0, x)) (0, x) :=
      (hs.differentiableAt (by simp)).hasFDerivAt
    exact hD.comp_hasDerivAt 0
      ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) x))
  have hinvariance := local_density_invariance_of_coordinateFamily_germ χ W hχ₀ hχ
    (fun y => contDiffAt_higherOrderDensity_family L U owner dirs
      (hL.of_le (by simp)) (0, y) (hU y))
  have hi := hinvariance hinv x
  rw [hd.unique hrate] at hi
  have hcurrent := higherOrderNoether_of_local_invariance Finset.univ dirs A
    (fun i => v (owner i)) Q (fun i _ => hA i) (fun i _ => hv (owner i)) x hi
  have hgroup : (∑ a, E a x * v a x) =
      ∑ i, formalAdjointPartial (dirs i) (A i) x * v (owner i) x := by
    change (∑ a, (∑ i ∈ Finset.univ.filter (fun i => owner i = a),
      formalAdjointPartial (dirs i) (A i) x) * v a x) = _
    simp only [Finset.sum_mul, Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    simp
  have hQ (j : Fin n) : ContDiff ℝ ∞ (fun y => Q y j) := by
    have hξ : ContDiff ℝ ∞ (fun y : Vector n => fderiv ℝ χ (0, y) (1, 0)) := by
      apply contDiff_iff_contDiffAt.mpr
      intro y
      exact (((hχ y).fderiv_right (by simp)).comp y
        (contDiffAt_const.prodMk contDiffAt_id)).clm_apply contDiffAt_const
    exact (hL.comp (contDiff_id.prodMk hZ)).mul (contDiff_pi.mp hξ j)
  have hB (j : Fin n) : ContDiff ℝ ∞ (fun y => B y j) :=
    ContDiff.sum fun i _ => contDiff_partialBoundaryCurrent_component (dirs i)
      (hA i) (hv (owner i)) j
  have hdiv : coordinateDivergence J x =
      coordinateDivergence B x + coordinateDivergence Q x := by
    unfold coordinateDivergence
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    exact partial_add_at ((hB j).differentiable (by simp) x)
      ((hQ j).differentiable (by simp) x) j
  have he : (∑ a, E a x * v a x) = -coordinateDivergence J x := by
    rw [hgroup, hdiv]
    exact hcurrent
  refine ⟨he, fun hE => ?_⟩
  simpa [hE, eq_comm] using he

theorem higherOrder_conservation_of_movingAction {ι : Type*} [Fintype ι] [DecidableEq ι]
    (χ : ℝ × Vector n → Vector n) (U : ℝ × Vector n → Vector m)
    (L : Vector n × (ι → ℝ) → ℝ) (owner : ι → Fin m) (dirs : ι → List (Fin n))
    (hχ₀ : ∀ x, χ (0, x) = x) (hχ : ContDiff ℝ ∞ χ)
    (hU : ∀ x, ContDiffAt ℝ ∞ U (0, x)) (hL : ContDiff ℝ ∞ L) :
      let Z (p : ℝ × Vector n) (i : ι) :=
        iteratedPartial (dirs i) (fun y => U (p.1, y) (owner i)) p.2
      let W (p : ℝ × Vector n) := L (p.2, Z p)
      let A (i : ι) (x : Vector n) := fderiv ℝ L (x, Z (0, x)) (0, Pi.single i 1)
      let v (a : Fin m) (x : Vector n) := deriv (fun ε => U (ε, x) a) 0
      let E (a : Fin m) (x : Vector n) :=
        ∑ i ∈ Finset.univ.filter (fun i => owner i = a), formalAdjointPartial (dirs i) (A i) x
      let J (x : Vector n) (j : Fin n) :=
        (∑ i, partialBoundaryCurrent (dirs i) (A i) (v (owner i)) x j) +
          W (0, x) * fderiv ℝ χ (0, x) (1, 0) j
      (∀ c r, ∀ᶠ ε : ℝ in 𝓝 0,
        (∫ y in (fun x => χ (ε, x)) '' Metric.closedBall c r, W (ε, y)) =
          ∫ y in (fun x => χ (0, x)) '' Metric.closedBall c r, W (0, y)) →
      ∀ x, (∑ a, E a x * v a x) = -coordinateDivergence J x ∧
        ((∀ a, E a x = 0) → coordinateDivergence J x = 0) :=
  higherOrder_conservation_of_movingAction_germ χ U L owner dirs hχ₀
    (fun _ => hχ.contDiffAt) hU hL

theorem exists_transformedField_higherOrder_conservation {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (χ : ℝ × Vector n → Vector n) (V : ℝ × Vector n → Vector m)
    (L : Vector n × (ι → ℝ) → ℝ) (owner : ι → Fin m) (dirs : ι → List (Fin n))
    (hχ₀ : ∀ x, χ (0, x) = x)
    (hχ : ContDiff ℝ ∞ χ) (hV : ContDiff ℝ ∞ V) (hL : ContDiff ℝ ∞ L) :
    ∃ U : ℝ × Vector n → Vector m,
      (∀ x, ContDiffAt ℝ ∞ U (0, x) ∧
        ∀ᶠ p : ℝ × Vector n in 𝓝 (0, x), U (p.1, χ p) = V p) ∧
      let Z (p : ℝ × Vector n) (i : ι) :=
        iteratedPartial (dirs i) (fun y => U (p.1, y) (owner i)) p.2
      let W (p : ℝ × Vector n) := L (p.2, Z p)
      let A (i : ι) (x : Vector n) := fderiv ℝ L (x, Z (0, x)) (0, Pi.single i 1)
      let v (a : Fin m) (x : Vector n) := deriv (fun ε => U (ε, x) a) 0
      let E (a : Fin m) (x : Vector n) :=
        ∑ i ∈ Finset.univ.filter (fun i => owner i = a), formalAdjointPartial (dirs i) (A i) x
      let J (x : Vector n) (j : Fin n) :=
        (∑ i, partialBoundaryCurrent (dirs i) (A i) (v (owner i)) x j) +
          W (0, x) * fderiv ℝ χ (0, x) (1, 0) j
      (∀ c r, ∀ᶠ ε : ℝ in 𝓝 0,
        (∫ y in (fun x => χ (ε, x)) '' Metric.closedBall c r, W (ε, y)) =
          ∫ y in (fun x => χ (0, x)) '' Metric.closedBall c r, W (0, y)) →
      ∀ x, (∑ a, E a x * v a x) = -coordinateDivergence J x ∧
        ((∀ a, E a x = 0) → coordinateDivergence J x = 0) := by
  obtain ⟨U, hU⟩ := exists_transformedField_along_zero χ V hχ₀ hχ hV
  exact ⟨U, hU, higherOrder_conservation_of_movingAction χ U L owner dirs hχ₀ hχ
    (fun x => (hU x).1) hL⟩

/-- A finite-dimensional parameter family gives a conservation identity in
every parameter direction. Basis directions give the family in equation (13). -/
theorem higherOrder_conservation_in_parameter_directions_germ {ι : Type*} [Fintype ι]
    [DecidableEq ι] {ρ : ℕ}
    (χ : Vector ρ × Vector n → Vector n) (U : Vector ρ × Vector n → Vector m)
    (L : Vector n × (ι → ℝ) → ℝ) (owner : ι → Fin m) (dirs : ι → List (Fin n))
    (hχ₀ : ∀ x, χ (0, x) = x) (hχ : ∀ x, ContDiffAt ℝ ∞ χ (0, x))
    (hU : ∀ x, ContDiffAt ℝ ∞ U (0, x)) (hL : ContDiff ℝ ∞ L) :
    let Z (p : Vector ρ × Vector n) (i : ι) :=
      iteratedPartial (dirs i) (fun y => U (p.1, y) (owner i)) p.2
    let W (p : Vector ρ × Vector n) := L (p.2, Z p)
    let A (i : ι) (x : Vector n) := fderiv ℝ L (x, Z (0, x)) (0, Pi.single i 1)
    let E (a : Fin m) (x : Vector n) :=
      ∑ i ∈ Finset.univ.filter (fun i => owner i = a), formalAdjointPartial (dirs i) (A i) x
    (∀ c r, ∀ᶠ ε : Vector ρ in 𝓝 0,
      (∫ y in (fun x => χ (ε, x)) '' Metric.closedBall c r, W (ε, y)) =
        ∫ y in (fun x => χ (0, x)) '' Metric.closedBall c r, W (0, y)) →
    ∀ d : Vector ρ,
      let v (a : Fin m) (x : Vector n) := deriv (fun t : ℝ => U (t • d, x) a) 0
      let J (x : Vector n) (j : Fin n) :=
        (∑ i, partialBoundaryCurrent (dirs i) (A i) (v (owner i)) x j) +
          W (0, x) * fderiv ℝ χ (0, x) (d, 0) j
      ∀ x, (∑ a, E a x * v a x) = -coordinateDivergence J x ∧
        ((∀ a, E a x = 0) → coordinateDivergence J x = 0) := by
  intro Z W A E hinv d v J
  let P (p : ℝ × Vector n) : Vector ρ × Vector n := (p.1 • d, p.2)
  have hP : ContDiff ℝ ∞ P :=
    (contDiff_fst.smul contDiff_const).prodMk contDiff_snd
  have hP₀ (x : Vector n) : P (0, x) = (0, x) := by simp [P]
  have hχd : ∀ x, (χ ∘ P) (0, x) = x := fun x =>
    (congrArg χ (hP₀ x)).trans (hχ₀ x)
  have hUd (x : Vector n) : ContDiffAt ℝ ∞ (U ∘ P) (0, x) := by
    apply ContDiffAt.comp (0, x) _ hP.contDiffAt
    rw [hP₀]
    exact hU x
  have hχsmooth (x : Vector n) : ContDiffAt ℝ ∞ (χ ∘ P) (0, x) := by
    apply ContDiffAt.comp (0, x) _ hP.contDiffAt
    rw [hP₀]
    exact hχ x
  have h := higherOrder_conservation_of_movingAction_germ (χ ∘ P) (U ∘ P) L owner dirs
    hχd hχsmooth hUd hL
  dsimp only at h
  have ht : Tendsto (fun t : ℝ => t • d) (𝓝 0) (𝓝 0) := by
    have hc : ContinuousAt (fun t : ℝ => t • d) 0 :=
      (continuous_id.smul continuous_const).continuousAt
    change Tendsto (fun t : ℝ => t • d) (𝓝 0) (𝓝 ((0 : ℝ) • d)) at hc
    rwa [zero_smul] at hc
  have ha := h (fun c r => by
    have he : ∀ᶠ t : ℝ in 𝓝 0,
        (∫ y in (fun x => χ (t • d, x)) '' Metric.closedBall c r, W (t • d, y)) =
          ∫ y in (fun x => χ (0, x)) '' Metric.closedBall c r, W (0, y) := ht (hinv c r)
    simpa only [Function.comp_apply, P, zero_smul] using he)
  have hr (x : Vector n) :
      fderiv ℝ (χ ∘ P) (0, x) (1, 0) = fderiv ℝ χ (0, x) (d, 0) := by
    have hp : HasDerivAt (fun t : ℝ => P (t, x)) (d, 0) 0 := by
      simpa [P, Pi.smul_apply] using
        (((hasDerivAt_id (0 : ℝ)).smul (hasDerivAt_const (0 : ℝ) d)).prodMk
          (hasDerivAt_const (0 : ℝ) x))
    have h₁ := ((hχ x).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq
      0 hp (hP₀ x).symm
    have h₂ := ((hχsmooth x).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
      0 ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) x))
    exact h₂.unique h₁
  simpa only [Function.comp_apply, P, zero_smul, hr] using ha

theorem higherOrder_conservation_in_parameter_directions {ι : Type*} [Fintype ι]
    [DecidableEq ι] {ρ : ℕ}
    (χ : Vector ρ × Vector n → Vector n) (U : Vector ρ × Vector n → Vector m)
    (L : Vector n × (ι → ℝ) → ℝ) (owner : ι → Fin m) (dirs : ι → List (Fin n))
    (hχ₀ : ∀ x, χ (0, x) = x) (hχ : ContDiff ℝ ∞ χ)
    (hU : ∀ x, ContDiffAt ℝ ∞ U (0, x)) (hL : ContDiff ℝ ∞ L) :
    let Z (p : Vector ρ × Vector n) (i : ι) :=
      iteratedPartial (dirs i) (fun y => U (p.1, y) (owner i)) p.2
    let W (p : Vector ρ × Vector n) := L (p.2, Z p)
    let A (i : ι) (x : Vector n) := fderiv ℝ L (x, Z (0, x)) (0, Pi.single i 1)
    let E (a : Fin m) (x : Vector n) :=
      ∑ i ∈ Finset.univ.filter (fun i => owner i = a), formalAdjointPartial (dirs i) (A i) x
    (∀ c r, ∀ᶠ ε : Vector ρ in 𝓝 0,
      (∫ y in (fun x => χ (ε, x)) '' Metric.closedBall c r, W (ε, y)) =
        ∫ y in (fun x => χ (0, x)) '' Metric.closedBall c r, W (0, y)) →
    ∀ d : Vector ρ,
      let v (a : Fin m) (x : Vector n) := deriv (fun t : ℝ => U (t • d, x) a) 0
      let J (x : Vector n) (j : Fin n) :=
        (∑ i, partialBoundaryCurrent (dirs i) (A i) (v (owner i)) x j) +
          W (0, x) * fderiv ℝ χ (0, x) (d, 0) j
      ∀ x, (∑ a, E a x * v a x) = -coordinateDivergence J x ∧
        ((∀ a, E a x = 0) → coordinateDivergence J x = 0) :=
  higherOrder_conservation_in_parameter_directions_germ χ U L owner dirs hχ₀
    (fun _ => hχ.contDiffAt) hU hL

/-- The linear map from parameter directions to fixed-coordinate field rates. -/
noncomputable def parameterFieldRateMap {ρ : ℕ}
    (U : Vector ρ × Vector n → Vector m) : Vector ρ →ₗ[ℝ] (Vector n → Vector m) :=
  LinearMap.pi fun x => ((fderiv ℝ U (0, x)).comp
    (ContinuousLinearMap.inl ℝ (Vector ρ) (Vector n))).toLinearMap

/-- Observe a single parameter direction on every field of a chosen family. -/
noncomputable def familyParameterFieldRateMap {κ : Type*} {ρ : ℕ}
    (U : κ → Vector ρ × Vector n → Vector m) :
    Vector ρ →ₗ[ℝ] (κ → Vector n → Vector m) :=
  LinearMap.pi fun k => parameterFieldRateMap (U k)

/-- The common kernel is the intersection of the kernels on the individual fields. -/
theorem mem_ker_familyParameterFieldRateMap {κ : Type*} {ρ : ℕ}
    (U : κ → Vector ρ × Vector n → Vector m) (d : Vector ρ) :
    d ∈ LinearMap.ker (familyParameterFieldRateMap U) ↔
      ∀ k, d ∈ LinearMap.ker (parameterFieldRateMap (U k)) := by
  simp only [LinearMap.mem_ker]
  exact ⟨fun h k => congrFun h k, fun h => funext h⟩

/-- A basis of the simultaneous multiplier space, with actual parameter
directions realizing it. The count uses the common kernel, and the chosen
family of fields may be infinite. -/
theorem exists_familyParameterFieldRate_basis {κ : Type*} {ρ : ℕ}
    (U : κ → Vector ρ × Vector n → Vector m) :
    let T := familyParameterFieldRateMap U
    let N := ρ - Module.finrank ℝ (LinearMap.ker T)
    ∃ (b : Module.Basis (Fin N) ℝ (LinearMap.range T)) (d : Fin N → Vector ρ),
      ∀ i, T (d i) = (b i : κ → Vector n → Vector m) := by
  classical
  intro T N
  have hr := T.finrank_range_add_finrank_ker
  have hd : Module.finrank ℝ (Vector ρ) = ρ := by
    change Module.finrank ℝ (Fin ρ → ℝ) = ρ
    simp
  rw [hd] at hr
  have hn : Module.finrank ℝ (LinearMap.range T) = N := by
    dsimp only [N]
    omega
  let b := Module.finBasisOfFinrankEq ℝ (LinearMap.range T) hn
  have h (i) : ∃ d, T d = (b i : κ → Vector n → Vector m) := (b i).property
  exact ⟨b, fun i => (h i).choose, fun i => (h i).choose_spec⟩

/-- The parameter quotient by directions of zero field rate is equivalent
to the space of all field-rate multipliers. -/
noncomputable def parameterFieldRateQuotientEquiv {ρ : ℕ}
    (U : Vector ρ × Vector n → Vector m) :
    (Vector ρ ⧸ LinearMap.ker (parameterFieldRateMap U)) ≃ₗ[ℝ]
      LinearMap.range (parameterFieldRateMap U) :=
  (parameterFieldRateMap U).quotKerEquivRange

/-- The exact number of independent multipliers after removing zero-rate
directions is the parameter dimension minus the kernel dimension. -/
theorem finrank_parameterFieldRate_range {ρ : ℕ}
    (U : Vector ρ × Vector n → Vector m) :
    Module.finrank ℝ (LinearMap.range (parameterFieldRateMap U)) =
      ρ - Module.finrank ℝ (LinearMap.ker (parameterFieldRateMap U)) := by
  have h := (parameterFieldRateMap U).finrank_range_add_finrank_ker
  have hdim : Module.finrank ℝ (Vector ρ) = ρ := by
    change Module.finrank ℝ (Fin ρ → ℝ) = ρ
    simp
  rw [hdim] at h
  omega

/-- Each basis multiplier can be realized by an actual parameter direction.
The basis spans all multipliers and is indexed by the rank–nullity count. -/
theorem exists_parameterFieldRate_basis {ρ : ℕ}
    (U : Vector ρ × Vector n → Vector m) :
    let T := parameterFieldRateMap U
    ∃ (b : Module.Basis (Fin (ρ - Module.finrank ℝ (LinearMap.ker T))) ℝ
          (LinearMap.range T))
      (directions : Fin (ρ - Module.finrank ℝ (LinearMap.ker T)) → Vector ρ),
      ∀ i, T (directions i) = (b i : Vector n → Vector m) := by
  classical
  let T := parameterFieldRateMap U
  let b := Module.finBasisOfFinrankEq ℝ (LinearMap.range T) (finrank_parameterFieldRate_range U)
  have h (i) : ∃ d, T d = (b i : Vector n → Vector m) := (b i).property
  exact ⟨b, fun i => (h i).choose, fun i => (h i).choose_spec⟩

private theorem deriv_parameterLine_eq_fieldRate {ρ : ℕ}
    (U : Vector ρ × Vector n → Vector m) (d : Vector ρ) (x : Vector n) (a : Fin m)
    (hU : DifferentiableAt ℝ U (0, x)) :
    deriv (fun t : ℝ => U (t • d, x) a) 0 = parameterFieldRateMap U d x a := by
  have hp : HasDerivAt (fun t : ℝ => (t • d, x)) (d, 0) 0 := by
    simpa [Pi.smul_apply] using
      (((hasDerivAt_id (0 : ℝ)).smul (hasDerivAt_const (0 : ℝ) d)).prodMk
        (hasDerivAt_const (0 : ℝ) x))
  have hh : HasDerivAt (fun t : ℝ => U (t • d, x))
      (fderiv ℝ U (0, x) (d, 0)) 0 :=
    hU.hasFDerivAt.comp_hasDerivAt_of_eq 0 hp (by simp)
  exact ((hasFDerivAt_apply a (U (0 • d, x))).comp_hasDerivAt 0 hh).deriv

/-- A basis of the multiplier space gives exactly the rank–nullity number of independent multipliers, each with a Noether current. -/
theorem exists_basis_of_higherOrder_conservation_multipliers_germ {ι : Type*} [Fintype ι]
    [DecidableEq ι] {ρ : ℕ}
    (χ : Vector ρ × Vector n → Vector n) (U : Vector ρ × Vector n → Vector m)
    (L : Vector n × (ι → ℝ) → ℝ) (owner : ι → Fin m) (dirs : ι → List (Fin n))
    (hχ₀ : ∀ x, χ (0, x) = x) (hχ : ∀ x, ContDiffAt ℝ ∞ χ (0, x))
    (hU : ∀ x, ContDiffAt ℝ ∞ U (0, x)) (hL : ContDiff ℝ ∞ L) :
    let Z (p : Vector ρ × Vector n) (i : ι) :=
      iteratedPartial (dirs i) (fun y => U (p.1, y) (owner i)) p.2
    let W (p : Vector ρ × Vector n) := L (p.2, Z p)
    let A (i : ι) (x : Vector n) := fderiv ℝ L (x, Z (0, x)) (0, Pi.single i 1)
    let E (a : Fin m) (x : Vector n) :=
      ∑ i ∈ Finset.univ.filter (fun i => owner i = a), formalAdjointPartial (dirs i) (A i) x
    (∀ c r, ∀ᶠ ε : Vector ρ in 𝓝 0,
      (∫ y in (fun x => χ (ε, x)) '' Metric.closedBall c r, W (ε, y)) =
        ∫ y in (fun x => χ (0, x)) '' Metric.closedBall c r, W (0, y)) →
    let T := parameterFieldRateMap U
    let N := ρ - Module.finrank ℝ (LinearMap.ker T)
    ∃ (b : Module.Basis (Fin N) ℝ (LinearMap.range T))
      (d : Fin N → Vector ρ),
      (∀ i, T (d i) = (b i : Vector n → Vector m)) ∧
      ∀ i : Fin N,
        let J (x : Vector n) (j : Fin n) :=
          (∑ k, partialBoundaryCurrent (dirs k) (A k)
            (fun y => (b i : Vector n → Vector m) y (owner k)) x j) +
            W (0, x) * fderiv ℝ χ (0, x) (d i, 0) j
        ∀ x, (∑ a, E a x * (b i : Vector n → Vector m) x a) =
          -coordinateDivergence J x ∧
          ((∀ a, E a x = 0) → coordinateDivergence J x = 0) := by
  intro Z W A E hinv T N
  obtain ⟨b, d, hb⟩ := exists_parameterFieldRate_basis U
  refine ⟨b, d, hb, fun i => ?_⟩
  have hv (a : Fin m) (x : Vector n) :
      deriv (fun t : ℝ => U (t • d i, x) a) 0 = (b i : Vector n → Vector m) x a :=
    (deriv_parameterLine_eq_fieldRate U (d i) x a ((hU x).differentiableAt (by simp))).trans
      (congrFun (congrFun (hb i) x) a)
  have h := higherOrder_conservation_in_parameter_directions_germ χ U L owner dirs
    hχ₀ hχ hU hL hinv (d i)
  dsimp only at h
  simp only [hv] at h
  exact h

theorem exists_basis_of_higherOrder_conservation_multipliers {ι : Type*} [Fintype ι]
    [DecidableEq ι] {ρ : ℕ}
    (χ : Vector ρ × Vector n → Vector n) (U : Vector ρ × Vector n → Vector m)
    (L : Vector n × (ι → ℝ) → ℝ) (owner : ι → Fin m) (dirs : ι → List (Fin n))
    (hχ₀ : ∀ x, χ (0, x) = x) (hχ : ContDiff ℝ ∞ χ)
    (hU : ∀ x, ContDiffAt ℝ ∞ U (0, x)) (hL : ContDiff ℝ ∞ L) :
    let Z (p : Vector ρ × Vector n) (i : ι) :=
      iteratedPartial (dirs i) (fun y => U (p.1, y) (owner i)) p.2
    let W (p : Vector ρ × Vector n) := L (p.2, Z p)
    let A (i : ι) (x : Vector n) := fderiv ℝ L (x, Z (0, x)) (0, Pi.single i 1)
    let E (a : Fin m) (x : Vector n) :=
      ∑ i ∈ Finset.univ.filter (fun i => owner i = a), formalAdjointPartial (dirs i) (A i) x
    (∀ c r, ∀ᶠ ε : Vector ρ in 𝓝 0,
      (∫ y in (fun x => χ (ε, x)) '' Metric.closedBall c r, W (ε, y)) =
        ∫ y in (fun x => χ (0, x)) '' Metric.closedBall c r, W (0, y)) →
    let T := parameterFieldRateMap U
    let N := ρ - Module.finrank ℝ (LinearMap.ker T)
    ∃ (b : Module.Basis (Fin N) ℝ (LinearMap.range T))
      (d : Fin N → Vector ρ),
      (∀ i, T (d i) = (b i : Vector n → Vector m)) ∧
      ∀ i : Fin N,
        let J (x : Vector n) (j : Fin n) :=
          (∑ k, partialBoundaryCurrent (dirs k) (A k)
            (fun y => (b i : Vector n → Vector m) y (owner k)) x j) +
            W (0, x) * fderiv ℝ χ (0, x) (d i, 0) j
        ∀ x, (∑ a, E a x * (b i : Vector n → Vector m) x a) =
          -coordinateDivergence J x ∧
          ((∀ a, E a x = 0) → coordinateDivergence J x = 0) :=
  exists_basis_of_higherOrder_conservation_multipliers_germ χ U L owner dirs hχ₀
    (fun _ => hχ.contDiffAt) hU hL

/-- One basis of parameter directions gives the Noether currents on every field in the family. -/
theorem exists_family_basis_of_higherOrder_conservation_multipliers {κ ι : Type*} [Fintype ι]
    [DecidableEq ι] {ρ : ℕ}
    (χ : κ → Vector ρ × Vector n → Vector n) (U : κ → Vector ρ × Vector n → Vector m)
    (L : Vector n × (ι → ℝ) → ℝ) (owner : ι → Fin m) (dirs : ι → List (Fin n))
    (hχ₀ : ∀ k x, χ k (0, x) = x) (hχ : ∀ k x, ContDiffAt ℝ ∞ (χ k) (0, x))
    (hU : ∀ k x, ContDiffAt ℝ ∞ (U k) (0, x)) (hL : ContDiff ℝ ∞ L) :
    let Z (k : κ) (p : Vector ρ × Vector n) (i : ι) :=
      iteratedPartial (dirs i) (fun y => U k (p.1, y) (owner i)) p.2
    let W (k : κ) (p : Vector ρ × Vector n) := L (p.2, Z k p)
    let A (k : κ) (i : ι) (x : Vector n) := fderiv ℝ L (x, Z k (0, x)) (0, Pi.single i 1)
    let E (k : κ) (a : Fin m) (x : Vector n) :=
      ∑ i ∈ Finset.univ.filter (fun i => owner i = a), formalAdjointPartial (dirs i) (A k i) x
    (∀ k c r, ∀ᶠ ε : Vector ρ in 𝓝 0,
      (∫ y in (fun x => χ k (ε, x)) '' Metric.closedBall c r, W k (ε, y)) =
        ∫ y in (fun x => χ k (0, x)) '' Metric.closedBall c r, W k (0, y)) →
    let T := familyParameterFieldRateMap U
    let N := ρ - Module.finrank ℝ (LinearMap.ker T)
    ∃ (b : Module.Basis (Fin N) ℝ (LinearMap.range T))
      (d : Fin N → Vector ρ),
      (∀ i, T (d i) = (b i : κ → Vector n → Vector m)) ∧
      ∀ (i : Fin N) (k : κ),
        let J (x : Vector n) (j : Fin n) :=
          (∑ l, partialBoundaryCurrent (dirs l) (A k l)
            (fun y => (b i : κ → Vector n → Vector m) k y (owner l)) x j) +
            W k (0, x) * fderiv ℝ (χ k) (0, x) (d i, 0) j
        ∀ x, (∑ a, E k a x * (b i : κ → Vector n → Vector m) k x a) =
          -coordinateDivergence J x ∧
          ((∀ a, E k a x = 0) → coordinateDivergence J x = 0) := by
  intro Z W A E hinv T N
  obtain ⟨b, d, hb⟩ := exists_familyParameterFieldRate_basis U
  refine ⟨b, d, hb, fun i k => ?_⟩
  have hv (a : Fin m) (x : Vector n) :
      deriv (fun t : ℝ => U k (t • d i, x) a) 0 =
        (b i : κ → Vector n → Vector m) k x a :=
    (deriv_parameterLine_eq_fieldRate (U k) (d i) x a
      ((hU k x).differentiableAt (by simp))).trans (congrFun (congrFun (congrFun (hb i) k) x) a)
  have h := higherOrder_conservation_in_parameter_directions_germ (χ k) (U k) L owner dirs
    (hχ₀ k) (hχ k) (hU k) hL (hinv k) (d i)
  dsimp only at h
  simp only [hv] at h
  exact h

/-- If no nonzero parameter direction vanishes as a fixed-coordinate field
variation, the basis variations used as Euler–Lagrange multipliers are
linearly independent. The hypothesis concerns the chosen field family. -/
theorem linearIndependent_parameter_fieldRates {ρ : ℕ}
    (U : Vector ρ × Vector n → Vector m)
    (h : ∀ d : Vector ρ, (∀ x, fderiv ℝ U (0, x) (d, 0) = 0) → d = 0) :
    LinearIndependent ℝ (fun i : Fin ρ => fun x : Vector n =>
      fderiv ℝ U (0, x) (Pi.single i 1, 0)) := by
  let T := parameterFieldRateMap U
  have hi : Function.Injective T := by
    apply (LinearMap.ker_eq_bot).mp
    apply LinearMap.ker_eq_bot'.mpr
    intro d hd
    exact h d (fun x => congrFun hd x)
  have he : (fun i : Fin ρ => fun x : Vector n =>
      fderiv ℝ U (0, x) (Pi.single i 1, 0)) = T ∘ Pi.basisFun ℝ (Fin ρ) := by
    funext i x
    change _ = T ((Pi.basisFun ℝ (Fin ρ)) i) x
    rw [Pi.basisFun_apply]
    rfl
  rw [he]
  exact (Pi.basisFun ℝ (Fin ρ)).linearIndependent.map' T (LinearMap.ker_eq_bot.mpr hi)

/-- Equation (13) and linear independence of its field-variation multipliers,
under the hypothesis that the fixed-coordinate rate map has trivial kernel. -/
theorem higherOrder_conservation_with_independent_multipliers {ι : Type*} [Fintype ι]
    [DecidableEq ι] {ρ : ℕ}
    (χ : Vector ρ × Vector n → Vector n) (U : Vector ρ × Vector n → Vector m)
    (L : Vector n × (ι → ℝ) → ℝ) (owner : ι → Fin m) (dirs : ι → List (Fin n))
    (hχ₀ : ∀ x, χ (0, x) = x) (hχ : ContDiff ℝ ∞ χ)
    (hU : ∀ x, ContDiffAt ℝ ∞ U (0, x)) (hL : ContDiff ℝ ∞ L)
    (hEssential : ∀ d : Vector ρ, (∀ x, fderiv ℝ U (0, x) (d, 0) = 0) → d = 0) :
    let Z (p : Vector ρ × Vector n) (i : ι) :=
      iteratedPartial (dirs i) (fun y => U (p.1, y) (owner i)) p.2
    let W (p : Vector ρ × Vector n) := L (p.2, Z p)
    let A (i : ι) (x : Vector n) := fderiv ℝ L (x, Z (0, x)) (0, Pi.single i 1)
    let E (a : Fin m) (x : Vector n) :=
      ∑ i ∈ Finset.univ.filter (fun i => owner i = a), formalAdjointPartial (dirs i) (A i) x
    (∀ c r, ∀ᶠ ε : Vector ρ in 𝓝 0,
      (∫ y in (fun x => χ (ε, x)) '' Metric.closedBall c r, W (ε, y)) =
        ∫ y in (fun x => χ (0, x)) '' Metric.closedBall c r, W (0, y)) →
    let v (k : Fin ρ) (x : Vector n) (a : Fin m) :=
      deriv (fun t : ℝ => U (t • Pi.single k 1, x) a) 0
    let J (k : Fin ρ) (x : Vector n) (j : Fin n) :=
      (∑ i, partialBoundaryCurrent (dirs i) (A i) (fun y => v k y (owner i)) x j) +
        W (0, x) * fderiv ℝ χ (0, x) (Pi.single k 1, 0) j
    LinearIndependent ℝ v ∧
      ∀ k x, (∑ a, E a x * v k x a) = -coordinateDivergence (J k) x ∧
        ((∀ a, E a x = 0) → coordinateDivergence (J k) x = 0) := by
  intro Z W A E hinv v J
  refine ⟨?_, fun k => ?_⟩
  · have hv : v = fun k x => fderiv ℝ U (0, x) (Pi.single k 1, 0) := by
      funext k x a
      let d : Vector ρ := Pi.single k 1
      have hp : HasDerivAt (fun t : ℝ => (t • d, x)) (d, 0) 0 := by
        simpa [Pi.smul_apply] using
          (((hasDerivAt_id (0 : ℝ)).smul (hasDerivAt_const (0 : ℝ) d)).prodMk
            (hasDerivAt_const (0 : ℝ) x))
      have hd : HasFDerivAt U (fderiv ℝ U (0, x)) (0, x) :=
        ((hU x).differentiableAt (by simp)).hasFDerivAt
      have hh : HasDerivAt (fun t : ℝ => U (t • d, x))
          (fderiv ℝ U (0, x) (d, 0)) 0 :=
        hd.comp_hasDerivAt_of_eq 0 hp (by simp)
      exact ((hasFDerivAt_apply a (U (0 • d, x))).comp_hasDerivAt 0 hh).deriv
    rw [hv]
    exact linearIndependent_parameter_fieldRates U hEssential
  · exact higherOrder_conservation_in_parameter_directions χ U L owner dirs
      hχ₀ hχ hU hL hinv (Pi.single k 1)

/-- For an additive parameter action on field values at fixed coordinates,
a direction has zero field rate exactly when its full one-parameter subgroup
fixes the chosen field. Differentiability of the action in the field value
allows the derivative at zero to be transported to any group parameter. -/
theorem fieldRate_eq_zero_iff_additiveAction_fixes_field {ρ : ℕ}
    (A : Vector ρ → Vector n → Vector m → Vector m)
    (u : Vector n → Vector m)
    (hzero : ∀ x z, A 0 x z = z)
    (hadd : ∀ p q x z, A (p + q) x z = A p x (A q x z))
    (hA : ∀ p x, DifferentiableAt ℝ (A p x) (u x))
    (horbit : ∀ x, DifferentiableAt ℝ
      (fun p : Vector ρ × Vector n => A p.1 p.2 (u p.2)) (0, x))
    (d : Vector ρ) :
    (∀ x, fderiv ℝ (fun p : Vector ρ × Vector n => A p.1 p.2 (u p.2))
      (0, x) (d, 0) = 0) ↔ (∀ (t : ℝ) x, A (t • d) x (u x) = u x) := by
  let U (p : Vector ρ × Vector n) := A p.1 p.2 (u p.2)
  have hrate (x : Vector n) : HasDerivAt (fun t : ℝ => A (t • d) x (u x))
      (fderiv ℝ U (0, x) (d, 0)) 0 := by
    have hp : HasDerivAt (fun t : ℝ => (t • d, x)) (d, 0) 0 := by
      simpa [Pi.smul_apply] using
        (((hasDerivAt_id (0 : ℝ)).smul (hasDerivAt_const (0 : ℝ) d)).prodMk
          (hasDerivAt_const (0 : ℝ) x))
    exact (horbit x).hasFDerivAt.comp_hasDerivAt_of_eq 0 hp (by simp)
  constructor
  · intro hz t x
    let f (s : ℝ) := A (s • d) x (u x)
    have hf0 : HasDerivAt f 0 0 := (hrate x).congr_deriv (hz x)
    have hf (r : ℝ) : HasDerivAt f 0 r := by
      have h₁ : HasDerivAt (fun s : ℝ => f (s - r)) 0 r := by
        have hp : HasDerivAt (fun s : ℝ => s - r) 1 r := (hasDerivAt_id r).sub_const r
        have hf' : HasDerivAt f 0 (r - r) := by rwa [sub_self]
        have hh := hf'.scomp r (h := fun s : ℝ => s - r) hp
        exact hh.congr_deriv (by simp)
      have hfd : f (r - r) = u x := by simp [f, hzero]
      have h₂ := (hA (r • d) x).hasFDerivAt.comp_hasDerivAt_of_eq r h₁ hfd.symm
      have he : (fun s : ℝ => A (r • d) x (f (s - r))) = f := by
        funext s
        change A (r • d) x (A ((s - r) • d) x (u x)) = A (s • d) x (u x)
        rw [← hadd, ← add_smul, add_comm r, sub_add_cancel]
      change HasDerivAt (fun s => A (r • d) x (f (s - r))) _ r at h₂
      rw [he] at h₂
      simpa only [map_zero] using h₂
    have he := is_const_of_deriv_eq_zero (fun r => (hf r).differentiableAt)
      (fun r => (hf r).deriv) t 0
    simpa [f, hzero] using he
  · intro hfix x
    have he : (fun t : ℝ => A (t • d) x (u x)) = fun _ : ℝ => u x :=
      funext fun t => hfix t x
    have hd := hrate x
    rw [he] at hd
    exact hd.unique (hasDerivAt_const (0 : ℝ) (u x))

/-- A chosen field whose stabilizer contains no nonzero parameter line has
independent Euler–Lagrange multipliers for an additive action at fixed coordinates. -/
theorem linearIndependent_fieldRates_of_additiveAction {ρ : ℕ}
    (A : Vector ρ → Vector n → Vector m → Vector m) (u : Vector n → Vector m)
    (hzero : ∀ x z, A 0 x z = z)
    (hadd : ∀ p q x z, A (p + q) x z = A p x (A q x z))
    (hA : ∀ p x, DifferentiableAt ℝ (A p x) (u x))
    (horbit : ∀ x, DifferentiableAt ℝ
      (fun p : Vector ρ × Vector n => A p.1 p.2 (u p.2)) (0, x))
    (hfix : ∀ d : Vector ρ, (∀ (t : ℝ) x, A (t • d) x (u x) = u x) → d = 0) :
    LinearIndependent ℝ (fun i : Fin ρ => fun x : Vector n =>
      fderiv ℝ (fun p : Vector ρ × Vector n => A p.1 p.2 (u p.2))
        (0, x) (Pi.single i 1, 0)) :=
  linearIndependent_parameter_fieldRates _ fun d hd =>
    hfix d ((fieldRate_eq_zero_iff_additiveAction_fixes_field A u hzero hadd hA horbit d).mp hd)

/-- In the moving-domain setting a direction with zero fixed-coordinate field
rate also has zero transport divergence when the action is invariant.
These are the two vanishing terms in Noether's footnote 13. -/
theorem transport_divergence_eq_zero_of_zero_fieldRate {ι : Type*} [Fintype ι]
    [DecidableEq ι] (χ : ℝ × Vector n → Vector n) (U : ℝ × Vector n → Vector m)
    (L : Vector n × (ι → ℝ) → ℝ) (owner : ι → Fin m) (dirs : ι → List (Fin n))
    (hχ₀ : ∀ x, χ (0, x) = x) (hχ : ContDiff ℝ ∞ χ)
    (hU : ∀ x, ContDiffAt ℝ ∞ U (0, x)) (hL : ContDiff ℝ 1 L)
    (hzero : ∀ x a, deriv (fun t : ℝ => U (t, x) a) 0 = 0) :
    let W (p : ℝ × Vector n) :=
      L (p.2, fun i => iteratedPartial (dirs i) (fun y => U (p.1, y) (owner i)) p.2)
    (∀ c r, ∀ᶠ t : ℝ in 𝓝 0,
      (∫ y in (fun x => χ (t, x)) '' Metric.closedBall c r, W (t, y)) =
        ∫ y in (fun x => χ (0, x)) '' Metric.closedBall c r, W (0, y)) →
    ∀ x, coordinateDivergence (fun y => W (0, y) • fderiv ℝ χ (0, y) (1, 0)) x = 0 := by
  intro W hinv x
  have hs (y : Vector n) : ContDiffAt ℝ 1 W (0, y) :=
    contDiffAt_higherOrderDensity_family L U owner dirs hL (0, y) (hU y)
  have hi := local_density_invariance_of_smooth_coordinateFamily_near_zero χ W
    hχ₀ hχ hs hinv x
  have hD : HasFDerivAt W (fderiv ℝ W (0, x)) (0, x) :=
    ((hs x).differentiableAt (by simp)).hasFDerivAt
  have hd := hD.comp_hasDerivAt 0
    ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) x))
  have hr := hasDerivAt_higherOrderDensity_family_at L U owner dirs 0 x (hU x)
    (hL.differentiable_one _)
  have hz (js : List (Fin n)) : iteratedPartial js (fun _ => (0 : ℝ)) = fun _ => 0 := by
    induction js with
    | nil => rfl
    | cons j js ih =>
      change partialDeriv (iteratedPartial js (fun _ => 0)) j = fun _ => 0
      rw [ih, partial_const]
  have he (a : Fin m) : (fun y => deriv (fun t : ℝ => U (t, y) a) 0) = fun _ => 0 :=
    funext fun y => hzero y a
  have hrate : fderiv ℝ W (0, x) (1, 0) = 0 := by
    have hh : HasDerivAt (fun t : ℝ => W (t, x)) _ 0 := hd
    simpa only [he, hz, mul_zero, Finset.sum_const_zero] using hh.unique hr
  rwa [hrate, zero_add] at hi

/-- The kernel consists exactly of parameter lines preserving the chosen graph. -/
theorem parameterFieldRate_mem_ker_iff_additiveAction_fixes_graph {ρ : ℕ}
    (A : Vector ρ → (Vector n × Vector m) → (Vector n × Vector m))
    (χ : Vector ρ × Vector n → Vector n) (U : Vector ρ × Vector n → Vector m)
    (hadd : ∀ p q z, A (p + q) z = A p (A q z))
    (hA : ∀ p, Differentiable ℝ (A p))
    (hχ : Differentiable ℝ χ) (hU : Differentiable ℝ U)
    (hχ₀ : ∀ x, χ (0, x) = x)
    (hgraph : ∀ p x, A p (x, U (0, x)) = (χ (p, x), U (p, χ (p, x))))
    (hsurj : ∀ p, Function.Surjective (fun x => χ (p, x)))
    (d : Vector ρ) :
    d ∈ LinearMap.ker (parameterFieldRateMap U) ↔ ∀ (t : ℝ) x,
      A (t • d) (x, U (0, x)) = (χ (t • d, x), U (0, χ (t • d, x))) := by
  constructor
  · intro hd
    let P (p : ℝ × Vector n) : Vector ρ × Vector n := (p.1 • d, p.2)
    have hP : Differentiable ℝ P := ((contDiff_fst.smul contDiff_const).prodMk
      contDiff_snd : ContDiff ℝ ∞ P).differentiable (by simp)
    have hP₀ (x : Vector n) : P (0, x) = (0, x) := by simp [P]
    have hz (x : Vector n) : fderiv ℝ (U ∘ P) (0, x) (1, 0) = 0 := by
      have hp : HasDerivAt (fun t : ℝ => P (t, x)) (d, 0) 0 := by
        simpa [P, Pi.smul_apply] using
          (((hasDerivAt_id (0 : ℝ)).smul (hasDerivAt_const (0 : ℝ) d)).prodMk
            (hasDerivAt_const (0 : ℝ) x))
      have h₁ := (hU (0, x)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hp (hP₀ x).symm
      have h₂ := ((hU.comp hP) (0, x)).hasFDerivAt.comp_hasDerivAt 0
        ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) x))
      exact (h₂.unique h₁).trans (congrFun hd x)
    have he := transformedField_eq_base_of_zero_rate_additiveAction
      (fun t : ℝ => A (t • d)) (χ ∘ P) (U ∘ P)
      (fun r s z => by rw [add_smul, hadd]) (fun t => hA (t • d))
      (hχ.comp hP) (hU.comp hP)
      (fun x => by simpa only [Function.comp_apply, P, zero_smul] using hχ₀ x)
      (fun t x => by simpa only [Function.comp_apply, P, zero_smul] using hgraph (t • d) x)
      (fun t => hsurj (t • d)) hz
    intro t x
    have hy : U (t • d, χ (t • d, x)) = U (0, χ (t • d, x)) := by
      simpa only [Function.comp_apply, P, zero_smul] using he t (χ (t • d, x))
    rw [hgraph, hy]
  · intro hfix
    apply LinearMap.mem_ker.mpr
    funext y
    have he (t : ℝ) : U (t • d, y) = U (0, y) := by
      obtain ⟨x, hx⟩ := hsurj (t • d) y
      have hh := congrArg Prod.snd ((hgraph (t • d) x).symm.trans (hfix t x))
      simpa only [hx] using hh
    have hp : HasDerivAt (fun t : ℝ => (t • d, y)) (d, 0) 0 := by
      simpa [Pi.smul_apply] using
        (((hasDerivAt_id (0 : ℝ)).smul (hasDerivAt_const (0 : ℝ) d)).prodMk
          (hasDerivAt_const (0 : ℝ) y))
    have hd : HasDerivAt (fun t : ℝ => U (t • d, y))
        (fderiv ℝ U (0, y) (d, 0)) 0 :=
      (hU (0, y)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hp (by simp)
    have hd' : HasDerivAt (fun t : ℝ => U (t • d, y)) 0 0 := by
      rw [show (fun t : ℝ => U (t • d, y)) = (fun _ => U (0, y)) from funext he]
      exact hasDerivAt_const (0 : ℝ) (U (0, y))
    exact hd.unique hd'

/-- For a globally represented additive action with moving coordinates,
the absence of a nonzero parameter line preserving the chosen graph
implies independence of the field-variation multipliers. -/
theorem linearIndependent_fieldRates_of_additiveAction_on_graph {ρ : ℕ}
    (A : Vector ρ → (Vector n × Vector m) → (Vector n × Vector m))
    (χ : Vector ρ × Vector n → Vector n) (U : Vector ρ × Vector n → Vector m)
    (hadd : ∀ p q z, A (p + q) z = A p (A q z))
    (hA : ∀ p, Differentiable ℝ (A p))
    (hχ : Differentiable ℝ χ) (hU : Differentiable ℝ U)
    (hχ₀ : ∀ x, χ (0, x) = x)
    (hgraph : ∀ p x, A p (x, U (0, x)) = (χ (p, x), U (p, χ (p, x))))
    (hsurj : ∀ p, Function.Surjective (fun x => χ (p, x)))
    (hfix : ∀ d : Vector ρ, (∀ (t : ℝ) x,
      A (t • d) (x, U (0, x)) = (χ (t • d, x), U (0, χ (t • d, x)))) → d = 0) :
    LinearIndependent ℝ (fun i : Fin ρ => fun x : Vector n =>
      fderiv ℝ U (0, x) (Pi.single i 1, 0)) := by
  apply linearIndependent_parameter_fieldRates
  intro d hd
  exact hfix d ((parameterFieldRate_mem_ker_iff_additiveAction_fixes_graph
    A χ U hadd hA hχ hU hχ₀ hgraph hsurj d).mp
      (LinearMap.mem_ker.mpr (funext hd)))

/-- Apply the local graph criterion to a local one-parameter subgroup of
an arbitrary acting group. The group itself need not be commutative. -/
theorem transformedField_eq_base_of_zero_rate_groupCurve {G : Type*} [Group G]
    [MulAction G (Vector n × Vector m)]
    (g : ℝ → G) (I : Set ℝ) (hI : IsOpen I) (hIc : IsPreconnected I) (h0 : 0 ∈ I)
    (hg : ∀ r ∈ I, ∀ᶠ s : ℝ in 𝓝 0, g (r + s) = g r * g s)
    (χ : ℝ × Vector n → Vector n) (U : ℝ × Vector n → Vector m)
    (hA : ∀ r ∈ I, Differentiable ℝ (fun z : Vector n × Vector m => g r • z))
    (hχ : ∀ t ∈ I, ∀ x, DifferentiableAt ℝ χ (t, x))
    (hU : ∀ t ∈ I, ∀ x, DifferentiableAt ℝ U (t, x))
    (hχ₀ : ∀ x, χ (0, x) = x)
    (hgraph : ∀ t ∈ I, ∀ x, g t • (x, U (0, x)) = (χ (t, x), U (t, χ (t, x))))
    (hsurj : ∀ t ∈ I, Function.Surjective (fun x => χ (t, x)))
    (hz : ∀ x, fderiv ℝ U (0, x) (1, 0) = 0) :
    ∀ t ∈ I, ∀ y, U (t, y) = U (0, y) := by
  apply transformedField_eq_base_of_zero_rate_localAction (fun t z => g t • z)
    χ U I hI hIc h0 _ hA hχ hU hχ₀ hgraph hsurj hz
  intro r hr z
  filter_upwards [hg r hr] with s hs
  rw [hs, mul_smul]

/-- For a supplied local one-parameter subgroup in identity coordinates,
its tangent belongs to the field-rate kernel exactly when the subgroup
preserves the chosen graph throughout the parameter interval. -/
theorem parameterFieldRate_mem_ker_iff_groupCurve_fixes_graph {G : Type*} [Group G]
    [MulAction G (Vector n × Vector m)] {ρ : ℕ}
    (e : Vector ρ → G) (c : ℝ → Vector ρ) (d : Vector ρ)
    (I : Set ℝ) (hI : IsOpen I) (hIc : IsPreconnected I) (h0 : 0 ∈ I)
    (hc₀ : c 0 = 0) (hc : ∀ t ∈ I, DifferentiableAt ℝ c t) (hcd : HasDerivAt c d 0)
    (hg : ∀ r ∈ I, ∀ᶠ s : ℝ in 𝓝 0, e (c (r + s)) = e (c r) * e (c s))
    (χ : Vector ρ × Vector n → Vector n) (U : Vector ρ × Vector n → Vector m)
    (hA : ∀ r ∈ I, Differentiable ℝ (fun z : Vector n × Vector m => e (c r) • z))
    (hχ : ∀ t ∈ I, ∀ x, DifferentiableAt ℝ χ (c t, x))
    (hU : ∀ t ∈ I, ∀ x, DifferentiableAt ℝ U (c t, x))
    (hχ₀ : ∀ x, χ (0, x) = x)
    (hgraph : ∀ t ∈ I, ∀ x, e (c t) • (x, U (0, x)) =
      (χ (c t, x), U (c t, χ (c t, x))))
    (hsurj : ∀ t ∈ I, Function.Surjective (fun x => χ (c t, x))) :
    d ∈ LinearMap.ker (parameterFieldRateMap U) ↔ ∀ t ∈ I, ∀ x,
      e (c t) • (x, U (0, x)) = (χ (c t, x), U (0, χ (c t, x))) := by
  let P (p : ℝ × Vector n) := (c p.1, p.2)
  have hP (t : ℝ) (ht : t ∈ I) (x : Vector n) : DifferentiableAt ℝ P (t, x) :=
    ((hc t ht).comp (t, x) differentiableAt_fst).prodMk differentiableAt_snd
  have hU₀ (x : Vector n) : DifferentiableAt ℝ U (0, x) := by
    simpa only [hc₀] using hU 0 h0 x
  have hr (x : Vector n) : HasDerivAt (fun t : ℝ => U (c t, x))
      (parameterFieldRateMap U d x) 0 := by
    have hh := (hU₀ x).hasFDerivAt.comp_hasDerivAt_of_eq 0
      (hcd.prodMk (hasDerivAt_const (0 : ℝ) x)) (by rw [hc₀])
    exact hh
  constructor
  · intro hd
    have hd' := LinearMap.mem_ker.mp hd
    have hz (x : Vector n) : fderiv ℝ (U ∘ P) (0, x) (1, 0) = 0 := by
      have hh := ((hU 0 h0 x).comp (0, x) (hP 0 h0 x)).hasFDerivAt.comp_hasDerivAt 0
        ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) x))
      exact (hh.unique (hr x)).trans (congrFun hd' x)
    have h := transformedField_eq_base_of_zero_rate_groupCurve (fun t => e (c t))
      I hI hIc h0 hg (χ ∘ P) (U ∘ P) hA (fun t ht x => (hχ t ht x).comp (t, x) (hP t ht x))
      (fun t ht x => (hU t ht x).comp (t, x) (hP t ht x))
      (fun x => by simpa only [Function.comp_apply, P, hc₀] using hχ₀ x)
      (fun t ht x => by simpa only [Function.comp_apply, P, hc₀] using hgraph t ht x)
      hsurj hz
    intro t ht x
    have he : U (c t, χ (c t, x)) = U (0, χ (c t, x)) := by
      simpa only [Function.comp_apply, P, hc₀] using h t ht (χ (c t, x))
    rw [hgraph t ht x, he]
  · intro hf
    apply LinearMap.mem_ker.mpr
    funext y
    have he : ∀ᶠ t : ℝ in 𝓝 0, U (c t, y) = U (0, y) := by
      filter_upwards [hI.mem_nhds h0] with t ht
      obtain ⟨x, hx⟩ := hsurj t ht y
      have hh := congrArg Prod.snd ((hgraph t ht x).symm.trans (hf t ht x))
      simpa only [hx] using hh
    have hd := (hasDerivAt_const (0 : ℝ) (U (0, y))).congr_of_eventuallyEq he
    exact (hr y).unique hd

/-- In a smooth identity chart the parameter-rate kernel consists exactly
of directions that generate a local subgroup preserving the chosen graph.
Existence of the subgroup is obtained from chart multiplication, via ODE
existence and uniqueness. -/
theorem parameterFieldRate_mem_ker_iff_groupChart_fixes_graph {G : Type*} [Group G]
    [TopologicalSpace G] [ContinuousMul G] [MulAction G (Vector n × Vector m)]
    {ρ : ℕ} (e : OpenPartialHomeomorph (Vector ρ) G) (S : Set (Vector ρ))
    (hS : IsOpen S) (h0 : (0 : Vector ρ) ∈ S) (hsource : S ⊆ e.source) (he : e 0 = 1)
    (hprod : ∀ a ∈ S, ∀ b ∈ S, e a * e b ∈ e.target)
    (hmul : ∀ a ∈ S, ∀ b ∈ S, ContDiffAt ℝ 2
      (fun p : Vector ρ × Vector ρ => e.symm (e p.1 * e p.2)) (a, b))
    (χ : Vector ρ × Vector n → Vector n) (U : Vector ρ × Vector n → Vector m)
    (hA : ∀ p ∈ S, Differentiable ℝ (fun z : Vector n × Vector m => e p • z))
    (hχ : ∀ p ∈ S, ∀ x, DifferentiableAt ℝ χ (p, x))
    (hU : ∀ p ∈ S, ∀ x, DifferentiableAt ℝ U (p, x))
    (hχ₀ : ∀ x, χ (0, x) = x)
    (hgraph : ∀ p ∈ S, ∀ x, e p • (x, U (0, x)) = (χ (p, x), U (p, χ (p, x))))
    (hsurj : ∀ p ∈ S, Function.Surjective (fun x => χ (p, x)))
    (d : Vector ρ) :
    d ∈ LinearMap.ker (parameterFieldRateMap U) ↔
      ∃ (c : ℝ → Vector ρ) (ε : ℝ), 0 < ε ∧ c 0 = 0 ∧ HasDerivAt c d 0 ∧
        (∀ t ∈ Ioo (-ε) ε, c t ∈ S ∧ DifferentiableAt ℝ c t) ∧
        (∀ r ∈ Ioo (-ε) ε, ∀ᶠ s : ℝ in 𝓝 0, e (c (r + s)) = e (c r) * e (c s)) ∧
        ∀ t ∈ Ioo (-ε) ε, ∀ x,
          e (c t) • (x, U (0, x)) = (χ (c t, x), U (0, χ (c t, x))) := by
  have hcurve (c : ℝ → Vector ρ) (ε : ℝ) (hε : 0 < ε) (hc₀ : c 0 = 0)
      (hcd : HasDerivAt c d 0)
      (hc : ∀ t ∈ Ioo (-ε) ε, c t ∈ S ∧ DifferentiableAt ℝ c t)
      (hg : ∀ r ∈ Ioo (-ε) ε, ∀ᶠ s : ℝ in 𝓝 0, e (c (r + s)) = e (c r) * e (c s)) :
      d ∈ LinearMap.ker (parameterFieldRateMap U) ↔
        ∀ t ∈ Ioo (-ε) ε, ∀ x,
          e (c t) • (x, U (0, x)) = (χ (c t, x), U (0, χ (c t, x))) :=
    parameterFieldRate_mem_ker_iff_groupCurve_fixes_graph e c d _ isOpen_Ioo
      (convex_Ioo _ _).isPreconnected ⟨neg_lt_zero.mpr hε, hε⟩ hc₀
      (fun t ht => (hc t ht).2) hcd hg χ U
      (fun t ht => hA _ (hc t ht).1) (fun t ht => hχ _ (hc t ht).1)
      (fun t ht => hU _ (hc t ht).1) hχ₀
      (fun t ht => hgraph _ (hc t ht).1) (fun t ht => hsurj _ (hc t ht).1)
  constructor
  · intro hd
    obtain ⟨c, ε, hε, hc₀, hcd, hc, hg⟩ :=
      exists_localOneParameter_of_groupChart e S hS h0 hsource he hprod hmul d
    exact ⟨c, ε, hε, hc₀, hcd, hc, hg, (hcurve c ε hε hc₀ hcd hc hg).mp hd⟩
  · rintro ⟨c, ε, hε, hc₀, hcd, hc, hg, hf⟩
    exact (hcurve c ε hε hc₀ hcd hc hg).mpr hf

/-- A chart derivative is in the kernel exactly when the local subgroup
preserves the base graph as a germ at each point. No common time neighborhood
over the graph, or surjectivity of a coordinate slice, is needed. -/
theorem parameterFieldRate_mem_ker_iff_groupCurve_fixes_graph_germ
    {G : Type*} [Group G] [MulAction G (Vector n × Vector m)] {ρ : ℕ}
    (e : Vector ρ → G) (he : e 0 = 1)
    (u : Vector n → Vector m) (hu : ContDiff ℝ 2 u)
    (U : Vector ρ × Vector n → Vector m)
    (hU₀ : ∀ x, U (0, x) = u x)
    (hU : ∀ x, DifferentiableAt ℝ U (0, x))
    (hA : ∀ z, ContDiffAt ℝ 2
      (fun p : Vector ρ × (Vector n × Vector m) => e p.1 • p.2) (0, z))
    (hgraph : ∀ x, ∀ᶠ p : Vector ρ × Vector n in 𝓝 (0, x),
      (e p.1 • (p.2, u p.2)).2 = U (p.1, (e p.1 • (p.2, u p.2)).1))
    (c : ℝ → Vector ρ) (d : Vector ρ) (hc₀ : c 0 = 0) (hcd : HasDerivAt c d 0)
    (hlaw : ∀ᶠ r : ℝ in 𝓝 0, ∀ᶠ s : ℝ in 𝓝 0, e (c (r + s)) = e (c s) * e (c r)) :
    d ∈ LinearMap.ker (parameterFieldRateMap U) ↔ ∀ x : Vector n,
      ∀ᶠ t : ℝ in 𝓝 0, (e (c t) • (x, u x)).2 = u (e (c t) • (x, u x)).1 := by
  let A (p : Vector ρ × (Vector n × Vector m)) := e p.1 • p.2
  let X (z : Vector n × Vector m) := fderiv ℝ A (0, z) (d, 0)
  let B (t : ℝ) (z : Vector n × Vector m) := e (c t) • z
  have hX : ContDiff ℝ 1 X := by
    apply contDiff_iff_contDiffAt.mpr
    intro z
    exact (((hA z).fderiv_right (m := 1) (by norm_num)).comp z
      (contDiffAt_const.prodMk contDiffAt_id)).clm_apply contDiffAt_const
  have hB₀ (z : Vector n × Vector m) : B 0 z = z := by simp [B, hc₀, he]
  have hB (z : Vector n × Vector m) : HasDerivAt (fun t => B t z) (X z) 0 :=
    ((hA z).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq
      0 (hcd.prodMk (hasDerivAt_const (0 : ℝ) z)) (by rw [hc₀])
  have hgroup : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ z : Vector n × Vector m,
      ∀ᶠ s in 𝓝 (0 : ℝ), B (r + s) z = B s (B r z) := by
    filter_upwards [hlaw] with r hr
    intro z
    filter_upwards [hr] with s hs
    change e (c (r + s)) • z = e (c s) • (e (c r) • z)
    rw [hs, mul_smul]
  have hres (x : Vector n) :
      HasDerivAt (fun t => (B t (x, u x)).2 - u (B t (x, u x)).1)
        (parameterFieldRateMap U d x) 0 := by
    let z := (x, u x)
    let ξ := (X z).1
    have hx : HasDerivAt (fun t => (B t z).1) ξ 0 :=
      (ContinuousLinearMap.fst ℝ (Vector n) (Vector m)).hasFDerivAt.comp_hasDerivAt 0 (hB z)
    have hpath : HasDerivAt (fun t => (c t, (B t z).1)) (d, ξ) 0 :=
      hcd.prodMk hx
    have h1 : HasDerivAt (fun t => U (c t, (B t z).1))
        (fderiv ℝ U (0, x) (d, ξ)) 0 :=
      (hU x).hasFDerivAt.comp_hasDerivAt_of_eq 0 hpath (by rw [hc₀, hB₀])
    have h2 : HasDerivAt (fun t => u (B t z).1) (fderiv ℝ U (0, x) (0, ξ)) 0 := by
      have hh : HasDerivAt (fun t => U (0, (B t z).1))
          (fderiv ℝ U (0, x) (0, ξ)) 0 :=
        (hU x).hasFDerivAt.comp_hasDerivAt_of_eq 0
          ((hasDerivAt_const (0 : ℝ) (0 : Vector ρ)).prodMk hx) (by rw [hB₀])
      simpa only [hU₀] using hh
    have hh : HasDerivAt (fun t => U (c t, (B t z).1) - u (B t z).1)
        (fderiv ℝ U (0, x) (d, ξ) - fderiv ℝ U (0, x) (0, ξ)) 0 := h1.sub h2
    have hd : fderiv ℝ U (0, x) (d, ξ) - fderiv ℝ U (0, x) (0, ξ) =
        parameterFieldRateMap U d x := by
      change _ = fderiv ℝ U (0, x) (d, 0)
      rw [← map_sub]
      congr 1
      simp
    apply (hh.congr_deriv hd).congr_of_eventuallyEq
    have hp : ContinuousAt (fun t : ℝ => (c t, x)) 0 :=
      hcd.continuousAt.prodMk continuousAt_const
    have ht : Tendsto (fun t : ℝ => (c t, x)) (𝓝 0) (𝓝 (0, x)) := by
      change Tendsto (fun t : ℝ => (c t, x)) (𝓝 0) (𝓝 (c 0, x)) at hp
      rwa [hc₀] at hp
    have hh' : ∀ᶠ t : ℝ in 𝓝 0, (B t z).2 = U (c t, (B t z).1) := ht (hgraph x)
    filter_upwards [hh'] with t ht'
    change (B t z).2 - u (B t z).1 = _
    rw [ht']
  constructor
  · intro hd x
    have ht (y : Vector n) : (X (y, u y)).2 =
        fderiv ℝ u y (X (y, u y)).1 := by
      let z := (y, u y)
      have hfst : HasDerivAt (fun t => (B t z).1) (X z).1 0 :=
        (ContinuousLinearMap.fst ℝ (Vector n) (Vector m)).hasFDerivAt.comp_hasDerivAt 0 (hB z)
      have hsnd : HasDerivAt (fun t => (B t z).2) (X z).2 0 :=
        (ContinuousLinearMap.snd ℝ (Vector n) (Vector m)).hasFDerivAt.comp_hasDerivAt 0 (hB z)
      have hdu := ((hu.differentiable (by simp)) y).hasFDerivAt.comp_hasDerivAt_of_eq 0
        hfst (by rw [hB₀])
      have hh := (hsnd.sub hdu).unique (hres y)
      have hzero : parameterFieldRateMap U d y = 0 := congrFun (LinearMap.mem_ker.mp hd) y
      exact sub_eq_zero.mp (hh.trans hzero)
    exact eventually_mem_graph_of_tangent_localAction u B X x hu hX hB₀ hB hgroup ht
  · intro hg
    apply LinearMap.mem_ker.mpr
    funext x
    have hh : ∀ᶠ t : ℝ in 𝓝 0, (B t (x, u x)).2 - u (B t (x, u x)).1 = 0 :=
      (hg x).mono fun _ ht => sub_eq_zero.mpr ht
    exact (hres x).unique ((hasDerivAt_const (0 : ℝ) (0 : Vector m)).congr_of_eventuallyEq hh)

/-- A chart direction admits a local one-parameter subgroup preserving the
base graph near each point. -/
def GraphPreservingDirection {G : Type*} [Group G]
    [MulAction G (Vector n × Vector m)] {ρ : ℕ}
    (e : Vector ρ → G) (u : Vector n → Vector m) (d : Vector ρ) : Prop :=
  ∃ c : ℝ → Vector ρ, c 0 = 0 ∧ HasDerivAt c d 0 ∧
    (∀ᶠ r : ℝ in 𝓝 0, ∀ᶠ s : ℝ in 𝓝 0, e (c (r + s)) = e (c s) * e (c r)) ∧
    ∀ x : Vector n, ∀ᶠ t : ℝ in 𝓝 0,
      (e (c t) • (x, u x)).2 = u (e (c t) • (x, u x)).1

/-- If each field has the pointwise graph-kernel characterization, a direction
is trivial across the family exactly when it preserves every field graph. -/
theorem mem_ker_familyParameterFieldRateMap_iff_preserves_graphs
    {G : Type*} [Group G] [MulAction G (Vector n × Vector m)] {κ : Type*} {ρ : ℕ}
    (e : Vector ρ → G) (u : κ → Vector n → Vector m)
    (U : κ → Vector ρ × Vector n → Vector m)
    (h : ∀ k d, d ∈ LinearMap.ker (parameterFieldRateMap (U k)) ↔
      GraphPreservingDirection e (u k) d) (d : Vector ρ) :
    d ∈ LinearMap.ker (familyParameterFieldRateMap U) ↔
      ∀ k, GraphPreservingDirection e (u k) d :=
  (mem_ker_familyParameterFieldRateMap U d).trans (forall_congr' fun k => h k d)

/-- Construct a local subgroup in each direction and identify the rate
kernel with the directions whose subgroup preserves the graph pointwise
near the identity. -/
theorem parameterFieldRate_mem_ker_iff_groupChart_fixes_graph_germ
    {G : Type*} [Group G] [TopologicalSpace G] [ContinuousMul G]
    [MulAction G (Vector n × Vector m)] {ρ : ℕ}
    (e : OpenPartialHomeomorph (Vector ρ) G) (S : Set (Vector ρ))
    (hS : IsOpen S) (h0 : (0 : Vector ρ) ∈ S) (hsource : S ⊆ e.source) (he : e 0 = 1)
    (hprod : ∀ a ∈ S, ∀ b ∈ S, e a * e b ∈ e.target)
    (hmul : ∀ a ∈ S, ∀ b ∈ S, ContDiffAt ℝ 2
      (fun p : Vector ρ × Vector ρ => e.symm (e p.1 * e p.2)) (a, b))
    (u : Vector n → Vector m) (hu : ContDiff ℝ 2 u)
    (U : Vector ρ × Vector n → Vector m)
    (hU₀ : ∀ x, U (0, x) = u x) (hU : ∀ x, DifferentiableAt ℝ U (0, x))
    (hA : ∀ z, ContDiffAt ℝ 2
      (fun p : Vector ρ × (Vector n × Vector m) => e p.1 • p.2) (0, z))
    (hgraph : ∀ x, ∀ᶠ p : Vector ρ × Vector n in 𝓝 (0, x),
      (e p.1 • (p.2, u p.2)).2 = U (p.1, (e p.1 • (p.2, u p.2)).1))
    (d : Vector ρ) :
    d ∈ LinearMap.ker (parameterFieldRateMap U) ↔ GraphPreservingDirection e u d := by
  constructor
  · intro hd
    obtain ⟨c, ε, hε, hc₀, hcd, _, hlocal⟩ :=
      exists_localOneParameter_leftIncrement_of_groupChart e S hS h0 hsource he hprod hmul d
    have hε₀ : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨neg_lt_zero.mpr hε, hε⟩
    have hn : ∀ᶠ r : ℝ in 𝓝 0, r ∈ Ioo (-ε) ε := isOpen_Ioo.mem_nhds hε₀
    have hlaw := hn.mono hlocal
    exact ⟨c, hc₀, hcd, hlaw,
      (parameterFieldRate_mem_ker_iff_groupCurve_fixes_graph_germ
        e he u hu U hU₀ hU hA hgraph c d hc₀ hcd hlaw).mp hd⟩
  · rintro ⟨c, hc₀, hcd, hlaw, hf⟩
    exact (parameterFieldRate_mem_ker_iff_groupCurve_fixes_graph_germ
      e he u hu U hU₀ hU hA hgraph c d hc₀ hcd hlaw).mpr hf

/-- Construct the transformed field from the orbit of the base graph in
identity coordinates. Smoothness is needed only along the identity slice. -/
theorem exists_transformedField_of_groupChart {G : Type*} [Group G]
    [TopologicalSpace G] [MulAction G (Vector n × Vector m)] {ρ : ℕ}
    (e : OpenPartialHomeomorph (Vector ρ) G) (he : e 0 = 1)
    (u : Vector n → Vector m)
    (hA : ∀ x, ContDiffAt ℝ ∞ (fun p : Vector ρ × Vector n =>
      e p.1 • (p.2, u p.2)) (0, x)) :
    ∃ U : Vector ρ × Vector n → Vector m,
      (∀ x, U (0, x) = u x) ∧
      ∀ x, ContDiffAt ℝ ∞ U (0, x) ∧
        ∀ᶠ p : Vector ρ × Vector n in 𝓝 (0, x),
          e p.1 • (p.2, u p.2) =
            ((e p.1 • (p.2, u p.2)).1, U (p.1, (e p.1 • (p.2, u p.2)).1)) := by
  let X (p : Vector ρ × Vector n) := (e p.1 • (p.2, u p.2)).1
  let V (p : Vector ρ × Vector n) := (e p.1 • (p.2, u p.2)).2
  have hX₀ (x : Vector n) : X (0, x) = x := by simp [X, he]
  obtain ⟨U, hU⟩ := exists_transformedField_along_zero_of_localSmoothness X V hX₀
    (fun x => contDiffAt_fst.comp (0, x) (hA x))
    (fun x => contDiffAt_snd.comp (0, x) (hA x))
  refine ⟨U, ?_, fun x => ⟨(hU x).1, ?_⟩⟩
  · intro x
    have hx : U (0, X (0, x)) = V (0, x) := mem_of_mem_nhds (hU x).2
    simpa only [hX₀, V, he, one_smul] using hx
  · filter_upwards [(hU x).2] with p hp
    exact Prod.ext rfl hp.symm

/-- Construct the field and the full basis of Noether multipliers and
currents directly from the orbit of the base graph in an identity chart. -/
theorem exists_basis_of_higherOrder_conservation_of_graph_orbit_germ {G : Type*}
    [Group G] [TopologicalSpace G] [MulAction G (Vector n × Vector m)]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {ρ : ℕ}
    (e : OpenPartialHomeomorph (Vector ρ) G) (he : e 0 = 1)
    (u : Vector n → Vector m)
    (L : Vector n × (ι → ℝ) → ℝ) (owner : ι → Fin m) (dirs : ι → List (Fin n))
    (hA : ∀ x, ContDiffAt ℝ ∞ (fun p : Vector ρ × Vector n =>
      e p.1 • (p.2, u p.2)) (0, x))
    (hL : ContDiff ℝ ∞ L) :
    let χ (p : Vector ρ × Vector n) := (e p.1 • (p.2, u p.2)).1
    ∃ U : Vector ρ × Vector n → Vector m,
      (∀ x, U (0, x) = u x) ∧
      (∀ x, ContDiffAt ℝ ∞ U (0, x) ∧
        ∀ᶠ p : Vector ρ × Vector n in 𝓝 (0, x),
          e p.1 • (p.2, u p.2) = (χ p, U (p.1, χ p))) ∧
    let Z (p : Vector ρ × Vector n) (i : ι) :=
      iteratedPartial (dirs i) (fun y => U (p.1, y) (owner i)) p.2
    let W (p : Vector ρ × Vector n) := L (p.2, Z p)
    let A (i : ι) (x : Vector n) := fderiv ℝ L (x, Z (0, x)) (0, Pi.single i 1)
    let E (a : Fin m) (x : Vector n) :=
      ∑ i ∈ Finset.univ.filter (fun i => owner i = a), formalAdjointPartial (dirs i) (A i) x
    (∀ c r, ∀ᶠ ε : Vector ρ in 𝓝 0,
      (∫ y in (fun x => χ (ε, x)) '' Metric.closedBall c r, W (ε, y)) =
        ∫ y in (fun x => χ (0, x)) '' Metric.closedBall c r, W (0, y)) →
    let T := parameterFieldRateMap U
    let N := ρ - Module.finrank ℝ (LinearMap.ker T)
    ∃ (b : Module.Basis (Fin N) ℝ (LinearMap.range T))
      (d : Fin N → Vector ρ),
      (∀ i, T (d i) = (b i : Vector n → Vector m)) ∧
      ∀ i : Fin N,
        let J (x : Vector n) (j : Fin n) :=
          (∑ k, partialBoundaryCurrent (dirs k) (A k)
            (fun y => (b i : Vector n → Vector m) y (owner k)) x j) +
            W (0, x) * fderiv ℝ χ (0, x) (d i, 0) j
        ∀ x, (∑ a, E a x * (b i : Vector n → Vector m) x a) =
          -coordinateDivergence J x ∧
          ((∀ a, E a x = 0) → coordinateDivergence J x = 0) := by
  intro χ
  obtain ⟨U, hU₀, hU⟩ := exists_transformedField_of_groupChart e he u hA
  have hχ₀ (x : Vector n) : χ (0, x) = x := by simp [χ, he]
  have hχ (x : Vector n) : ContDiffAt ℝ ∞ χ (0, x) :=
    contDiffAt_fst.comp (0, x) (hA x)
  exact ⟨U, hU₀, hU, exists_basis_of_higherOrder_conservation_multipliers_germ
    χ U L owner dirs hχ₀ hχ (fun x => (hU x).1) hL⟩

theorem exists_basis_of_higherOrder_conservation_of_graph_orbit {G : Type*}
    [Group G] [TopologicalSpace G] [MulAction G (Vector n × Vector m)]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {ρ : ℕ}
    (e : OpenPartialHomeomorph (Vector ρ) G) (he : e 0 = 1)
    (u : Vector n → Vector m)
    (L : Vector n × (ι → ℝ) → ℝ) (owner : ι → Fin m) (dirs : ι → List (Fin n))
    (hA : ∀ x, ContDiffAt ℝ ∞ (fun p : Vector ρ × Vector n =>
      e p.1 • (p.2, u p.2)) (0, x))
    (_hχ : ContDiff ℝ ∞ (fun p : Vector ρ × Vector n => (e p.1 • (p.2, u p.2)).1))
    (hL : ContDiff ℝ ∞ L) :
    let χ (p : Vector ρ × Vector n) := (e p.1 • (p.2, u p.2)).1
    ∃ U : Vector ρ × Vector n → Vector m,
      (∀ x, U (0, x) = u x) ∧
      (∀ x, ContDiffAt ℝ ∞ U (0, x) ∧
        ∀ᶠ p : Vector ρ × Vector n in 𝓝 (0, x),
          e p.1 • (p.2, u p.2) = (χ p, U (p.1, χ p))) ∧
    let Z (p : Vector ρ × Vector n) (i : ι) :=
      iteratedPartial (dirs i) (fun y => U (p.1, y) (owner i)) p.2
    let W (p : Vector ρ × Vector n) := L (p.2, Z p)
    let A (i : ι) (x : Vector n) := fderiv ℝ L (x, Z (0, x)) (0, Pi.single i 1)
    let E (a : Fin m) (x : Vector n) :=
      ∑ i ∈ Finset.univ.filter (fun i => owner i = a), formalAdjointPartial (dirs i) (A i) x
    (∀ c r, ∀ᶠ ε : Vector ρ in 𝓝 0,
      (∫ y in (fun x => χ (ε, x)) '' Metric.closedBall c r, W (ε, y)) =
        ∫ y in (fun x => χ (0, x)) '' Metric.closedBall c r, W (0, y)) →
    let T := parameterFieldRateMap U
    let N := ρ - Module.finrank ℝ (LinearMap.ker T)
    ∃ (b : Module.Basis (Fin N) ℝ (LinearMap.range T))
      (d : Fin N → Vector ρ),
      (∀ i, T (d i) = (b i : Vector n → Vector m)) ∧
      ∀ i : Fin N,
        let J (x : Vector n) (j : Fin n) :=
          (∑ k, partialBoundaryCurrent (dirs k) (A k)
            (fun y => (b i : Vector n → Vector m) y (owner k)) x j) +
            W (0, x) * fderiv ℝ χ (0, x) (d i, 0) j
        ∀ x, (∑ a, E a x * (b i : Vector n → Vector m) x a) =
          -coordinateDivergence J x ∧
          ((∀ a, E a x = 0) → coordinateDivergence J x = 0) :=
  exists_basis_of_higherOrder_conservation_of_graph_orbit_germ e he u L owner dirs hA hL

/-- The forward Noether theorem in a smooth group chart, with the kernel identified by pointwise local graph preservation. -/
theorem exists_basis_of_higherOrder_conservation_mod_graphPreserving_germ {G : Type*}
    [Group G] [TopologicalSpace G] [ContinuousMul G] [MulAction G (Vector n × Vector m)]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {ρ : ℕ}
    (e : OpenPartialHomeomorph (Vector ρ) G) (S : Set (Vector ρ))
    (hS : IsOpen S) (h0 : (0 : Vector ρ) ∈ S) (hsource : S ⊆ e.source) (he : e 0 = 1)
    (hprod : ∀ a ∈ S, ∀ b ∈ S, e a * e b ∈ e.target)
    (hmul : ∀ a ∈ S, ∀ b ∈ S, ContDiffAt ℝ 2
      (fun p : Vector ρ × Vector ρ => e.symm (e p.1 * e p.2)) (a, b))
    (u : Vector n → Vector m)
    (L : Vector n × (ι → ℝ) → ℝ) (owner : ι → Fin m) (dirs : ι → List (Fin n))
    (hu : ContDiff ℝ ∞ u)
    (hA : ∀ z, ContDiffAt ℝ ∞
      (fun p : Vector ρ × (Vector n × Vector m) => e p.1 • p.2) (0, z))
    (hL : ContDiff ℝ ∞ L) :
    let χ (p : Vector ρ × Vector n) := (e p.1 • (p.2, u p.2)).1
    ∃ U : Vector ρ × Vector n → Vector m,
      (∀ x, U (0, x) = u x) ∧
      (∀ d, d ∈ LinearMap.ker (parameterFieldRateMap U) ↔ GraphPreservingDirection e u d) ∧
      (∀ x, ContDiffAt ℝ ∞ U (0, x) ∧
        ∀ᶠ p : Vector ρ × Vector n in 𝓝 (0, x),
          e p.1 • (p.2, u p.2) = (χ p, U (p.1, χ p))) ∧
    let Z (p : Vector ρ × Vector n) (i : ι) :=
      iteratedPartial (dirs i) (fun y => U (p.1, y) (owner i)) p.2
    let W (p : Vector ρ × Vector n) := L (p.2, Z p)
    let A (i : ι) (x : Vector n) := fderiv ℝ L (x, Z (0, x)) (0, Pi.single i 1)
    let E (a : Fin m) (x : Vector n) :=
      ∑ i ∈ Finset.univ.filter (fun i => owner i = a), formalAdjointPartial (dirs i) (A i) x
    (∀ c r, ∀ᶠ ε : Vector ρ in 𝓝 0,
      (∫ y in (fun x => χ (ε, x)) '' Metric.closedBall c r, W (ε, y)) =
        ∫ y in (fun x => χ (0, x)) '' Metric.closedBall c r, W (0, y)) →
    let T := parameterFieldRateMap U
    let N := ρ - Module.finrank ℝ (LinearMap.ker T)
    ∃ (b : Module.Basis (Fin N) ℝ (LinearMap.range T))
      (d : Fin N → Vector ρ),
      (∀ i, T (d i) = (b i : Vector n → Vector m)) ∧
      ∀ i : Fin N,
        let J (x : Vector n) (j : Fin n) :=
          (∑ k, partialBoundaryCurrent (dirs k) (A k)
            (fun y => (b i : Vector n → Vector m) y (owner k)) x j) +
            W (0, x) * fderiv ℝ χ (0, x) (d i, 0) j
        ∀ x, (∑ a, E a x * (b i : Vector n → Vector m) x a) =
          -coordinateDivergence J x ∧
          ((∀ a, E a x = 0) → coordinateDivergence J x = 0) := by
  intro χ
  have hgraphSmooth (x : Vector n) : ContDiffAt ℝ ∞
      (fun p : Vector ρ × Vector n => e p.1 • (p.2, u p.2)) (0, x) :=
    (hA (x, u x)).comp (0, x)
      (contDiffAt_fst.prodMk (contDiffAt_snd.prodMk (hu.contDiffAt.comp (0, x) contDiffAt_snd)))
  obtain ⟨U, hU₀, hU, hcurrents⟩ :=
    exists_basis_of_higherOrder_conservation_of_graph_orbit_germ e he u L owner dirs
      hgraphSmooth hL
  refine ⟨U, hU₀, fun d => ?_, hU, hcurrents⟩
  apply parameterFieldRate_mem_ker_iff_groupChart_fixes_graph_germ
    e S hS h0 hsource he hprod hmul u (hu.of_le (by simp)) U hU₀
    (fun x => ((hU x).1).differentiableAt (by simp))
    (fun z => (hA z).of_le (by simp)) _ d
  intro x
  filter_upwards [(hU x).2] with p hp
  exact congrArg Prod.snd hp

theorem exists_basis_of_higherOrder_conservation_mod_graphPreserving {G : Type*}
    [Group G] [TopologicalSpace G] [ContinuousMul G] [MulAction G (Vector n × Vector m)]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {ρ : ℕ}
    (e : OpenPartialHomeomorph (Vector ρ) G) (S : Set (Vector ρ))
    (hS : IsOpen S) (h0 : (0 : Vector ρ) ∈ S) (hsource : S ⊆ e.source) (he : e 0 = 1)
    (hprod : ∀ a ∈ S, ∀ b ∈ S, e a * e b ∈ e.target)
    (hmul : ∀ a ∈ S, ∀ b ∈ S, ContDiffAt ℝ 2
      (fun p : Vector ρ × Vector ρ => e.symm (e p.1 * e p.2)) (a, b))
    (u : Vector n → Vector m)
    (L : Vector n × (ι → ℝ) → ℝ) (owner : ι → Fin m) (dirs : ι → List (Fin n))
    (hu : ContDiff ℝ ∞ u)
    (hA : ∀ z, ContDiffAt ℝ ∞
      (fun p : Vector ρ × (Vector n × Vector m) => e p.1 • p.2) (0, z))
    (_hχ : ContDiff ℝ ∞ (fun p : Vector ρ × Vector n => (e p.1 • (p.2, u p.2)).1))
    (hL : ContDiff ℝ ∞ L) :
    let χ (p : Vector ρ × Vector n) := (e p.1 • (p.2, u p.2)).1
    ∃ U : Vector ρ × Vector n → Vector m,
      (∀ x, U (0, x) = u x) ∧
      (∀ d, d ∈ LinearMap.ker (parameterFieldRateMap U) ↔ GraphPreservingDirection e u d) ∧
      (∀ x, ContDiffAt ℝ ∞ U (0, x) ∧
        ∀ᶠ p : Vector ρ × Vector n in 𝓝 (0, x),
          e p.1 • (p.2, u p.2) = (χ p, U (p.1, χ p))) ∧
    let Z (p : Vector ρ × Vector n) (i : ι) :=
      iteratedPartial (dirs i) (fun y => U (p.1, y) (owner i)) p.2
    let W (p : Vector ρ × Vector n) := L (p.2, Z p)
    let A (i : ι) (x : Vector n) := fderiv ℝ L (x, Z (0, x)) (0, Pi.single i 1)
    let E (a : Fin m) (x : Vector n) :=
      ∑ i ∈ Finset.univ.filter (fun i => owner i = a), formalAdjointPartial (dirs i) (A i) x
    (∀ c r, ∀ᶠ ε : Vector ρ in 𝓝 0,
      (∫ y in (fun x => χ (ε, x)) '' Metric.closedBall c r, W (ε, y)) =
        ∫ y in (fun x => χ (0, x)) '' Metric.closedBall c r, W (0, y)) →
    let T := parameterFieldRateMap U
    let N := ρ - Module.finrank ℝ (LinearMap.ker T)
    ∃ (b : Module.Basis (Fin N) ℝ (LinearMap.range T))
      (d : Fin N → Vector ρ),
      (∀ i, T (d i) = (b i : Vector n → Vector m)) ∧
      ∀ i : Fin N,
        let J (x : Vector n) (j : Fin n) :=
          (∑ k, partialBoundaryCurrent (dirs k) (A k)
            (fun y => (b i : Vector n → Vector m) y (owner k)) x j) +
            W (0, x) * fderiv ℝ χ (0, x) (d i, 0) j
        ∀ x, (∑ a, E a x * (b i : Vector n → Vector m) x a) =
          -coordinateDivergence J x ∧
          ((∀ a, E a x = 0) → coordinateDivergence J x = 0) :=
  exists_basis_of_higherOrder_conservation_mod_graphPreserving_germ e S hS h0 hsource he
    hprod hmul u L owner dirs hu hA hL

/-- Forward Noether identities for a family of base fields acted on in a
smooth identity chart. The shared multiplier basis removes exactly the
directions preserving every member's graph locally. -/
theorem exists_family_noether_currents_of_graph_orbits {G κ ι : Type*}
    [Group G] [TopologicalSpace G] [ContinuousMul G]
    [MulAction G (Vector n × Vector m)] [Fintype ι] [DecidableEq ι] {ρ : ℕ}
    (e : OpenPartialHomeomorph (Vector ρ) G) (S : Set (Vector ρ))
    (hS : IsOpen S) (h0 : (0 : Vector ρ) ∈ S) (hsource : S ⊆ e.source) (he : e 0 = 1)
    (hprod : ∀ a ∈ S, ∀ b ∈ S, e a * e b ∈ e.target)
    (hmul : ∀ a ∈ S, ∀ b ∈ S, ContDiffAt ℝ 2
      (fun p : Vector ρ × Vector ρ => e.symm (e p.1 * e p.2)) (a, b))
    (u : κ → Vector n → Vector m)
    (L : Vector n × (ι → ℝ) → ℝ) (owner : ι → Fin m) (dirs : ι → List (Fin n))
    (hu : ∀ k, ContDiff ℝ ∞ (u k))
    (hA : ∀ z, ContDiffAt ℝ ∞
      (fun p : Vector ρ × (Vector n × Vector m) => e p.1 • p.2) (0, z))
    (hL : ContDiff ℝ ∞ L) :
    let χ (k : κ) (p : Vector ρ × Vector n) := (e p.1 • (p.2, u k p.2)).1
    ∃ U : κ → Vector ρ × Vector n → Vector m,
      (∀ k x, U k (0, x) = u k x) ∧
      (∀ k x, ContDiffAt ℝ ∞ (U k) (0, x) ∧
        ∀ᶠ p : Vector ρ × Vector n in 𝓝 (0, x),
          e p.1 • (p.2, u k p.2) = (χ k p, U k (p.1, χ k p))) ∧
      (∀ d, d ∈ LinearMap.ker (familyParameterFieldRateMap U) ↔
        ∀ k, GraphPreservingDirection e (u k) d) ∧
      let Z (k : κ) (p : Vector ρ × Vector n) (i : ι) :=
        iteratedPartial (dirs i) (fun y => U k (p.1, y) (owner i)) p.2
      let W (k : κ) (p : Vector ρ × Vector n) := L (p.2, Z k p)
      let A (k : κ) (i : ι) (x : Vector n) := fderiv ℝ L (x, Z k (0, x)) (0, Pi.single i 1)
      let E (k : κ) (a : Fin m) (x : Vector n) :=
        ∑ i ∈ Finset.univ.filter (fun i => owner i = a), formalAdjointPartial (dirs i) (A k i) x
      (∀ k c r, ∀ᶠ ε : Vector ρ in 𝓝 0,
        (∫ y in (fun x => χ k (ε, x)) '' Metric.closedBall c r, W k (ε, y)) =
          ∫ y in (fun x => χ k (0, x)) '' Metric.closedBall c r, W k (0, y)) →
      let T := familyParameterFieldRateMap U
      let N := ρ - Module.finrank ℝ (LinearMap.ker T)
      ∃ (b : Module.Basis (Fin N) ℝ (LinearMap.range T))
        (d : Fin N → Vector ρ),
        (∀ i, T (d i) = (b i : κ → Vector n → Vector m)) ∧
        ∀ (i : Fin N) (k : κ),
          let J (x : Vector n) (j : Fin n) :=
            (∑ l, partialBoundaryCurrent (dirs l) (A k l)
              (fun y => (b i : κ → Vector n → Vector m) k y (owner l)) x j) +
              W k (0, x) * fderiv ℝ (χ k) (0, x) (d i, 0) j
          ∀ x, (∑ a, E k a x * (b i : κ → Vector n → Vector m) k x a) =
            -coordinateDivergence J x ∧
            ((∀ a, E k a x = 0) → coordinateDivergence J x = 0) := by
  classical
  intro χ
  have hgraphSmooth (k : κ) (x : Vector n) :
      ContDiffAt ℝ ∞ (fun p : Vector ρ × Vector n => e p.1 • (p.2, u k p.2)) (0, x) :=
    (hA (x, u k x)).comp (0, x)
      (contDiffAt_fst.prodMk (contDiffAt_snd.prodMk
        ((hu k).contDiffAt.comp (0, x) contDiffAt_snd)))
  have hf (k : κ) := exists_transformedField_of_groupChart e he (u k) (hgraphSmooth k)
  choose U hU₀ hU using hf
  have hχ₀ (k : κ) (x : Vector n) : χ k (0, x) = x := by simp [χ, he]
  have hχ (k : κ) (x : Vector n) : ContDiffAt ℝ ∞ (χ k) (0, x) :=
    contDiffAt_fst.comp (0, x) (hgraphSmooth k x)
  refine ⟨U, hU₀, hU, ?_, exists_family_basis_of_higherOrder_conservation_multipliers
    χ U L owner dirs hχ₀ hχ (fun k x => (hU k x).1) hL⟩
  intro d
  apply mem_ker_familyParameterFieldRateMap_iff_preserves_graphs e u U _ d
  intro k a
  apply parameterFieldRate_mem_ker_iff_groupChart_fixes_graph_germ
    e S hS h0 hsource he hprod hmul (u k) ((hu k).of_le (by simp))
    (U k) (hU₀ k) (fun x => ((hU k x).1).differentiableAt (by simp))
    (fun z => (hA z).of_le (by simp)) _ a
  intro x
  filter_upwards [(hU k x).2] with p hp
  exact congrArg Prod.snd hp

/-- The finite-parameter Noether identities in an identity chart of an
arbitrary acting group. The chart supplies the Cartesian tangent coordinates;
invariance is stated intrinsically in a neighborhood of the group identity. -/
theorem exists_basis_of_higherOrder_conservation_in_group_chart {G : Type*}
    [Group G] [TopologicalSpace G] [MulAction G (Vector n × Vector m)]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {ρ : ℕ}
    (e : OpenPartialHomeomorph (Vector ρ) G) (he : (0 : Vector ρ) ∈ e.source)
    (he₁ : e 0 = 1) (F : G → Vector n → Vector m)
    (L : Vector n × (ι → ℝ) → ℝ) (owner : ι → Fin m) (dirs : ι → List (Fin n))
    (hχ : ContDiff ℝ ∞ (fun p : Vector ρ × Vector n =>
      (e p.1 • (p.2, F 1 p.2)).1))
    (hU : ∀ x, ContDiffAt ℝ ∞ (fun p : Vector ρ × Vector n => F (e p.1) p.2) (0, x))
    (hL : ContDiff ℝ ∞ L) :
    let χ (g : G) (x : Vector n) := (g • (x, F 1 x)).1
    let Z (g : G) (x : Vector n) (i : ι) :=
      iteratedPartial (dirs i) (fun y => F g y (owner i)) x
    let W (g : G) (x : Vector n) := L (x, Z g x)
    let A (i : ι) (x : Vector n) := fderiv ℝ L (x, Z 1 x) (0, Pi.single i 1)
    let E (a : Fin m) (x : Vector n) :=
      ∑ i ∈ Finset.univ.filter (fun i => owner i = a), formalAdjointPartial (dirs i) (A i) x
    (∀ c r, ∀ᶠ g : G in 𝓝 1,
      (∫ y in χ g '' Metric.closedBall c r, W g y) =
        ∫ y in χ 1 '' Metric.closedBall c r, W 1 y) →
    let U (p : Vector ρ × Vector n) := F (e p.1) p.2
    let X (p : Vector ρ × Vector n) := χ (e p.1) p.2
    let T := parameterFieldRateMap U
    let N := ρ - Module.finrank ℝ (LinearMap.ker T)
    ∃ (b : Module.Basis (Fin N) ℝ (LinearMap.range T))
      (d : Fin N → Vector ρ),
      (∀ i, T (d i) = (b i : Vector n → Vector m)) ∧
      ∀ i : Fin N,
        let J (x : Vector n) (j : Fin n) :=
          (∑ k, partialBoundaryCurrent (dirs k) (A k)
            (fun y => (b i : Vector n → Vector m) y (owner k)) x j) +
            W 1 x * fderiv ℝ X (0, x) (d i, 0) j
        ∀ x, (∑ a, E a x * (b i : Vector n → Vector m) x a) =
          -coordinateDivergence J x ∧
          ((∀ a, E a x = 0) → coordinateDivergence J x = 0) := by
  intro χ Z W A E hinv U X T N
  have hX₀ (x : Vector n) : X (0, x) = x := by simp [X, χ, he₁]
  have ht : Tendsto e (𝓝 (0 : Vector ρ)) (𝓝 (1 : G)) := by
    have hh := e.continuousAt he
    change Tendsto e (𝓝 (0 : Vector ρ)) (𝓝 (e 0)) at hh
    rwa [he₁] at hh
  have h := exists_basis_of_higherOrder_conservation_multipliers X U L owner dirs
    hX₀ hχ hU hL
  dsimp only at h
  have hh := h fun c r => by
    have ht' : ∀ᶠ p : Vector ρ in 𝓝 0,
        (∫ y in χ (e p) '' Metric.closedBall c r, W (e p) y) =
          ∫ y in χ 1 '' Metric.closedBall c r, W 1 y := ht (hinv c r)
    simpa only [X, U, W, Z, he₁] using ht'
  simpa only [X, U, W, Z, A, E, he₁] using hh

/-- The local algebraic step in the converse of Noether's second theorem.
An identity among the formal-adjoint coefficients implies that pairing the
generator with an arbitrary smooth parameter is a divergence. -/
theorem generator_pairing_eq_divergence_of_adjoint_identity {ι : Type*}
    (slots : Finset ι) (dirs : ι → List (Fin n))
    (A : ι → Vector n → ℝ) (f : Vector n → ℝ)
    (hA : ∀ i ∈ slots, ContDiff ℝ ∞ (A i)) (hf : ContDiff ℝ ∞ f) (x : Vector n)
    (hzero : (∑ i ∈ slots, formalAdjointPartial (dirs i) (A i) x) = 0) :
    (∑ i ∈ slots, A i x * iteratedPartial (dirs i) f x) =
      coordinateDivergence (fun y j =>
        ∑ i ∈ slots, partialBoundaryCurrent (dirs i) (A i) f y j) x := by
  rw [sum_iteratedPartial_mul_eq_adjoint_add_divergence slots dirs A (fun _ => f)
    hA (fun _ _ => hf) x, ← Finset.sum_mul, hzero, zero_mul, zero_add]

end LeanSolid.Noether
