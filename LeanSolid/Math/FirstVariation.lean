module

public import LeanSolid.Math.FieldCalculus
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! # First-order Cartesian variations -/

@[expose] public section

namespace LeanSolid.Math

/-- Position, field value, and field gradient in Cartesian coordinates. -/
abbrev FirstOrderState (n m : ℕ) := Vector n × Vector m × (Fin m → Fin n → ℝ)

/-- The first-order Cartesian state of a field at a point consists of the
base coordinates, the field components, and their Cartesian gradient. -/
noncomputable def firstOrderState {n m : ℕ} (u : Vector n → Vector m) (x : Vector n) :
    FirstOrderState n m :=
  (x, u x, fieldGradient u x)

/-- Field-value derivative of the density at fixed coordinates and gradient. -/
noncomputable def firstOrderFieldDerivative {n m : ℕ}
    (L : FirstOrderState n m → ℝ) (u : Vector n → Vector m)
    (x : Vector n) : Vector m :=
  fun i => fderiv ℝ L (firstOrderState u x) (0, Pi.single i 1, 0)

/-- Gradient derivative of the density at fixed coordinates and field value.
The first index is the field component and the second is its derivative direction. -/
noncomputable def firstOrderGradientDerivative {n m : ℕ}
    (L : FirstOrderState n m → ℝ) (u : Vector n → Vector m)
    (x : Vector n) : (Fin m → Fin n → ℝ) :=
  fun i j => fderiv ℝ L (firstOrderState u x)
    (0, 0, (fun k l => ((Pi.single i (1 : ℝ) : Vector m) k) * ((Pi.single j (1 : ℝ) : Vector n) l) : (Fin m → Fin n → ℝ)))

private theorem jetDerivative_apply {n m : ℕ} (T : (FirstOrderState n m) →L[ℝ] ℝ)
    (a : Vector m) (H : (Fin m → Fin n → ℝ)) :
    T (0, a, H) =
      (∑ i, a i * T (0, Pi.single i 1, 0)) +
        ∑ i, ∑ j, T (0, 0, (fun k l => ((Pi.single i (1 : ℝ) : Vector m) k) *
          ((Pi.single j (1 : ℝ) : Vector n) l) : (Fin m → Fin n → ℝ))) * H i j := by
  have hvalue : (0, a, (0 : (Fin m → Fin n → ℝ))) = ∑ i : Fin m, a i •
      ((0 : Vector n), Pi.single i 1, (0 : (Fin m → Fin n → ℝ))) := by
    apply Prod.ext
    · simp [Prod.fst_sum]
    · apply Prod.ext
      · ext k
        simp [Prod.snd_sum, Prod.fst_sum, Finset.sum_apply, Pi.single_apply, mul_ite]
      · ext k l
        simp [Prod.snd_sum]
  have hgradient : ((0 : Vector n), (0 : Vector m), H) = ∑ i : Fin m, ∑ j : Fin n,
      H i j • ((0 : Vector n), (0 : Vector m), (fun k l => ((Pi.single i (1 : ℝ) : Vector m) k) *
        ((Pi.single j (1 : ℝ) : Vector n) l) : (Fin m → Fin n → ℝ))) := by
    apply Prod.ext
    · simp [Prod.fst_sum]
    · apply Prod.ext
      · simp [Prod.snd_sum, Prod.fst_sum]
      · ext k l
        simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply, mul_ite]
  calc
    _ = T ((0, a, 0) + (0, 0, H)) := by simp
    _ = _ := by
      rw [map_add, hvalue, hgradient]
      simp only [map_sum, map_smul, smul_eq_mul]
      simp only [mul_comm]

/-- The directional derivative of a first-order Lagrangian along a variation
at fixed coordinates is the field-value pairing plus the gradient pairing.
The base coordinate argument of `L` is held fixed during this derivative. -/
theorem hasDerivAt_firstOrderDensity {n m : ℕ}
    (L : FirstOrderState n m → ℝ) (u v : Vector n → Vector m)
    (x : Vector n) (hL : DifferentiableAt ℝ L (firstOrderState u x)) :
    HasDerivAt (fun ε : ℝ => L (x, u x + ε • v x,
      fieldGradient u x + ε • fieldGradient v x))
      (v x ⬝ᵥ firstOrderFieldDerivative L u x +
        fieldGradientPair (firstOrderGradientDerivative L u x) (fieldGradient v x)) 0 := by
  let s := firstOrderState u x
  let b : FirstOrderState n m := (0, v x, fieldGradient v x)
  have hp := (((hasDerivAt_id (0 : ℝ)).smul_const b).const_add s).congr_deriv
    (one_smul ℝ b)
  have h := hL.hasFDerivAt.comp_hasDerivAt_of_eq 0 hp (by simp [s])
  have hd : fderiv ℝ L s b = v x ⬝ᵥ firstOrderFieldDerivative L u x +
      fieldGradientPair (firstOrderGradientDerivative L u x) (fieldGradient v x) :=
    jetDerivative_apply _ _ _
  change HasDerivAt _ (fderiv ℝ L s b) 0 at h
  rw [hd] at h
  convert h using 1
  funext ε
  simp [s, b, firstOrderState]

/-- The derivative of a density evaluated along a curve of fields and
gradients. The first-order state and its rate are specified separately. -/
theorem hasDerivAt_firstOrderDensity_along {n m : ℕ}
    (L : FirstOrderState n m → ℝ) (u v : Vector n → Vector m)
    (x : Vector n) (s : ℝ → FirstOrderState n m) (c : ℝ)
    (hL : DifferentiableAt ℝ L (firstOrderState u x))
    (hs₀ : s 0 = firstOrderState u x)
    (hs : HasDerivAt s (c • (0, v x, fieldGradient v x)) 0) :
    HasDerivAt (fun ε => L (s ε))
      (c * (v x ⬝ᵥ firstOrderFieldDerivative L u x +
        fieldGradientPair (firstOrderGradientDerivative L u x) (fieldGradient v x))) 0 := by
  apply (hL.hasFDerivAt.comp_hasDerivAt_of_eq 0 hs hs₀.symm).congr_deriv
  rw [map_smul, jetDerivative_apply, smul_eq_mul]
  rfl

end LeanSolid.Math
