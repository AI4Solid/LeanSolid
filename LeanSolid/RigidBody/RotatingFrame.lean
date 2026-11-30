module

public import LeanSolid.RigidBody.Definitions
public import LeanSolid.Math.Calculus.TensorPath
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! # Motion relative to a rotating frame with a fixed origin -/

@[expose] public section

noncomputable section

namespace LeanSolid.RigidBody

open LeanSolid.Math Matrix

/-- A rotating orthonormal frame. `axes` maps rotating components to inertial
components. `spin` is the angular velocity in rotating components. -/
structure RotatingFrame where
  axes : ℝ → Tensor 3
  spin : ℝ → Vector 3
  axesRate : ℝ → Tensor 3
  orthonormal : ∀ t, (axes t).transpose * axes t = 1
  hasAxesRate : ∀ t, HasTensorDerivAt axes (axesRate t) t
  axesRate_mulVec : ∀ t u, axesRate t *ᵥ u = axes t *ᵥ crossProduct (spin t) u

/-- Coriolis acceleration on the rotating-frame side of Newton's equation. -/
def coriolisAcceleration (ω v : Vector 3) : Vector 3 :=
  -((2 : ℝ) • crossProduct ω v)

/-- Centrifugal acceleration on the rotating-frame side of Newton's equation. -/
def centrifugalAcceleration (ω x : Vector 3) : Vector 3 :=
  -(crossProduct ω (crossProduct ω x))

/-- Euler acceleration due to the changing spin of the frame. -/
def eulerAcceleration (α x : Vector 3) : Vector 3 :=
  -(crossProduct α x)

/-- Sum of the apparent accelerations due to the frame's rotation. -/
def apparentAcceleration (ω α x v : Vector 3) : Vector 3 :=
  coriolisAcceleration ω v + centrifugalAcceleration ω x + eulerAcceleration α x

namespace RotatingFrame

variable (frame : RotatingFrame)

/-- Transport rule for differentiating a vector expressed in the moving basis.
Taking the vector to be relative position gives the inertial velocity. -/
theorem hasDerivAt_transport {u : ℝ → Vector 3} {du : Vector 3} {t : ℝ}
    (hu : ∀ i, HasDerivAt (fun s => u s i) (du i) t) (i : Fin 3) :
    HasDerivAt (fun s => (frame.axes s *ᵥ u s) i)
      ((frame.axes t *ᵥ (du + crossProduct (frame.spin t) (u t))) i) t := by
  have hd := HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
    (frame.hasAxesRate t i j).mul (hu j)
  change HasDerivAt (fun s => ∑ j, frame.axes s i j * u s j) _ t at hd
  have h : HasDerivAt (fun s => (frame.axes s *ᵥ u s) i)
      ((frame.axesRate t *ᵥ u t + frame.axes t *ᵥ du) i) t := by
    simpa only [Matrix.mulVec, dotProduct, Pi.add_apply, Finset.sum_add_distrib] using hd
  simpa only [frame.axesRate_mulVec, ← mulVec_add, add_comm (crossProduct _ _) du] using h

/-- Differentiate the inertial velocity. The inertial acceleration, expressed
in rotating components, is the relative acceleration minus the apparent one. -/
theorem hasDerivAt_inertialVelocity {x v : ℝ → Vector 3} {a α : Vector 3} {t : ℝ}
    (hx : ∀ i, HasDerivAt (fun s => x s i) (v t i) t)
    (hv : ∀ i, HasDerivAt (fun s => v s i) (a i) t)
    (hω : ∀ i, HasDerivAt (fun s => frame.spin s i) (α i) t) (i : Fin 3) :
    HasDerivAt (fun s => (frame.axes s *ᵥ (v s + crossProduct (frame.spin s) (x s))) i)
      ((frame.axes t *ᵥ (a - apparentAcceleration (frame.spin t) α (x t) (v t))) i) t := by
  have cross_rate {u v : ℝ → Vector 3} {du dv : Vector 3} {t : ℝ}
      (hu : ∀ i, HasDerivAt (fun s => u s i) (du i) t)
      (hv : ∀ i, HasDerivAt (fun s => v s i) (dv i) t) (i : Fin 3) :
      HasDerivAt (fun s => crossProduct (u s) (v s) i)
        ((crossProduct du (v t) + crossProduct (u t) dv) i) t := by
    have coord (j k : Fin 3) :
        HasDerivAt (fun s => u s j * v s k - u s k * v s j)
          ((du j * v t k - du k * v t j) + (u t j * dv k - u t k * dv j)) t := by
      exact (((hu j).mul (hv k)).sub ((hu k).mul (hv j))).congr_deriv (by ring)
    fin_cases i
    · exact coord 1 2
    · exact coord 2 0
    · exact coord 0 1
  have hd := frame.hasDerivAt_transport
    (u := fun s => v s + crossProduct (frame.spin s) (x s))
    (du := a + (crossProduct α (x t) + crossProduct (frame.spin t) (v t)))
    (fun j => (hv j).add (cross_rate hω hx j)) i
  have he :
      a + (crossProduct α (x t) + crossProduct (frame.spin t) (v t)) +
        crossProduct (frame.spin t) (v t + crossProduct (frame.spin t) (x t)) =
        a - apparentAcceleration (frame.spin t) α (x t) (v t) := by
    simp only [map_add, apparentAcceleration, coriolisAcceleration, centrifugalAcceleration,
      eulerAcceleration, two_smul]
    abel
  rw [he] at hd
  exact hd

/-- Newton's second law in inertial components is equivalent to the rotating
equation with Coriolis, centrifugal, and Euler accelerations. The applied
force `f` is expressed in rotating components. -/
theorem newton_iff (t m : ℝ) (x v a α f : Vector 3) :
    m • (frame.axes t *ᵥ (a - apparentAcceleration (frame.spin t) α x v)) =
        frame.axes t *ᵥ f ↔
      m • a = f + m • apparentAcceleration (frame.spin t) α x v := by
  have hinj : Function.Injective (fun u => frame.axes t *ᵥ u) := by
    intro u w h
    have h' := congrArg (fun z => (frame.axes t).transpose *ᵥ z) h
    simpa only [mulVec_mulVec, frame.orthonormal, one_mulVec] using h'
  rw [← mulVec_smul, hinj.eq_iff, smul_sub, sub_eq_iff_eq_add]

end RotatingFrame

/-- The Coriolis acceleration has zero dot product with relative velocity. -/
theorem dot_coriolisAcceleration (ω v : Vector 3) :
    v ⬝ᵥ coriolisAcceleration ω v = 0 := by
  rw [coriolisAcceleration, dotProduct_neg, dotProduct_smul, dot_cross_self, smul_zero, neg_zero]

/-- Centrifugal acceleration in dot-product form. -/
theorem centrifugalAcceleration_eq (ω x : Vector 3) :
    centrifugalAcceleration ω x = (ω ⬝ᵥ ω) • x - (ω ⬝ᵥ x) • ω := by
  rw [centrifugalAcceleration, cross_cross_eq_smul_sub_smul', neg_sub]

end LeanSolid.RigidBody
