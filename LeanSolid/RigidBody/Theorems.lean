module

public import LeanSolid.RigidBody.Definitions
import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section

namespace LeanSolid.RigidBody

open LeanSolid.Math

/-- Moving the reference point by `shift` subtracts the moment of the force
about the displacement of the reference point. -/
theorem torque_shift_origin (origin point force shift : Vector 3) :
    torque (origin + shift) point force =
      torque origin point force - crossProduct shift force := by
  rw [torque, torque, sub_add_eq_sub_sub, map_sub, LinearMap.sub_apply]

/-- For constant mass, linear momentum balance gives net force equal to mass
times center-of-mass acceleration. -/
theorem force_eq_mass_smul_acceleration {m t : ℝ} {v L : ℝ → Vector 3}
    {force moment acceleration : Vector 3}
    (balance : IsNewtonEulerBalance (fun s => linearMomentum m (v s)) L t force moment)
    (velocityRate : ∀ i, HasDerivAt (fun s => v s i) (acceleration i) t) :
    force = m • acceleration := by
  funext i
  exact (balance.1 i).unique ((velocityRate i).const_mul m)

end LeanSolid.RigidBody
