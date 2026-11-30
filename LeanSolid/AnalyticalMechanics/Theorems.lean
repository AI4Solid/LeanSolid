module

public import LeanSolid.AnalyticalMechanics.Definitions
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.Ring

@[expose] public section

namespace LeanSolid.AnalyticalMechanics

open LeanSolid.Math

variable {n : ℕ}

/-- The common momentum path and the two Legendre derivative identities
identify the Euler–Lagrange and forced Hamilton equations. -/
theorem eulerLagrange_iff_hamilton {L : Lagrangian n} {H : Hamiltonian n}
    {motion : Motion n} {Q : GeneralizedForce n} {t : ℝ}
    (hVelocity : motion.velocity t = gradient (H (motion.position t))
      (conjugateMomentum L (motion.position t) (motion.velocity t)))
    (hPosition : gradient (fun q => L q (motion.velocity t)) (motion.position t) =
      -gradient (fun q => H q (conjugateMomentum L (motion.position t) (motion.velocity t)))
        (motion.position t)) :
    IsEulerLagrange L motion Q t ↔
      IsHamilton H motion (fun s => conjugateMomentum L (motion.position s) (motion.velocity s))
        Q t := by
  unfold IsEulerLagrange IsHamilton
  rw [hPosition]
  exact ⟨fun h => ⟨hVelocity, h⟩, And.right⟩

theorem gradient_kineticQuadratic (c : ℝ) (v : Vector n) :
    gradient (kineticQuadratic c) v = c • v := by
  funext i
  have hd := HasFDerivAt.fun_sum (u := Finset.univ) fun j _ =>
    ((hasFDerivAt_apply (𝕜 := ℝ) j v).pow 2).const_mul (c / 2)
  change HasFDerivAt (kineticQuadratic c) _ v at hd
  change fderiv ℝ (kineticQuadratic c) v (Pi.single i 1) = c * v i
  rw [hd.fderiv]
  simp [Pi.single_apply, mul_ite]
  ring

theorem particle_conjugateMomentum (particle : Particle) (V : Vector n → ℝ) (q v : Vector n) :
    conjugateMomentum (particleLagrangian particle V) q v = particle.mass • v := by
  have h := gradient_kineticQuadratic particle.mass v
  funext i
  change fderiv ℝ (fun u => kineticQuadratic particle.mass u - V q) v (Pi.single i 1) = _
  rw [fderiv_sub_const]
  exact congrFun h i

private theorem particle_lagrangian_position (particle : Particle) (V : Vector n → ℝ)
    (q v : Vector n) (hV : DifferentiableAt ℝ V q) :
    gradient (fun x => particleLagrangian particle V x v) q = -gradient V q := by
  funext i
  simp [gradient, partialDeriv, particleLagrangian,
    fderiv_fun_sub (differentiableAt_const _) hV]

private theorem particle_hamiltonian_position (particle : Particle) (V : Vector n → ℝ)
    (q p : Vector n) (hV : DifferentiableAt ℝ V q) :
    gradient (fun x => particleHamiltonian particle V x p) q = gradient V q := by
  funext i
  simp [gradient, partialDeriv, particleHamiltonian,
    fderiv_fun_add (differentiableAt_const _) hV]

private theorem particle_hamiltonian_momentum (particle : Particle) (V : Vector n → ℝ)
    (q p : Vector n) :
    gradient (particleHamiltonian particle V q) p = particle.mass⁻¹ • p := by
  have h := gradient_kineticQuadratic particle.mass⁻¹ p
  funext i
  change fderiv ℝ (fun u => kineticQuadratic particle.mass⁻¹ u + V q) p (Pi.single i 1) = _
  rw [fderiv_add_const]
  exact congrFun h i

/-- In Cartesian coordinates a particle in potential `V`, with additional
force `Q`, satisfies the Euler–Lagrange equations iff it satisfies Newton's law. -/
theorem particle_eulerLagrange_iff_newton (particle : Particle) (V : Vector n → ℝ)
    (motion : Motion n) (Q : GeneralizedForce n) (t : ℝ)
    (hV : DifferentiableAt ℝ V (motion.position t)) :
    IsEulerLagrange (particleLagrangian particle V) motion Q t ↔
      IsNewton particle motion (-gradient V (motion.position t) + Q) t := by
  unfold IsEulerLagrange IsNewton
  rw [particle_lagrangian_position particle V _ _ hV]
  simp only [particle_conjugateMomentum]
  constructor
  · intro h
    funext i
    exact ((motion.hasAcceleration t i).const_mul particle.mass).unique (h i)
  · intro h i
    exact ((motion.hasAcceleration t i).const_mul particle.mass).congr_deriv (congrFun h i)

/-- For the same particle, Hamilton's equations with `p = mv` are equivalent
to the Euler–Lagrange equations. -/
theorem particle_eulerLagrange_iff_hamilton (particle : Particle) (V : Vector n → ℝ)
    (motion : Motion n) (Q : GeneralizedForce n) (t : ℝ)
    (hV : DifferentiableAt ℝ V (motion.position t)) :
    IsEulerLagrange (particleLagrangian particle V) motion Q t ↔
      IsHamilton (particleHamiltonian particle V) motion (fun s => particle.mass • motion.velocity s)
        Q t := by
  have h := eulerLagrange_iff_hamilton
    (L := particleLagrangian particle V) (H := particleHamiltonian particle V)
    (motion := motion) (Q := Q) (t := t)
  simp only [particle_conjugateMomentum] at h
  apply h
  · rw [particle_hamiltonian_momentum, smul_smul, inv_mul_cancel₀ particle.mass_pos.ne', one_smul]
  · rw [particle_lagrangian_position particle V _ _ hV, particle_hamiltonian_position particle V _ _ hV]

/-- Hamilton's equations for the Cartesian particle with `p = mv` coincide
with Newton's equation for the total force `-∇V + Q`. -/
theorem particle_hamilton_iff_newton (particle : Particle) (V : Vector n → ℝ)
    (motion : Motion n) (Q : GeneralizedForce n) (t : ℝ)
    (hV : DifferentiableAt ℝ V (motion.position t)) :
    IsHamilton (particleHamiltonian particle V) motion (fun s => particle.mass • motion.velocity s)
        Q t ↔ IsNewton particle motion (-gradient V (motion.position t) + Q) t :=
  (particle_eulerLagrange_iff_hamilton particle V motion Q t hV).symm.trans
    (particle_eulerLagrange_iff_newton particle V motion Q t hV)

end LeanSolid.AnalyticalMechanics
