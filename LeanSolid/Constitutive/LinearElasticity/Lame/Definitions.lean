module

public import LeanSolid.Math.Definitions

/-! # Isotropic Lamé constitutive definitions -/

@[expose] public section

namespace LeanSolid.LinearElasticity

open LeanSolid.Math

/-- Three-dimensional bulk modulus associated with the Lamé pair. -/
noncomputable def bulkModulus (lam mu : ℝ) : ℝ := lam + 2 * mu / 3

/-- First Lamé coefficient in terms of Young's modulus and Poisson's ratio in 3D. -/
noncomputable def lameFromYoungPoisson (young poisson : ℝ) : ℝ :=
  young * poisson / ((1 + poisson) * (1 - 2 * poisson))

/-- Shear modulus in terms of Young's modulus and Poisson's ratio in 3D. -/
noncomputable def shearFromYoungPoisson (young poisson : ℝ) : ℝ :=
  young / (2 * (1 + poisson))

/-- Young's modulus in terms of the three-dimensional Lamé parameters. -/
noncomputable def youngFromLame (lam mu : ℝ) : ℝ :=
  mu * (3 * lam + 2 * mu) / (lam + mu)

/-- Poisson's ratio in terms of the three-dimensional Lamé parameters. -/
noncomputable def poissonFromLame (lam mu : ℝ) : ℝ :=
  lam / (2 * (lam + mu))

/-- Isotropic Lamé stress operator on Cartesian tensors, physically applied to symmetric strain.
With infinitesimal strain as input, it gives the Cauchy stress of the linearized model.
With Green–Lagrange strain as input in Saint Venant–Kirchhoff elasticity, it gives
second Piola–Kirchhoff stress. The definition allows arbitrary Lamé parameters. -/
noncomputable def stress {n : ℕ} (lam mu : ℝ) (ε : Tensor n) : Tensor n :=
  (lam * ε.trace) • (1 : Tensor n) + (2 * mu) • ε

/-- Quadratic energy density for the isotropic Lamé law. The model specifies the
strain measure and volume convention. In Saint Venant–Kirchhoff elasticity the
input is Green–Lagrange strain and the energy is per unit reference volume. -/
noncomputable def energyDensity {n : ℕ} (lam mu : ℝ) (ε : Tensor n) : ℝ :=
  lam * ε.trace ^ 2 / 2 + mu * contract ε ε

/-- Cartesian isotropic compliance for the Lamé stress operator. The inverse laws
assume `mu ≠ 0` and `(n : ℝ) * lam + 2 * mu ≠ 0`. The calling model specifies
the stress and strain measures. -/
noncomputable def compliance {n : ℕ} (lam mu : ℝ) (σ : Tensor n) : Tensor n :=
  (1 / (2 * mu)) •
    (σ - (lam * σ.trace / ((n : ℝ) * lam + 2 * mu)) • (1 : Tensor n))

/-- Physical strict positivity on the space of nonzero symmetric strains. -/
def EnergyPosDef3 (lam mu : ℝ) : Prop :=
  ∀ A : Tensor 3, A.transpose = A → A ≠ 0 → 0 < energyDensity lam mu A

end LeanSolid.LinearElasticity
