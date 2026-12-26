module

public import LeanSolid.Constitutive.Hyperelasticity.Ericksen.Spatial
public import LeanSolid.RigidBody.Rotation
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

@[expose] public section

noncomputable section
namespace LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial.Reconstruction

open LeanSolid.Math LeanSolid.ContinuumMechanics LeanSolid.RigidBody

variable {D : Set V} {c : V → Mat} {ψ φ : V → V}
variable {x : V} {A : Mat} {r : ℝ} {G : V → Mat}

/-- An orientation-preserving `C³` map ψ from the open spatial set D that induces the prescribed
metric c. Injectivity is not required. -/
def IsDevelopmentOn (D : Set V) (c : V → Mat) (ψ : V → V) : Prop :=
  IsOpen D ∧ IsDeformationOn D ψ ∧ Set.EqOn (spatialMetric ψ) c D

/-- A reference body Ω and mutually inverse maps χ and ψ whose spatial metric on `D = χ '' Ω` is
c. -/
def IsReconstructionOn (D : Set V) (c : V → Mat)
    (Ω : Set V) (χ ψ : V → V) : Prop :=
  IsBody Ω ∧ IsDeformationOn Ω χ ∧ IsInverseChart Ω χ ψ ∧
    χ '' Ω = D ∧ Set.EqOn (spatialMetric ψ) c D

/-- Every point of D has a ball on which c is the spatial metric of an invertible deformation. -/
def IsLocallyRealizable (D : Set V) (c : V → Mat) : Prop :=
  ∀ x ∈ D, ∃ r : ℝ, 0 < r ∧ Metric.ball x r ⊆ D ∧
    ∃ (Ω : Set V) (χ ψ : V → V), IsReconstructionOn (Metric.ball x r) c Ω χ ψ

/-- Entrywise partial derivative of a matrix field along Cartesian axis i. -/
def matrixPartial (G : V → Mat) (i : Fin 3) (x : V) : Mat :=
  Matrix.of fun k j => partialDeriv (fun y => G y k j) i x

/-- Connection matrix of the second kind, with upper index as row, lower index j as column and
derivative index i. -/
def christoffel (c : V → Mat) (i : Fin 3) (x : V) : Mat :=
  Matrix.of fun k j => ∑ m, (c x)⁻¹ k m * firstKind c x i j m

/-- Matrix curvature of the metric connection for the coordinate pair `(i, j)`. -/
def connectionCurvature (c : V → Mat) (i j : Fin 3) (x : V) : Mat :=
  matrixPartial (christoffel c j) i x - matrixPartial (christoffel c i) j x +
    christoffel c i x * christoffel c j x - christoffel c j x * christoffel c i x

/-- A `C²` field G of placement gradients that is parallel for the metric connection and satisfies
`Gᵀ G = c` with positive determinant. -/
def IsParallelFrameOn (D : Set V) (c G : V → Mat) : Prop :=
  (∀ k j, ContDiffOn ℝ 2 (fun y => G y k j) D) ∧
  ∀ y ∈ D, 0 < jacobian (G y) ∧ rightCauchyGreen (G y) = c y ∧
    ∀ i, matrixPartial G i y = G y * christoffel c i y

/-- A spatial point together with the value and gradient there of an inverse placement. -/
structure PlacementJet where
  point : V
  value : V
  grad : Mat

/-- Point, value and gradient of ψ at x. -/
def jetAt (ψ : V → V) (x : V) : PlacementJet :=
  ⟨x, ψ x, deformationGradient ψ x⟩

/-- Two jets belong to one development on a common ball contained in D. -/
def JetStep (D : Set V) (c : V → Mat) (p q : PlacementJet) : Prop :=
  ∃ (a : V) (r : ℝ) (φ : V → V), 0 < r ∧ Metric.ball a r ⊆ D ∧
    p.point ∈ Metric.ball a r ∧ q.point ∈ Metric.ball a r ∧
    IsDevelopmentOn (Metric.ball a r) c φ ∧
    jetAt φ p.point = p ∧ jetAt φ q.point = q

/-- Continuation of jets through a finite chain of local developments. -/
def Continues (D : Set V) (c : V → Mat) : PlacementJet → PlacementJet → Prop :=
  Relation.ReflTransGen (JetStep D c)

/-- Continuation back to the same spatial point always returns the same jet. -/
def HasTrivialMonodromy (D : Set V) (c : V → Mat) : Prop :=
  ∀ p q, Continues D c p q → p.point = q.point → p = q

/-- Continued jets with equal reference values lie over the same spatial point. -/
def SeparatesPoints (D : Set V) (c : V → Mat) : Prop :=
  ∀ p q, Continues D c p q → p.value = q.value → p.point = q.point

/-- The complex exponential in the first two coordinates, a locally invertible map that is not
injective. -/
def wrapMap (x : V) : V :=
  ![Real.exp (x 0) * Real.cos (x 1), Real.exp (x 0) * Real.sin (x 1), x 2]

/-- The metric induced by `wrapMap`. -/
def wrapMetric (x : V) : Mat :=
  Matrix.diagonal ![Real.exp (2 * x 0), Real.exp (2 * x 0), 1]

end LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial.Reconstruction
