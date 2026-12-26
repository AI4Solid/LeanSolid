module

public import LeanSolid.Constitutive.Hyperelasticity.Ericksen.Reference
public import LeanSolid.ContinuumMechanics.Polar

@[expose] public section

noncomputable section
namespace LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial

open LeanSolid.Math LeanSolid.ContinuumMechanics
open LeanSolid.ContinuumMechanics.Hyperelasticity
open scoped ContDiff

variable {Ω U D : Set V} {χ ψ : V → V} {X x : V}
variable {W : V → ℝ} {c : V → Mat} {F : Mat}

/-- A smooth function of the principal invariants of the spatial metric `c = (F Fᵀ)⁻¹`. Smoothness
holds on an open set containing the invariants of every positive definite matrix. -/
def IsSpatialEnergy (W : V → ℝ) : Prop :=
  ∃ O : Set V, IsOpen O ∧
    (∀ a : Mat, a.PosDef → principalInvariants a ∈ O) ∧
    ContDiffOn ℝ ∞ W O

/-- ψ is a `C³` inverse of χ from the open image `χ '' U` to the open reference set U. -/
def IsInverseChart (U : Set V) (χ ψ : V → V) : Prop :=
  IsOpen U ∧ IsOpen (χ '' U) ∧ Set.InvOn ψ χ U (χ '' U) ∧
    ContDiffOn ℝ 3 ψ (χ '' U)

/-- The metric `c = (Dψ)ᵀ Dψ` in the current configuration, where ψ maps current points to
reference points. It equals `(F Fᵀ)⁻¹` when ψ inverts the deformation. -/
def spatialMetric (ψ : V → V) (x : V) : Mat :=
  rightCauchyGreen (deformationGradient ψ x)

/-- A positive definite metric on an open spatial set with twice continuously differentiable
components. -/
def IsMetricOn (D : Set V) (c : V → Mat) : Prop :=
  IsOpen D ∧ (∀ x ∈ D, (c x).PosDef) ∧
    ∀ i j, ContDiffOn ℝ 2 (fun x => c x i j) D

/-- Current density over reference density, `√(det c)`. For an orientation-preserving map it
equals `1 / J`. -/
def densityRatio (a : Mat) : ℝ := Real.sqrt (invariant₃ a)

/-- Cauchy stress of equation (2.1), force per current area, for energy per reference volume W as
a function of the invariants of the spatial metric a. -/
def paperStress (W : V → ℝ) (a : Mat) : Mat :=
  (-2 * densityRatio a) • (energyGradient (invariantEnergy W) a * a)

/-- Cauchy stress field at current points x for the metric field c. -/
def spatialStress (W : V → ℝ) (c : V → Mat) (x : V) : Mat :=
  paperStress W (c x)

/-- Coefficient of the energy derivative `∂W/∂Iₙ` in the stress expansion (2.7), without the
factor minus two. -/
def fluxCoeff (a : Mat) (n : Fin 3) : Mat :=
  densityRatio a • (invariantGradient a (Pi.single n 1) * a)

/-- Left side of equation (2.8), the divergence of the expanded stress divided by minus two. All
derivatives are taken at current points. -/
def paperResidual (W : V → ℝ) (c : V → Mat) (x : V) : V :=
  let s := fun y => principalInvariants (c y)
  (∑ n, partialDeriv W n (s x) •
    tensorDivergence (fun y => fluxCoeff (c y) n) x) +
  ∑ n, ∑ m, partialDeriv (partialDeriv W n) m (s x) •
    (fluxCoeff (c x) n).mulVec (coordinateGradient (fun y => s y m) x)

/-- Christoffel symbol of the first kind in equation (2.5), `A_ijk = (c_ik,j + c_jk,i - c_ij,k) /
2`. -/
def firstKind (c : V → Mat) (x : V) (i j k : Fin 3) : ℝ :=
  (partialDeriv (fun y => c y i k) j x +
   partialDeriv (fun y => c y j k) i x -
   partialDeriv (fun y => c y i j) k x) / 2

/-- Curvature component of the spatial metric in the index order of equation (2.4). -/
def paperCurvature (c : V → Mat) (x : V) (i j k m : Fin 3) : ℝ :=
  let d2 := fun a b u v =>
    partialDeriv (partialDeriv (fun y => c y a b) u) v x
  let A := firstKind c x
  (d2 i m k j + d2 j k i m - d2 i k m j - d2 j m i k) / 2 +
    ∑ r, ∑ s, (c x)⁻¹ r s * (A j k r * A i m s - A j m r * A i k s)

/-- Compatibility condition (2.4). Every curvature component of c vanishes at every point of D. -/
def IsFlatOn (D : Set V) (c : V → Mat) : Prop :=
  ∀ x ∈ D, ∀ i j k m, paperCurvature c x i j k m = 0

/-- Ericksen's admissible metric. It is `C²`, positive definite and flat, and satisfies (2.8) for
every smooth spatial energy. -/
def IsAdmissibleOn (D : Set V) (c : V → Mat) : Prop :=
  IsMetricOn D c ∧ IsFlatOn D c ∧
    ∀ W : V → ℝ, IsSpatialEnergy W → ∀ x ∈ D, paperResidual W c x = 0

/-- Every reference point has a neighborhood in Ω on which χ has a `C³` inverse chart. -/
def HasInverseCover (Ω : Set V) (χ : V → V) : Prop :=
  ∀ X ∈ Ω, ∃ U : Set V, U ⊆ Ω ∧ X ∈ U ∧ ∃ ψ, IsInverseChart U χ ψ

/-- The spatial metric induced by each inverse chart of χ is admissible, and such charts cover Ω.
-/
def IsLocallyAdmissible (Ω : Set V) (χ : V → V) : Prop :=
  HasInverseCover Ω χ ∧ ∀ U : Set V, U ⊆ Ω → ∀ ψ, IsInverseChart U χ ψ →
    IsAdmissibleOn (χ '' U) (spatialMetric ψ)

end LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial
