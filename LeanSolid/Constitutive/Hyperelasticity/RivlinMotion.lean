module

public import LeanSolid.Constitutive.Hyperelasticity.RivlinLaw
public import LeanSolid.ContinuumMechanics.Momentum

/-! Rivlin (1948), Part IV. Boundary forces and equations of motion at a
fixed time in reference and current coordinates. -/

@[expose] public section
noncomputable section
namespace LeanSolid.ContinuumMechanics.Hyperelasticity
open LeanSolid.Math
open scoped Matrix

/-- First Piola stress per unit reference area. The energy is per reference
volume and p vanishes in the compressible specialization. -/
def rivlinNominal (W : Vector 3 → ℝ) (p : ℝ) (F : Tensor 3) : Tensor 3 :=
  firstPiolaStress (constrainedEnergy (fun A => invariantEnergy W (rightCauchyGreen A)) p) F

/-- Spatial stress in terms of B and invariant derivatives at C. Here F maps
material to spatial Cartesian components, with positive determinant physically. -/
def rivlinPolynomial (W : Vector 3 → ℝ) (p : ℝ) (F : Tensor 3) : Tensor 3 :=
  let B := leftCauchyGreen F
  let w := fun i => partialDeriv W i (principalInvariants (rightCauchyGreen F))
  (jacobian F)⁻¹ • ((2 : ℝ) • (w 0 • B + w 1 • (B.trace • B - B * B) +
    w 2 • (jacobian F ^ 2 • (1 : Tensor 3)))) - p • (1 : Tensor 3)

theorem rivlin_nominal_pullback {W : Vector 3 → ℝ} {F : Tensor 3}
    (hw : DifferentiableAt ℝ W (principalInvariants (rightCauchyGreen F)))
    (hj : jacobian F ≠ 0) (p : ℝ) :
    rivlinNominal W p F = firstPiola F (rivlinPolynomial W p F) := by
  have he : rivlinStress W p F = rivlinPolynomial W p F := rivlin_spatial_law hw hj p
  rw [← he]
  change rivlinNominal W p F = firstPiola F (cauchyFromPiola F (rivlinNominal W p F))
  rw [firstPiola, cauchyFromPiola, Matrix.smul_mul, Matrix.mul_assoc,
    ← Matrix.transpose_mul, Matrix.adjugate_mul, Matrix.transpose_smul, Matrix.transpose_one,
    Matrix.mul_smul, mul_one, smul_smul, show F.det = jacobian F by rfl, inv_mul_cancel₀ hj, one_smul]

theorem rivlin_boundary_force {W : Vector 3 → ℝ} {F : Tensor 3}
    (hw : DifferentiableAt ℝ W (principalInvariants (rightCauchyGreen F)))
    (hj : jacobian F ≠ 0) (p : ℝ) (a b : Vector 3) :
    nominalTraction (rivlinNominal W p F) (a ⨯₃ b) =
      rivlinPolynomial W p F *ᵥ ((F *ᵥ a) ⨯₃ (F *ᵥ b)) := by
  rw [rivlin_nominal_pullback hw hj, traction_area_transform]

theorem rivlin_moment_balance {W : Vector 3 → ℝ} {F : Tensor 3}
    (hw : DifferentiableAt ℝ W (principalInvariants (rightCauchyGreen F)))
    (hj : jacobian F ≠ 0) (p : ℝ) :
    IsMomentBalanced F (rivlinNominal W p F) := by
  rw [rivlin_nominal_pullback hw hj, momentBalanced_firstPiola_iff _ _ hj]
  have hb : (leftCauchyGreen F).transpose = leftCauchyGreen F := by
    simp [leftCauchyGreen, Matrix.transpose_mul]
  simp [rivlinPolynomial, Matrix.transpose_mul, hb]


/-- Eulerian stress obtained by evaluating the invariant polynomial at the
material point ψ x. The theorem below needs ψ to undo χ only locally. -/
def rivlinEulerian (W : Vector 3 → ℝ) (χ ψ : Vector 3 → Vector 3)
    (p : Vector 3 → ℝ) (x : Vector 3) : Tensor 3 :=
  rivlinPolynomial W (p (ψ x)) (deformationGradient χ (ψ x))

open scoped Topology
open Filter

/-- At a fixed time body and inertia (density times acceleration) are per
current volume. Positive J converts both to reference volume. The constitutive
and inverse conditions are required only near the material point X. -/
theorem rivlin_motion_iff {W : Vector 3 → ℝ} {χ ψ : Vector 3 → Vector 3}
    (p : Vector 3 → ℝ) (body inertia : Vector 3 → Vector 3) (X : Vector 3)
    (hχ : ∀ i, ContDiff ℝ 2 (fun Y => χ Y i))
    (hσ : ∀ i, Differentiable ℝ (fun x => rivlinEulerian W χ ψ p x i))
    (hinv : ∀ᶠ Y in 𝓝 X, ψ (χ Y) = Y)
    (hj : ∀ᶠ Y in 𝓝 X, 0 < jacobian (deformationGradient χ Y))
    (hw : ∀ᶠ Y in 𝓝 X, DifferentiableAt ℝ W
      (principalInvariants (rightCauchyGreen (deformationGradient χ Y)))) :
    let J := jacobian (deformationGradient χ X)
    let P := fun Y => rivlinNominal W (p Y) (deformationGradient χ Y)
    tensorDivergence P X + J • body (χ X) - J • inertia (χ X) = 0 ↔
      tensorDivergence (rivlinEulerian W χ ψ p) (χ X) + body (χ X) - inertia (χ X) = 0 := by
  let σ := rivlinEulerian W χ ψ p
  have hp : (fun Y => rivlinNominal W (p Y) (deformationGradient χ Y)) =ᶠ[𝓝 X]
      (fun Y => firstPiola (deformationGradient χ Y) (σ (χ Y))) := by
    filter_upwards [hinv, hj, hw] with Y hy hJ hW
    dsimp only [σ, rivlinEulerian]
    rw [hy, rivlin_nominal_pullback hW hJ.ne']
  have hd : tensorDivergence (fun Y => rivlinNominal W (p Y) (deformationGradient χ Y)) X =
      tensorDivergence (fun Y => firstPiola (deformationGradient χ Y) (σ (χ Y))) X := by
    funext i
    apply Finset.sum_congr rfl
    intro j _
    have he : (fun Y => rivlinNominal W (p Y) (deformationGradient χ Y) i j) =ᶠ[𝓝 X]
        (fun Y => firstPiola (deformationGradient χ Y) (σ (χ Y)) i j) := hp.mono (fun _ h => congrArg (fun M : Tensor 3 => M i j) h)
    unfold partialDeriv
    rw [he.fderiv_eq]
  dsimp only
  rw [hd]
  exact material_momentumBalance_iff_spatial χ σ body inertia hχ hσ X hj.self_of_nhds.ne'

end LeanSolid.ContinuumMechanics.Hyperelasticity
