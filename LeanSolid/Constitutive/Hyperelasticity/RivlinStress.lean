module

public import LeanSolid.Constitutive.Hyperelasticity.RivlinTwist
public import LeanSolid.ContinuumMechanics.SpatialStatics
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Rivlin (1948), Part IV. Independent rotations of the spatial and material
frames for isotropic response, and the Cartesian stress of a twisted cylinder. -/

@[expose] public section
noncomputable section
namespace LeanSolid.ContinuumMechanics.Hyperelasticity
open LeanSolid.Math Cylindrical
open scoped Matrix

private theorem rotation_adj {Q : Tensor 3} (ho : Q.transpose * Q = 1) (hd : Q.det = 1) :
    Q.adjugate = Q.transpose := by
  calc
    _ = (Q.transpose * Q) * Q.adjugate := by rw [ho, one_mul]
    _ = _ := by rw [Matrix.mul_assoc, Matrix.mul_adjugate, hd, one_smul, mul_one]

theorem rivlin_second_rotate {Q : Tensor 3} (ho : Q.transpose * Q = 1) (hd : Q.det = 1)
    (C : Tensor 3) (w : Vector 3) :
    invariantSecondPiola (conjugate Q C) w = conjugate Q (invariantSecondPiola C w) := by
  have hi : Q * Q.transpose = 1 := mul_eq_one_comm.mp ho
  unfold invariantSecondPiola invariantGradient
  rw [trace_conjugate Q C ho]
  unfold conjugate
  rw [Matrix.adjugate_mul_distrib, Matrix.adjugate_mul_distrib, ← Matrix.adjugate_transpose,
    rotation_adj ho hd, Matrix.transpose_transpose]
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
    mul_one, hi, Matrix.mul_assoc]

/-- Spatial stress per current area for invariant energy per reference volume.
For incompressibility p is the local constraint multiplier. -/
def rivlinStress (W : Vector 3 → ℝ) (p : ℝ) (F : Tensor 3) : Tensor 3 :=
  cauchyFromPiola F (firstPiolaStress
    (constrainedEnergy (fun A => invariantEnergy W (rightCauchyGreen A)) p) F)

theorem rivlin_stress_rotate {U V G : Tensor 3} {W : Vector 3 → ℝ}
    (hu : U.transpose * U = 1) (hv : V.transpose * V = 1)
    (du : U.det = 1) (dv : V.det = 1) (p : ℝ)
    (hw : DifferentiableAt ℝ W (principalInvariants (rightCauchyGreen G))) :
    rivlinStress W p (U * G * V.transpose) = conjugate U (rivlinStress W p G) := by
  have hc : rightCauchyGreen (U * G * V.transpose) = conjugate V (rightCauchyGreen G) := by
    unfold rightCauchyGreen conjugate
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U.transpose U, hu, one_mul]
  have hi := principalInvariants_conjugate V (rightCauchyGreen G) hv
  have hw' : DifferentiableAt ℝ W (principalInvariants (rightCauchyGreen (U * G * V.transpose))) := by
    rw [hc, hi]
    exact hw
  unfold rivlinStress
  rw [rivlin_invariant_piola hw', rivlin_invariant_piola hw, hc, hi,
    rivlin_second_rotate hv dv, Matrix.adjugate_mul_distrib, Matrix.adjugate_mul_distrib,
    ← Matrix.adjugate_transpose, rotation_adj hu du, rotation_adj hv dv]
  unfold cauchyFromPiola conjugate jacobian
  simp only [Matrix.det_mul, Matrix.det_transpose, du, dv, one_mul, mul_one,
    Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul]
  simp only [← Matrix.mul_assoc V.transpose V, hv, one_mul]


/-- Pressure multiplier giving radial Cauchy stress q at local shear γ.
The derivatives w refer to invariants of C, in order I₁, I₂, I₃. -/
def twistPressure (w : Vector 3) (γ q : ℝ) : ℝ :=
  2 * (w 0 + 2 * w 1 + w 2) + 2 * w 1 * γ^2 - q

/-- Current stress components in the circumferential, axial, radial frame.
q is radial stress, positive in tension. -/
def twistComponents (w : Vector 3) (γ q : ℝ) : Tensor 3 :=
  let τ := 2 * (w 0 + w 1) * γ
  !![q + 2 * w 0 * γ^2, τ, 0; τ, q - 2 * w 1 * γ^2, 0; 0, 0, q]

theorem twist_stress {W : Vector 3 → ℝ} (k r a z q : ℝ)
    (hw : DifferentiableAt ℝ W ![3 + (k * r)^2, 3 + (k * r)^2, 1]) :
    let w := shearPartials W (k * r)
    rivlinStress W (twistPressure w (k * r) q)
      (deformationGradient (twistPlacement k) (position r a z)) =
        conjugate (twistFrame (a + k * z)) (twistComponents w (k * r) q) := by
  have hf : deformationGradient (twistPlacement k) (position r a z) =
      twistFrame (a + k * z) * simpleShearGradient (k * r) * (twistFrame a).transpose := by
    rw [← twist_local_shear, Matrix.mul_assoc, mul_eq_one_comm.mp (twistFrame_orthogonal a),
      mul_one]
  rw [← rivlin_shear_invariants] at hw
  dsimp only
  rw [hf, rivlin_stress_rotate (twistFrame_orthogonal _) (twistFrame_orthogonal _)
    (twistFrame_det _) (twistFrame_det _) _ hw]
  unfold rivlinStress
  rw [rivlin_general_cauchy hw]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [twistComponents, twistPressure] <;> ring

theorem twist_radial_traction (a γ q : ℝ) (w : Vector 3) :
    spatialTraction (conjugate (twistFrame a) (twistComponents w γ q)) (radial a) =
      q • radial a := by
  have hn : (twistFrame a).transpose *ᵥ radial a = (![0, 0, 1] : Vector 3) := by
    ext i
    fin_cases i <;> simp [twistFrame, radial, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      <;> nlinarith [Real.sin_sq_add_cos_sq a]
  rw [spatialTraction, conjugate, ← Matrix.mulVec_mulVec, hn, ← Matrix.mulVec_mulVec]
  ext i
  fin_cases i <;> simp [twistFrame, twistComponents, radial, Matrix.mulVec, dotProduct,
    Fin.sum_univ_three, mul_comm]

theorem twist_end_traction (a γ q : ℝ) (w : Vector 3) :
    spatialTraction (conjugate (twistFrame a) (twistComponents w γ q)) axial =
      (2 * (w 0 + w 1) * γ) • circumferential a + (q - 2 * w 1 * γ^2) • axial := by
  rw [spatialTraction, conjugate, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  ext i
  fin_cases i <;> simp [twistFrame, twistComponents, axial, circumferential,
    Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

end LeanSolid.ContinuumMechanics.Hyperelasticity
