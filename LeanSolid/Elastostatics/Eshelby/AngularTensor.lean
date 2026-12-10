module

public import LeanSolid.Elastostatics.Eshelby.Ellipsoid
public import LeanSolid.Constitutive.LinearElasticity.Lame
public import LeanSolid.ContinuumMechanics.Spherical.Frame
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-! # Angular integrals for isotropic ellipsoidal inclusions

The change of variables to the unit ball transforms a unit direction `n`
to `ξᵢ = nᵢ / aᵢ`. The inverse acoustic matrix acts on the polarization
traction `τ ξ`. Symmetrizing the displacement gradient and integrating over
unit directions yields the candidate interior strain operator.

Reference: Parnell, *The Hill and Eshelby tensors for ellipsoidal
inhomogeneities in the Newtonian potential problem and linear elastostatics*,
https://arxiv.org/abs/1507.07165, appendix A.
-/

@[expose] public section

namespace LeanSolid.Elastostatics.Eshelby

open LeanSolid.Math

/-- A unit direction in polar and azimuthal angles, in the principal frame. -/
noncomputable def sphereDirection (θ φ : ℝ) : Vector 3 :=
  ContinuumMechanics.Spherical.radial θ φ

theorem sphereDirection_sq_sum (θ φ : ℝ) : ∑ i, (sphereDirection θ φ i) ^ 2 = 1 := by
  rw [Fin.sum_univ_three]
  change (Real.sin θ * Real.cos φ) ^ 2 + (Real.sin θ * Real.sin φ) ^ 2 +
    Real.cos θ ^ 2 = 1
  calc
    _ = Real.sin θ ^ 2 * (Real.sin φ ^ 2 + Real.cos φ ^ 2) + Real.cos θ ^ 2 := by ring
    _ = 1 := by rw [Real.sin_sq_add_cos_sq, mul_one, Real.sin_sq_add_cos_sq]

/-- The reciprocal dilation of an angular direction in principal coordinates. -/
noncomputable def Ellipsoid.scaledDirection (e : Ellipsoid) (θ φ : ℝ) : Vector 3 :=
  fun i => sphereDirection θ φ i / e.semiaxis i

theorem continuous_scaledDirection (e : Ellipsoid) (i : Fin 3) :
    Continuous (fun p : ℝ × ℝ => e.scaledDirection p.1 p.2 i) := by
  fin_cases i <;> simp only [Ellipsoid.scaledDirection, sphereDirection,
    ContinuumMechanics.Spherical.radial] <;> fun_prop

theorem scaledDirection_dot_self_ne_zero (e : Ellipsoid) (θ φ : ℝ) :
    e.scaledDirection θ φ ⬝ᵥ e.scaledDirection θ φ ≠ 0 := by
  intro h
  have hz : ∑ i, (e.scaledDirection θ φ i) ^ 2 = 0 := by
    simpa only [dotProduct, pow_two] using h
  have hs := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
    sq_nonneg (e.scaledDirection θ φ i))).mp hz
  have hn (i : Fin 3) : sphereDirection θ φ i = 0 := by
    have hval : e.scaledDirection θ φ i = 0 := by
      simpa using hs i (Finset.mem_univ i)
    exact (div_eq_zero_iff.mp hval).resolve_right (e.semiaxis_pos i).ne'
  simpa only [hn, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero, zero_ne_one]
    using sphereDirection_sq_sum θ φ

/-- Angular average with the surface element of the unit sphere. -/
noncomputable def angularAverage (f : ℝ → ℝ → ℝ) : ℝ :=
  (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi), f θ φ * Real.sin θ) /
    (4 * Real.pi)

theorem angularAverage_mul_const (f : ℝ → ℝ → ℝ) (c : ℝ) :
    angularAverage (fun θ φ => f θ φ * c) = angularAverage f * c := by
  unfold angularAverage
  simp_rw [mul_right_comm _ c _, intervalIntegral.integral_mul_const]
  ring

theorem angularAverage_finsetSum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ → ℝ)
    (hf : ∀ i ∈ s, Continuous (Function.uncurry (f i))) :
    angularAverage (fun θ φ => ∑ i ∈ s, f i θ φ) = ∑ i ∈ s, angularAverage (f i) := by
  have hweighted : ∀ i ∈ s,
      Continuous (fun p : ℝ × ℝ => f i p.1 p.2 * Real.sin p.1) :=
    fun i hi => (hf i hi).mul (Real.continuous_sin.comp continuous_fst)
  have hinner θ : (∫ φ in (0 : ℝ)..(2 * Real.pi), (∑ i ∈ s, f i θ φ) * Real.sin θ) =
      ∑ i ∈ s, ∫ φ in (0 : ℝ)..(2 * Real.pi), f i θ φ * Real.sin θ := by
    simp_rw [Finset.sum_mul]
    exact intervalIntegral.integral_finsetSum fun i hi =>
      ((hweighted i hi).comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  have houter : ∀ i ∈ s, Continuous (fun θ =>
      ∫ φ in (0 : ℝ)..(2 * Real.pi), f i θ φ * Real.sin θ) := fun i hi =>
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (hweighted i hi) _ _
  unfold angularAverage
  simp_rw [hinner]
  rw [intervalIntegral.integral_finsetSum (fun i hi => (houter i hi).intervalIntegrable _ _),
    Finset.sum_div]

/-- The isotropic acoustic matrix for the Fourier direction `ξ`. -/
noncomputable def acoustic (lam mu : ℝ) (ξ : Vector 3) : Tensor 3 :=
  let q := ξ ⬝ᵥ ξ
  (mu * q) • (1 : Tensor 3) + (lam + mu) • Matrix.vecMulVec ξ ξ

/-- The acoustic symbol is the contraction of the isotropic stress response
to the symmetric gradient of a plane-wave displacement. -/
theorem stress_symPart_mulVec_eq_acoustic (lam mu : ℝ) (v ξ : Vector 3) :
    (LinearElasticity.stress lam mu (symPart (Matrix.vecMulVec v ξ))).mulVec ξ =
      (acoustic lam mu ξ).mulVec v := by
  funext i
  simp only [LinearElasticity.stress, symPart, acoustic, Matrix.transpose_vecMulVec,
    Matrix.trace_smul, Matrix.trace_add, Matrix.trace_vecMulVec, Matrix.add_mulVec,
    Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.vecMulVec_mulVec, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, op_smul_eq_mul]
  rw [dotProduct_comm v ξ]
  ring

/-- The inverse of `μ |ξ|² I + (λ + μ) ξ ⊗ ξ` for a nonzero real direction
and positive shear and bulk moduli. -/
noncomputable def inverseAcoustic (lam mu : ℝ) (ξ : Vector 3) : Tensor 3 :=
  let q := ξ ⬝ᵥ ξ
  (mu * q)⁻¹ • (1 : Tensor 3) -
    ((lam + mu) / (mu * (lam + 2 * mu) * q ^ 2)) • Matrix.vecMulVec ξ ξ

theorem continuous_inverseAcoustic_scaledDirection (e : Ellipsoid) (lam mu : ℝ)
    (hμ : mu ≠ 0) (hLong : lam + 2 * mu ≠ 0) (j k : Fin 3) :
    Continuous (fun p : ℝ × ℝ => inverseAcoustic lam mu (e.scaledDirection p.1 p.2) j k) := by
  let ξ (p : ℝ × ℝ) := e.scaledDirection p.1 p.2
  let q (p : ℝ × ℝ) := ξ p ⬝ᵥ ξ p
  have hξ (i : Fin 3) : Continuous (fun p => ξ p i) := continuous_scaledDirection e i
  have hq : Continuous q := continuous_finsetSum _ fun i _ => (hξ i).mul (hξ i)
  have hq₀ (p : ℝ × ℝ) : q p ≠ 0 := scaledDirection_dot_self_ne_zero e p.1 p.2
  change Continuous (fun p => (mu * q p)⁻¹ * (1 : Tensor 3) j k -
    ((lam + mu) / (mu * (lam + 2 * mu) * q p ^ 2)) * (ξ p j * ξ p k))
  exact (((continuous_const.mul hq).inv₀ fun p => mul_ne_zero hμ (hq₀ p)).mul
    continuous_const).sub ((continuous_const.div (continuous_const.mul (hq.pow 2))
      fun p => mul_ne_zero (mul_ne_zero hμ hLong) (pow_ne_zero _ (hq₀ p))).mul
      ((hξ j).mul (hξ k)))

theorem acoustic_mul_inverseAcoustic (lam mu : ℝ) (ξ : Vector 3)
    (hμ : mu ≠ 0) (hlong : lam + 2 * mu ≠ 0) (hξ : ξ ⬝ᵥ ξ ≠ 0) :
    acoustic lam mu ξ * inverseAcoustic lam mu ξ = 1 := by
  let q := ξ ⬝ᵥ ξ
  let R := Matrix.vecMulVec ξ ξ
  have hq : q ≠ 0 := hξ
  have hR : R * R = q • R := by
    dsimp [R, q]
    rw [Matrix.vecMulVec_mul_vecMulVec, Matrix.vecMulVec_smul]
  let b := (lam + mu) / (mu * (lam + 2 * mu) * q ^ 2)
  change ((mu * q) • (1 : Tensor 3) + (lam + mu) • R) *
    ((mu * q)⁻¹ • (1 : Tensor 3) - b • R) = 1
  simp only [mul_sub, add_mul, smul_mul_assoc, mul_smul_comm, mul_one,
    one_mul, hR, smul_smul, smul_add]
  have hmain : (mu * q)⁻¹ * (mu * q) = 1 := inv_mul_cancel₀ (mul_ne_zero hμ hq)
  have hcoeff : (mu * q)⁻¹ * (lam + mu) = b * (mu * q) + b * ((lam + mu) * q) := by
    have hlong' : lam + mu * 2 ≠ 0 := by simpa [mul_comm] using hlong
    dsimp [b]
    field_simp [hμ, hlong, hlong', hq]
    ring
  rw [← add_mul lam mu q, hmain, hcoeff, one_smul, add_smul]
  abel

/-- Inverse acoustic matrices have degree minus two under frequency scaling. -/
theorem inverseAcoustic_smul (lam mu c : ℝ) (ξ : Vector 3) (hc : c ≠ 0) (hμ : mu ≠ 0)
    (hLong : lam + 2 * mu ≠ 0) (hξ : ξ ⬝ᵥ ξ ≠ 0) :
    inverseAcoustic lam mu (c • ξ) = (c ^ 2)⁻¹ • inverseAcoustic lam mu ξ := by
  let q := ξ ⬝ᵥ ξ
  have hq : q ≠ 0 := hξ
  have hdot : (c • ξ) ⬝ᵥ (c • ξ) = c ^ 2 * q := by
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    change c * (c * q) = c ^ 2 * q
    ring
  have hid : (mu * (c ^ 2 * q))⁻¹ = (c ^ 2)⁻¹ * (mu * q)⁻¹ := by
    field_simp [hc, hμ, hq]
  have hcoeff : ((lam + mu) / (mu * (lam + 2 * mu) * (c ^ 2 * q) ^ 2)) * (c * c) =
      (c ^ 2)⁻¹ * ((lam + mu) / (mu * (lam + 2 * mu) * q ^ 2)) := by
    have hLong' : lam + mu * 2 ≠ 0 := by simpa [mul_comm] using hLong
    field_simp [hc, hμ, hq, hLong, hLong']
  unfold inverseAcoustic
  rw [hdot, Matrix.smul_vecMulVec, Matrix.vecMulVec_smul, smul_sub]
  simp only [smul_smul, hid, hcoeff]
  rfl

/-- Angular kernel taking polarization stress component `(k,l)` to the
displacement-gradient component `(j,i)` in the linear interior branch. -/
noncomputable def angularGradientKernel (e : Ellipsoid) (lam mu : ℝ)
    (j i k l : Fin 3) (θ φ : ℝ) : ℝ :=
  let ξ := e.scaledDirection θ φ
  inverseAcoustic lam mu ξ j k * ξ l * ξ i

theorem continuous_angularGradientKernel (e : Ellipsoid) (lam mu : ℝ)
    (hμ : mu ≠ 0) (hLong : lam + 2 * mu ≠ 0) (j i k l : Fin 3) :
    Continuous (Function.uncurry (angularGradientKernel e lam mu j i k l)) :=
  ((continuous_inverseAcoustic_scaledDirection e lam mu hμ hLong j k).mul
    (continuous_scaledDirection e l)).mul (continuous_scaledDirection e i)

/-- Angular integral for the Hill tensor component taking polarization
stress component `(k,l)` to total strain component `(i,j)`. -/
noncomputable def hillComponent (e : Ellipsoid) (lam mu : ℝ) (i j k l : Fin 3) : ℝ :=
  (angularAverage (angularGradientKernel e lam mu i j k l) +
    angularAverage (angularGradientKernel e lam mu j i k l)) / 2

/-- Contraction of the integrated Hill tensor against the polarization stress. -/
noncomputable def angularHill (e : Ellipsoid) (lam mu : ℝ) : Tensor 3 →ₗ[ℝ] Tensor 3 where
  toFun τ := Matrix.of fun i j => ∑ k, ∑ l, hillComponent e lam mu i j k l * τ k l
  map_add' τ σ := by
    ext i j
    simp only [Matrix.of_apply, Matrix.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c τ := by
    ext i j
    simp only [RingHom.id_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.mul_sum, mul_left_comm]

/-- The angular integral expression for the map from uniform eigenstrain to
interior total strain. The Hill tensor acts on its isotropic polarization stress. -/
noncomputable def angularEshelby (e : Ellipsoid) (lam mu : ℝ) : Tensor 3 →ₗ[ℝ] Tensor 3 :=
  (angularHill e lam mu).comp (LinearElasticity.stiffness 3 lam mu)

end LeanSolid.Elastostatics.Eshelby
