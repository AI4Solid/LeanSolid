module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import LeanSolid.Elastostatics.Eshelby.AngularTensor
public import LeanSolid.Elastostatics.Eshelby.PlanarGaussian
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

/-! # Kelvin's displacement kernel for isotropic elastostatics -/

@[expose] public section

namespace LeanSolid.Elastostatics.Eshelby

open scoped InnerProductSpace

local notation "E" => EuclideanSpace ℝ (Fin 3)

open LeanSolid.Math

/-- Multiplication by squared frequency removes the singular size of the
inverse acoustic symbol, uniformly over directions. -/
theorem norm_dot_mul_inverseAcoustic_le (lam mu : ℝ) (hμ : mu ≠ 0)
    (ξ : Vector 3) (j k : Fin 3) :
    ‖(ξ ⬝ᵥ ξ) * inverseAcoustic lam mu ξ j k‖ ≤
      |mu⁻¹| + |(lam + mu) / (mu * (lam + 2 * mu))| := by
  let q := ξ ⬝ᵥ ξ
  let C := (lam + mu) / (mu * (lam + 2 * mu))
  have hq : q = ∑ i, ξ i ^ 2 := by simp only [q, dotProduct, pow_two]
  have hqi (i : Fin 3) : ξ i ^ 2 ≤ q := by
    rw [hq]
    exact Finset.single_le_sum (fun i _ => sq_nonneg (ξ i)) (Finset.mem_univ i)
  by_cases hz : q = 0
  · change ‖q * _‖ ≤ |mu⁻¹| + |C|
    rw [hz, zero_mul, norm_zero]
    positivity
  have hp : 0 < q := lt_of_le_of_ne ((sq_nonneg (ξ j)).trans (hqi j)) (Ne.symm hz)
  have habs : |ξ j * ξ k / q| ≤ 1 := by
    rw [abs_div, abs_of_pos hp, div_le_one hp, abs_mul]
    nlinarith [sq_nonneg (|ξ j| - |ξ k|), sq_abs (ξ j), sq_abs (ξ k), hqi j, hqi k]
  have he : q * inverseAcoustic lam mu ξ j k =
      mu⁻¹ * (if j = k then 1 else 0) - C * (ξ j * ξ k / q) := by
    simp only [inverseAcoustic, Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
      smul_eq_mul, Matrix.one_apply]
    change q * ((mu * q)⁻¹ * _ - (lam + mu) / (mu * (lam + 2 * mu) * q ^ 2) * _) = _
    dsimp only [C]
    field_simp [hμ, hz]
  rw [he, Real.norm_eq_abs]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    split <;> simp
  · rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg C) habs

/-- Change of planar coordinates in the inverse acoustic circle integral.
The embedding uses orthonormal coordinates in the physical plane. -/
theorem angularIntegral_inverseAcoustic_linearEquiv (lam mu : ℝ) (hμ : mu ≠ 0)
    (hLong : lam + 2 * mu ≠ 0) (j k : Fin 3)
    (J : (ℝ × ℝ) →L[ℝ] E) (hJ : ∀ p, (J p).ofLp ⬝ᵥ (J p).ofLp = p.1 ^ 2 + p.2 ^ 2)
    (L : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)) :
    (∫ φ in (0 : ℝ)..(2 * Real.pi), inverseAcoustic lam mu
      (J (Real.cos φ, Real.sin φ)).ofLp j k) = |L.toContinuousLinearMap.det| *
      (∫ φ in (0 : ℝ)..(2 * Real.pi), inverseAcoustic lam mu
        (J (L (Real.cos φ, Real.sin φ))).ofLp j k) := by
  let f (p : ℝ × ℝ) := inverseAcoustic lam mu (J p).ofLp j k
  have hf : Measurable f := by
    have hcoord (i : Fin 3) : Continuous (fun p => J p i) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp J.continuous
    have hq : Continuous (fun p => p.1 ^ 2 + p.2 ^ 2 : ℝ × ℝ → ℝ) :=
      (continuous_fst.pow 2).add (continuous_snd.pow 2)
    dsimp only [f, inverseAcoustic, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, smul_eq_mul]
    simp_rw [hJ]
    fun_prop
  have hperiod (g : ℝ × ℝ → ℝ) :
      Function.Periodic (fun φ => g (Real.cos φ, Real.sin φ)) (2 * Real.pi) := by
    intro φ
    simp only [Real.cos_add_two_pi, Real.sin_add_two_pi]
  change (∫ φ in (0 : ℝ)..(2 * Real.pi), f (Real.cos φ, Real.sin φ)) =
    |L.toContinuousLinearMap.det| *
      (∫ φ in (0 : ℝ)..(2 * Real.pi), (f ∘ L) (Real.cos φ, Real.sin φ))
  rw [← integral_polarAngle_eq_azimuth _ (hperiod f),
    ← integral_polarAngle_eq_azimuth _ (hperiod (f ∘ L))]
  refine angularIntegral_homogeneous_negTwo L f hf ?_
    (M := |mu⁻¹| + |(lam + mu) / (mu * (lam + 2 * mu))|) ?_
  · intro r hr p
    by_cases hp : p = 0
    · simp [hp, f, inverseAcoustic]
    have hq : (J p).ofLp ⬝ᵥ (J p).ofLp ≠ 0 := by
      rw [hJ]
      intro h
      apply hp
      apply Prod.ext <;> change _ = (0 : ℝ) <;> nlinarith [sq_nonneg p.1, sq_nonneg p.2]
    dsimp only [f]
    rw [map_smul]
    have he := congrArg (fun M : Tensor 3 => M j k)
      (inverseAcoustic_smul lam mu r (J p).ofLp hr.ne' hμ hLong hq)
    exact he
  · intro p
    rw [← hJ]
    exact norm_dot_mul_inverseAcoustic_le lam mu hμ (J p).ofLp j k

/-- The second moment on a full circle in a plane spanned by two vectors.
The four scalars are their components in the two coordinates being paired. -/
theorem integral_equatorial_components (a b c d : ℝ) :
    (∫ φ in (0 : ℝ)..(2 * Real.pi),
      (a * Real.cos φ + b * Real.sin φ) * (c * Real.cos φ + d * Real.sin φ)) =
      Real.pi * (a * c + b * d) := by
  have he (φ : ℝ) :
      (a * Real.cos φ + b * Real.sin φ) * (c * Real.cos φ + d * Real.sin φ) =
        a * c * Real.cos φ ^ 2 + b * d * Real.sin φ ^ 2 +
          (a * d + b * c) * (Real.sin φ * Real.cos φ) := by ring
  have hi (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g) :
      (∫ φ in (0 : ℝ)..(2 * Real.pi), f φ + g φ) =
        (∫ φ in (0 : ℝ)..(2 * Real.pi), f φ) + (∫ φ in (0 : ℝ)..(2 * Real.pi), g φ) :=
    intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)
  simp_rw [he]
  rw [hi _ _ (by fun_prop) (by fun_prop), hi _ _ (by fun_prop) (by fun_prop)]
  simp only [intervalIntegral.integral_const_mul, integral_cos_sq, integral_sin_sq,
    integral_sin_mul_cos₁, Real.sin_zero, Real.sin_two_pi, mul_zero, zero_mul,
    sub_zero, add_zero, zero_add, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div]
  ring

/-- Cartesian component of the three-dimensional Kelvin displacement kernel. -/
noncomputable def kelvinKernel (lam mu : ℝ) (x : E) (j k : Fin 3) : ℝ :=
  ((lam + 3 * mu) * (if j = k then 1 else 0) / ‖x‖ +
    (lam + mu) * (x j * x k / ‖x‖ ^ 3)) /
    (8 * Real.pi * mu * (lam + 2 * mu))

/-- The Kelvin kernel has degree minus one in its separation vector. -/
theorem kelvinKernel_smul (lam mu r : ℝ) (hr : 0 < r) (x : E) (j k : Fin 3) :
    kelvinKernel lam mu (r • x) j k = r⁻¹ * kelvinKernel lam mu x j k := by
  have hn : ‖r • x‖ = r * ‖x‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
  unfold kelvinKernel
  rw [hn]
  change (((lam + 3 * mu) * (if j = k then 1 else 0) / (r * ‖x‖) +
    (lam + mu) * ((r * x j) * (r * x k) / (r * ‖x‖) ^ 3)) /
    (8 * Real.pi * mu * (lam + 2 * mu))) = _
  rw [mul_pow]
  simp only [div_eq_mul_inv, mul_inv_rev]
  have h : r * r * (r ^ 3)⁻¹ = r⁻¹ := by field_simp [hr.ne']
  calc
    _ = r⁻¹ * (((lam + 3 * mu) * (if j = k then 1 else 0) * ‖x‖⁻¹ +
        (lam + mu) * (x j * x k * (‖x‖ ^ 3)⁻¹)) *
        ((lam + 2 * mu)⁻¹ * mu⁻¹ * Real.pi⁻¹ * (8 : ℝ)⁻¹)) := by
      rw [← h]
      ring
    _ = _ := by ring

/-- The inverse acoustic symbol on a physical unit equator integrates to the
Kelvin kernel at its unit normal, with the Fourier normalization `8π²`. -/
theorem integral_inverseAcoustic_equator (lam mu : ℝ) (hμ : mu ≠ 0)
    (hLong : lam + 2 * mu ≠ 0) (a b : Vector 3) (n : E) (hn : ‖n‖ = 1)
    (j k : Fin 3) (hframe : a j * a k + b j * b k = (if j = k then 1 else 0) - n j * n k)
    (hunit : ∀ φ : ℝ, let ξ : Vector 3 := fun i => a i * Real.cos φ + b i * Real.sin φ
      ξ ⬝ᵥ ξ = 1) :
    (∫ φ in (0 : ℝ)..(2 * Real.pi), inverseAcoustic lam mu
      (fun i => a i * Real.cos φ + b i * Real.sin φ) j k) =
      (8 * Real.pi ^ 2) * kelvinKernel lam mu n j k := by
  let δ : ℝ := if j = k then 1 else 0
  let P (φ : ℝ) := (a j * Real.cos φ + b j * Real.sin φ) *
    (a k * Real.cos φ + b k * Real.sin φ)
  let C := (lam + mu) / (mu * (lam + 2 * mu))
  have he (φ : ℝ) : inverseAcoustic lam mu
      (fun i => a i * Real.cos φ + b i * Real.sin φ) j k = mu⁻¹ * δ - C * P φ := by
    simp [inverseAcoustic, hunit φ, Matrix.one_apply, Matrix.vecMulVec, δ, C, P]
  have hP : Continuous P := by dsimp [P]; fun_prop
  have hm : (∫ φ in (0 : ℝ)..(2 * Real.pi), P φ) = Real.pi * (δ - n j * n k) := by
    exact (integral_equatorial_components (a j) (b j) (a k) (b k)).trans (congrArg _ hframe)
  simp_rw [he]
  have hconst : IntervalIntegrable (fun _ : ℝ => mu⁻¹ * δ) MeasureTheory.volume 0 (2 * Real.pi) :=
    continuous_const.intervalIntegrable _ _
  have hmul : IntervalIntegrable (fun φ => C * P φ) MeasureTheory.volume 0 (2 * Real.pi) :=
    (continuous_const.mul hP).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub hconst hmul,
    intervalIntegral.integral_const_mul (r := C), hm]
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, kelvinKernel, hn, one_pow, div_one]
  change 2 * Real.pi * (mu⁻¹ * δ) - C * (Real.pi * (δ - n j * n k)) = _
  dsimp only [C]
  field_simp [hμ, hLong, Real.pi_ne_zero]
  ring

/-- Equatorial averaging in an orthonormal Cartesian frame, with the third
basis vector as the plane normal. -/
theorem integral_inverseAcoustic_orthonormalEquator (lam mu : ℝ) (hμ : mu ≠ 0)
    (hLong : lam + 2 * mu ≠ 0) (B : OrthonormalBasis (Fin 3) ℝ E) (j k : Fin 3) :
    (∫ φ in (0 : ℝ)..(2 * Real.pi), inverseAcoustic lam mu
      (fun i => B 0 i * Real.cos φ + B 1 i * Real.sin φ) j k) =
      (8 * Real.pi ^ 2) * kelvinKernel lam mu (B 2) j k := by
  refine integral_inverseAcoustic_equator lam mu hμ hLong (B 0).ofLp (B 1).ofLp
    (B 2) (B.norm_eq_one 2) j k ?_ ?_
  · let C := EuclideanSpace.basisFun (Fin 3) ℝ
    have h := B.sum_inner_mul_inner (C j) (C k)
    have hC : ⟪C j, C k⟫_ℝ = if j = k then 1 else 0 :=
      (orthonormal_iff_ite.mp C.orthonormal) j k
    rw [hC, Fin.sum_univ_three] at h
    simp only [C, EuclideanSpace.basisFun_inner, EuclideanSpace.inner_basisFun_real] at h
    exact eq_sub_of_add_eq h
  · intro φ
    let z : E := Real.cos φ • B 0 + Real.sin φ • B 1
    have hz (i : Fin 3) : z i = B 0 i * Real.cos φ + B 1 i * Real.sin φ := by
      change Real.cos φ * B 0 i + Real.sin φ * B 1 i = _
      ring
    have horth : ⟪B 0, B 1⟫_ℝ = 0 := B.orthonormal.inner_eq_zero (by decide)
    have horth' : ⟪B 1, B 0⟫_ℝ = 0 := by rwa [real_inner_comm]
    have hh : ⟪z, z⟫_ℝ = 1 := by
      simp only [z, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        horth, horth', mul_zero, zero_add, add_zero, real_inner_self_eq_norm_sq,
        norm_smul, B.norm_eq_one, mul_one, Real.norm_eq_abs, sq_abs]
      rw [add_comm, Real.sin_sq_add_cos_sq]
    rw [real_inner_self_eq_norm_sq, EuclideanSpace.real_norm_sq_eq] at hh
    simpa only [hz, dotProduct, pow_two] using hh

/-- Synthesis of physical plane vectors from the first two coordinates of
an orthonormal frame. -/
noncomputable def equatorEmbedding (B : OrthonormalBasis (Fin 3) ℝ E) : (ℝ × ℝ) →L[ℝ] E :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (B 0) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (B 1)

theorem equatorEmbedding_dot_self (B : OrthonormalBasis (Fin 3) ℝ E) (p : ℝ × ℝ) :
    (equatorEmbedding B p).ofLp ⬝ᵥ (equatorEmbedding B p).ofLp = p.1 ^ 2 + p.2 ^ 2 := by
  let z := equatorEmbedding B p
  have hz : z = p.1 • B 0 + p.2 • B 1 := rfl
  have horth : ⟪B 0, B 1⟫_ℝ = 0 := B.orthonormal.inner_eq_zero (by decide)
  have horth' : ⟪B 1, B 0⟫_ℝ = 0 := by rwa [real_inner_comm]
  have hh : ⟪z, z⟫_ℝ = p.1 ^ 2 + p.2 ^ 2 := by
    simp only [hz, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      horth, horth', mul_zero, zero_add, add_zero, real_inner_self_eq_norm_sq,
      norm_smul, B.norm_eq_one, mul_one, Real.norm_eq_abs, sq_abs]
  rw [real_inner_self_eq_norm_sq, EuclideanSpace.real_norm_sq_eq] at hh
  simpa only [dotProduct, pow_two] using hh

/-- The Kelvin value of the inverse acoustic circle integral in any
invertible linear coordinates on its physical plane. -/
theorem integral_inverseAcoustic_equatorEmbedding_linearEquiv (lam mu : ℝ) (hμ : mu ≠ 0)
    (hLong : lam + 2 * mu ≠ 0) (B : OrthonormalBasis (Fin 3) ℝ E)
    (L : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)) (j k : Fin 3) :
    |L.toContinuousLinearMap.det| * (∫ φ in (0 : ℝ)..(2 * Real.pi), inverseAcoustic lam mu
      (equatorEmbedding B (L (Real.cos φ, Real.sin φ))).ofLp j k) =
      (8 * Real.pi ^ 2) * kelvinKernel lam mu (B 2) j k := by
  rw [← angularIntegral_inverseAcoustic_linearEquiv lam mu hμ hLong j k _
    (equatorEmbedding_dot_self B) L]
  have he (φ : ℝ) : (equatorEmbedding B (Real.cos φ, Real.sin φ)).ofLp =
      fun i => B 0 i * Real.cos φ + B 1 i * Real.sin φ := by
    funext i
    change Real.cos φ * B 0 i + Real.sin φ * B 1 i = _
    ring
  simp_rw [he]
  exact integral_inverseAcoustic_orthonormalEquator lam mu hμ hLong B j k

/-- The physical equator expressed in the polar-angle convention of the
Eshelby displacement integral. -/
theorem integral_inverseAcoustic_polarEquator (lam mu : ℝ) (hμ : mu ≠ 0)
    (hLong : lam + 2 * mu ≠ 0) (T : E ≃ₗᵢ[ℝ] E) (j k : Fin 3) :
    (∫ φ in (0 : ℝ)..(2 * Real.pi), inverseAcoustic lam mu
      (T (WithLp.toLp 2 (sphereDirection (Real.pi / 2) φ))).ofLp j k) =
      (8 * Real.pi ^ 2) * kelvinKernel lam mu
        (T (WithLp.toLp 2 (sphereDirection 0 0))) j k := by
  let C := EuclideanSpace.basisFun (Fin 3) ℝ
  let B := C.map T
  have hp : (WithLp.toLp 2 (sphereDirection 0 0) : E) = C 2 := by
    apply WithLp.ofLp_injective 2
    funext i
    fin_cases i <;> simp [C, EuclideanSpace.basisFun_apply, sphereDirection,
      ContinuumMechanics.Spherical.radial, EuclideanSpace.single]
  have he (φ : ℝ) : (WithLp.toLp 2 (sphereDirection (Real.pi / 2) φ) : E) =
      Real.cos φ • C 0 + Real.sin φ • C 1 := by
    apply WithLp.ofLp_injective 2
    funext i
    fin_cases i <;> simp [C, EuclideanSpace.basisFun_apply, sphereDirection,
      ContinuumMechanics.Spherical.radial, EuclideanSpace.single]
  have hcoords (φ : ℝ) : (T (WithLp.toLp 2 (sphereDirection (Real.pi / 2) φ))).ofLp =
      fun i => B 0 i * Real.cos φ + B 1 i * Real.sin φ := by
    rw [he, map_add, map_smul, map_smul]
    funext i
    change Real.cos φ * B 0 i + Real.sin φ * B 1 i = _
    ring
  simp_rw [hp, hcoords]
  exact integral_inverseAcoustic_orthonormalEquator lam mu hμ hLong B j k

/-- Directional derivative of the Kelvin kernel at a nonzero separation. -/
theorem hasDerivAt_kelvinKernel (lam mu : ℝ) {x : E} (hx : x ≠ 0)
    (v : E) (j k : Fin 3) :
    HasDerivAt (fun t : ℝ => kelvinKernel lam mu (x + t • v) j k)
      (((lam + 3 * mu) * (if j = k then 1 else 0) * (-⟪x, v⟫_ℝ / ‖x‖ ^ 3) +
        (lam + mu) * ((v j * x k + x j * v k) / ‖x‖ ^ 3 -
          3 * x j * x k * ⟪x, v⟫_ℝ / ‖x‖ ^ 5)) /
        (8 * Real.pi * mu * (lam + 2 * mu))) 0 := by
  let path (t : ℝ) := x + t • v
  have hp : HasDerivAt path v 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    simp only [one_smul, id_eq] at h
    with_unfolding_all exact h
  have hr : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hn : HasDerivAt (fun t => ‖path t‖) (⟪x, v⟫_ℝ / ‖x‖) 0 := by
    have h := hp.norm_sq.sqrt (by simpa [path] using pow_ne_zero 2 hr)
    have he : (2 * ⟪x, v⟫_ℝ) / (2 * ‖x‖) = ⟪x, v⟫_ℝ / ‖x‖ := by
      field_simp
    simpa only [Real.sqrt_sq (norm_nonneg _), path, zero_smul, add_zero, he] using h
  have hc (i : Fin 3) : HasDerivAt (fun t => path t i) (v i) 0 := by
    have h := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt 0 hp
    with_unfolding_all exact h
  have hn₀ : ‖path 0‖ ≠ 0 := by simpa [path] using hr
  have h₁ := hn.inv hn₀
  have h₃ := (hn.pow 3).inv (pow_ne_zero 3 hn₀)
  have hprod := ((hc j).mul (hc k)).mul h₃
  have hsum := HasDerivAt.add (h₁.const_mul ((lam + 3 * mu) * (if j = k then 1 else 0)))
    (hprod.const_mul (lam + mu))
  have h := hsum.div_const (8 * Real.pi * mu * (lam + 2 * mu))
  convert h using 1
  · funext t
    simp only [kelvinKernel, path, Pi.add_apply, Pi.mul_apply, Pi.pow_apply, Pi.inv_apply,
      div_eq_mul_inv]
  · simp only [path, Pi.mul_apply, Pi.pow_apply, Pi.inv_apply, zero_smul, add_zero,
      Nat.cast_ofNat]
    congr 1
    field_simp
    ring

end LeanSolid.Elastostatics.Eshelby
