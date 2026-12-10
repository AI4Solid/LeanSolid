module

public import LeanSolid.Elastostatics.Eshelby.MovingEquator
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Kelvin representation of the ellipsoidal far-field coefficient -/

@[expose] public section

namespace LeanSolid.Elastostatics.Eshelby

open LeanSolid.Math Filter MeasureTheory
open scoped InnerProductSpace Topology

local notation "E" => EuclideanSpace ℝ (Fin 3)

/-- Inverse acoustic components are smooth away from the zero frequency. -/
theorem contDiffOn_inverseAcoustic_reciprocalDirection (e : Ellipsoid) (lam mu : ℝ)
    (hμ : mu ≠ 0) (hLong : lam + 2 * mu ≠ 0) (j k : Fin 3) :
    ContDiffOn ℝ 1 (fun z : E => inverseAcoustic lam mu (reciprocalDirection e z) j k)
      {z | z ≠ 0} := by
  let ξ := reciprocalDirection e
  let q (z : E) := ξ z ⬝ᵥ ξ z
  have hξ (i : Fin 3) : ContDiff ℝ 1 (fun z : E => ξ z i) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp (reciprocalDirectionMap e).contDiff)
  have hq : ContDiff ℝ 1 q := ContDiff.sum fun i _ => (hξ i).mul (hξ i)
  have hpos (z : E) (hz : z ≠ 0) : q z ≠ 0 := reciprocalDirection_dot_self_ne_zero e hz
  change ContDiffOn ℝ 1 (fun z : E => (mu * q z)⁻¹ * (1 : Tensor 3) j k -
    ((lam + mu) / (mu * (lam + 2 * mu) * q z ^ 2)) * (ξ z j * ξ z k)) _
  have hlin : ContDiffOn ℝ 1 (fun z : E => (mu * q z)⁻¹) {z | z ≠ 0} :=
    (contDiffOn_const.mul hq.contDiffOn).inv (fun z hz => mul_ne_zero hμ (hpos z hz))
  have hquad : ContDiffOn ℝ 1 (fun z : E => (lam + mu) / (mu * (lam + 2 * mu) * q z ^ 2))
      {z | z ≠ 0} := contDiffOn_const.div (contDiffOn_const.mul (hq.contDiffOn.pow 2))
        (fun z hz => mul_ne_zero (mul_ne_zero hμ hLong) (pow_ne_zero _ (hpos z hz)))
  exact (hlin.mul contDiffOn_const).sub (hquad.mul ((hξ j).contDiffOn.mul (hξ k).contDiffOn))

/-- The radius-weighted integral over the moving equator equals the Kelvin
kernel evaluated on the unnormalized physical observation line. -/
theorem radialWeighted_scaledEquator_eq_kelvin (e : Ellipsoid) (lam mu : ℝ)
    (hμ : mu ≠ 0) (hLong : lam + 2 * mu ≠ 0) (B : OrthonormalBasis (Fin 3) ℝ E)
    (v : E) (t : ℝ) (ht : B 2 + t • v ≠ 0) (j k : Fin 3) :
    (∫ φ in (0 : ℝ)..(2 * Real.pi), ‖B 2 + t • v‖⁻¹ * inverseAcoustic lam mu
      (reciprocalDirection e (equatorTransport (B 2) (observationNormal (B 2) v t)
        (equatorEmbedding B (Real.cos φ, Real.sin φ)))) j k) =
      (8 * Real.pi ^ 2) * (∏ i, e.semiaxis i) * kelvinKernel lam mu
        (WithLp.toLp 2 (physicalDirection e (B 2 + t • v).ofLp)) j k := by
  let p := B 2 + t • v
  let T := equatorTransport (B 2) (observationNormal (B 2) v t)
  have hu : ‖observationNormal (B 2) v t‖ = 1 :=
    norm_observationNormal (u := B 2) (v := v) (t := t) ht
  have hn : (B.map T) 2 = ‖p‖⁻¹ • p := by
    change equatorTransport (B 2) (observationNormal (B 2) v t) (B 2) =
      observationNormal (B 2) v t
    exact equatorTransport_normal _ _ ((B.norm_eq_one 2).trans hu.symm)
  have he (φ : ℝ) : equatorEmbedding (B.map T) (Real.cos φ, Real.sin φ) =
      T (equatorEmbedding B (Real.cos φ, Real.sin φ)) := by
    change Real.cos φ • T (B 0) + Real.sin φ • T (B 1) =
      T (Real.cos φ • B 0 + Real.sin φ • B 1)
    rw [map_add, map_smul, map_smul]
  have h := integral_inverseAcoustic_scaledEquator_eq_kelvin e lam mu hμ hLong (B.map T) j k
  rw [hn] at h
  simp_rw [he] at h
  have hs : (WithLp.toLp 2 (physicalDirection e (‖p‖⁻¹ • p).ofLp) : E) =
      ‖p‖⁻¹ • (WithLp.toLp 2 (physicalDirection e p.ofLp) : E) := by
    apply WithLp.ofLp_injective 2
    funext i
    change e.semiaxis i * (‖p‖⁻¹ * p i) = ‖p‖⁻¹ * (e.semiaxis i * p i)
    ring
  have hp := norm_pos_iff.mpr ht
  rw [hs, kelvinKernel_smul lam mu _ (inv_pos.mpr hp), inv_inv] at h
  change (∫ φ in (0 : ℝ)..(2 * Real.pi), ‖p‖⁻¹ * inverseAcoustic lam mu
    (reciprocalDirection e (T (equatorEmbedding B (Real.cos φ, Real.sin φ)))) j k) = _
  rw [intervalIntegral.integral_const_mul, h]
  rw [mul_left_comm ‖p‖⁻¹, ← mul_assoc ‖p‖⁻¹, inv_mul_cancel₀ hp.ne', one_mul]

/-- Differentiating the Kelvin representation converts a moving-equator
derivative into the derivative of the Cartesian Kelvin kernel. -/
theorem hasDerivAt_kelvin_eq_scaledEquator (e : Ellipsoid) (lam mu : ℝ)
    (hμ : mu ≠ 0) (hLong : lam + 2 * mu ≠ 0) (B : OrthonormalBasis (Fin 3) ℝ E)
    (v : E) (j k : Fin 3) :
    let z := fun φ : ℝ => equatorEmbedding B (Real.cos φ, Real.sin φ)
    let A := fun y : E => inverseAcoustic lam mu (reciprocalDirection e y) j k
    HasDerivAt (fun t : ℝ => (8 * Real.pi ^ 2) * (∏ i, e.semiaxis i) * kelvinKernel lam mu
      (WithLp.toLp 2 (physicalDirection e (B 2 + t • v).ofLp)) j k)
      (∫ φ in (0 : ℝ)..(2 * Real.pi),
        -(⟪B 2, v⟫_ℝ * A (z φ) + ⟪v, z φ⟫_ℝ * fderiv ℝ A (z φ) (B 2))) 0 := by
  intro z A
  have hz : ContDiff ℝ 1 z :=
    (equatorEmbedding B).contDiff.comp (Real.contDiff_cos.prodMk Real.contDiff_sin)
  have hz₀ (φ : ℝ) : z φ ≠ 0 := by
    have h := equatorEmbedding_dot_self B (Real.cos φ, Real.sin φ)
    change (z φ).ofLp ⬝ᵥ (z φ).ofLp = Real.cos φ ^ 2 + Real.sin φ ^ 2 at h
    rw [add_comm, Real.sin_sq_add_cos_sq] at h
    intro he
    simp [he] at h
  have horth (φ : ℝ) : ⟪B 2, z φ⟫_ℝ = 0 := by
    have h₀ : ⟪B 2, B 0⟫_ℝ = 0 := B.orthonormal.inner_eq_zero (by decide)
    have h₁ : ⟪B 2, B 1⟫_ℝ = 0 := B.orthonormal.inner_eq_zero (by decide)
    change ⟪B 2, Real.cos φ • B 0 + Real.sin φ • B 1⟫_ℝ = 0
    simp [inner_add_right, real_inner_smul_right, h₀, h₁]
  have h := hasDerivAt_radialWeighted_equatorIntegral (B 2) v (B.norm_eq_one 2) z hz hz₀ horth A
    (contDiffOn_inverseAcoustic_reciprocalDirection e lam mu hμ hLong j k)
  apply h.congr_of_eventuallyEq
  have hc : ContinuousAt (fun t : ℝ => B 2 + t • v) 0 :=
    continuousAt_const.add (continuousAt_id.smul continuousAt_const)
  have ho : IsOpen {x : E | x ≠ 0} := isClosed_singleton.isOpen_compl
  have hne : (fun t : ℝ => B 2 + t • v) 0 ∈ {x : E | x ≠ 0} := by
    change B 2 + (0 : ℝ) • v ≠ 0
    rw [zero_smul, add_zero]
    exact norm_ne_zero_iff.mp (by rw [B.norm_eq_one]; exact one_ne_zero)
  filter_upwards [hc (ho.mem_nhds hne)] with t ht
  exact (radialWeighted_scaledEquator_eq_kelvin e lam mu hμ hLong B v t ht j k).symm

/-- The `l`-th Cartesian derivative of the Kelvin component `j,k`. -/
noncomputable def kelvinPartial (lam mu : ℝ) (x : E) (j k l : Fin 3) : ℝ :=
  deriv (fun t : ℝ => kelvinKernel lam mu (x + t • EuclideanSpace.single l 1) j k) 0

/-- The Kelvin partial derivative in physical Cartesian components. -/
theorem kelvinPartial_eq (lam mu : ℝ) {x : E} (hx : x ≠ 0) (j k l : Fin 3) :
    kelvinPartial lam mu x j k l =
      (((lam + 3 * mu) * (if j = k then 1 else 0) * (-x l / ‖x‖ ^ 3) +
        (lam + mu) * (((if l = j then 1 else 0) * x k + x j * (if l = k then 1 else 0)) / ‖x‖ ^ 3 -
          3 * x j * x k * x l / ‖x‖ ^ 5)) /
        (8 * Real.pi * mu * (lam + 2 * mu))) := by
  have h := (hasDerivAt_kelvinKernel lam mu hx (EuclideanSpace.single l 1) j k).deriv
  have hcoord (i : Fin 3) : (EuclideanSpace.single l 1 : E) i = if l = i then 1 else 0 := by
    change (Pi.single l 1 : Vector 3) i = _
    by_cases hi : l = i
    · subst i
      simp
    · simp [hi]
  have hinner : ⟪x, EuclideanSpace.single l 1⟫_ℝ = x l := by
    rw [real_inner_comm (EuclideanSpace.single l 1) x, EuclideanSpace.inner_single_left]
    simp
  simpa only [kelvinPartial, hcoord, hinner] using h

/-- The equatorial integral of one polarized acoustic component equals the
negative Cartesian Kelvin derivative times the ellipsoid scaling factor. -/
theorem integral_fderiv_acousticPolarization_eq_kelvinPartial (e : Ellipsoid) (lam mu : ℝ)
    (hμ : mu ≠ 0) (hLong : lam + 2 * mu ≠ 0) (B : OrthonormalBasis (Fin 3) ℝ E)
    (j k l : Fin 3) :
    (∫ φ in (0 : ℝ)..(2 * Real.pi), fderiv ℝ (fun y : E =>
      inverseAcoustic lam mu (reciprocalDirection e y) j k * reciprocalDirection e y l)
      (equatorEmbedding B (Real.cos φ, Real.sin φ)) (B 2)) =
    -((8 * Real.pi ^ 2) * (∏ i, e.semiaxis i) * kelvinPartial lam mu
      (WithLp.toLp 2 (physicalDirection e (B 2).ofLp)) j k l) := by
  let u := B 2
  let v : E := (e.semiaxis l)⁻¹ • EuclideanSpace.single l 1
  let x : E := WithLp.toLp 2 (physicalDirection e u.ofLp)
  let z (φ : ℝ) := equatorEmbedding B (Real.cos φ, Real.sin φ)
  let A (y : E) := inverseAcoustic lam mu (reciprocalDirection e y) j k
  let R : E →L[ℝ] ℝ := (EuclideanSpace.proj (𝕜 := ℝ) l).comp (reciprocalDirectionMap e)
  let F := (8 * Real.pi ^ 2) * (∏ i, e.semiaxis i)
  have hv (y : E) : ⟪v, y⟫_ℝ = R y := by
    simp only [v, real_inner_smul_left, EuclideanSpace.inner_single_left, R,
      ContinuousLinearMap.comp_apply, map_one, one_mul]
    change (e.semiaxis l)⁻¹ * y l = y l / e.semiaxis l
    rw [div_eq_inv_mul]
  have ht (t : ℝ) : (WithLp.toLp 2 (physicalDirection e (u + t • v).ofLp) : E) =
      x + t • EuclideanSpace.single l 1 := by
    apply WithLp.ofLp_injective 2
    funext i
    change e.semiaxis i * (u i + t * ((e.semiaxis l)⁻¹ * (Pi.single l 1 : Vector 3) i)) =
      e.semiaxis i * u i + t * (Pi.single l 1 : Vector 3) i
    by_cases hi : i = l
    · subst i
      simp only [Pi.single_eq_same, mul_one, mul_add]
      field_simp [(e.semiaxis_pos l).ne']
    · rw [Pi.single_eq_of_ne hi]
      simp
  have hz₀ (φ : ℝ) : z φ ≠ 0 := by
    have h := equatorEmbedding_dot_self B (Real.cos φ, Real.sin φ)
    change (z φ).ofLp ⬝ᵥ (z φ).ofLp = Real.cos φ ^ 2 + Real.sin φ ^ 2 at h
    rw [add_comm, Real.sin_sq_add_cos_sq] at h
    intro he
    simp [he] at h
  have hopen : IsOpen {y : E | y ≠ 0} := isClosed_singleton.isOpen_compl
  have hprod (φ : ℝ) : fderiv ℝ (fun y : E => A y * R y) (z φ) u =
      R u * A (z φ) + R (z φ) * fderiv ℝ A (z φ) u := by
    have ha : DifferentiableAt ℝ A (z φ) :=
      ((contDiffOn_inverseAcoustic_reciprocalDirection e lam mu hμ hLong j k).contDiffAt
      (hopen.mem_nhds (hz₀ φ))).differentiableAt (by simp)
    have hp := (ha.hasFDerivAt.mul (R.hasFDerivAt (x := z φ))).fderiv
    change fderiv ℝ (fun y : E => A y * R y) (z φ) = _ at hp
    rw [hp]
    simp [mul_comm]
  have hd := (hasDerivAt_kelvin_eq_scaledEquator e lam mu hμ hLong B v j k).deriv
  change deriv (fun t : ℝ => F * kelvinKernel lam mu
    (WithLp.toLp 2 (physicalDirection e (u + t • v).ofLp)) j k) 0 =
    (∫ φ in (0 : ℝ)..(2 * Real.pi), -(⟪u, v⟫_ℝ * A (z φ) +
      ⟪v, z φ⟫_ℝ * fderiv ℝ A (z φ) u)) at hd
  have hpath : (fun t : ℝ => F * kelvinKernel lam mu
    (WithLp.toLp 2 (physicalDirection e (u + t • v).ofLp)) j k) =
    fun t => F * kelvinKernel lam mu (x + t • EuclideanSpace.single l 1) j k :=
    funext fun t => congrArg (fun y => F * kelvinKernel lam mu y j k) (ht t)
  rw [hpath] at hd
  rw [deriv_const_mul_field] at hd
  change F * kelvinPartial lam mu x j k l =
    (∫ φ in (0 : ℝ)..(2 * Real.pi), -(⟪u, v⟫_ℝ * A (z φ) +
      ⟪v, z φ⟫_ℝ * fderiv ℝ A (z φ) u)) at hd
  have he (φ : ℝ) : ⟪u, v⟫_ℝ * A (z φ) + ⟪v, z φ⟫_ℝ * fderiv ℝ A (z φ) u =
      fderiv ℝ (fun y : E => A y * R y) (z φ) u := by
    calc
      _ = R u * A (z φ) + R (z φ) * fderiv ℝ A (z φ) u := by
        rw [real_inner_comm v u, hv u, hv (z φ)]
      _ = _ := (hprod φ).symm
  have hi : (∫ φ in (0 : ℝ)..(2 * Real.pi), -(⟪u, v⟫_ℝ * A (z φ) +
      ⟪v, z φ⟫_ℝ * fderiv ℝ A (z φ) u)) =
      ∫ φ in (0 : ℝ)..(2 * Real.pi), -(fderiv ℝ (fun y : E => A y * R y) (z φ) u) :=
    intervalIntegral.integral_congr (fun φ _ => congrArg Neg.neg (he φ))
  rw [hi, intervalIntegral.integral_neg] at hd
  change (∫ φ in (0 : ℝ)..(2 * Real.pi), fderiv ℝ (fun y : E => A y * R y) (z φ) u) =
    -(F * kelvinPartial lam mu x j k l)
  rw [hd, neg_neg]

/-- The leading displacement on an ellipsoidal ray is the Kelvin dipole
of the constant polarization, with the ellipsoid's volume as its weight. -/
theorem tendsto_sq_mul_angularDisplacement_ray_eq_kelvin (e : Ellipsoid) (lam mu : ℝ)
    (τ : Tensor 3) (j : Fin 3) (hμ : mu ≠ 0) (hLong : lam + 2 * mu ≠ 0)
    (u : E) (hu : ‖u‖ = 1) :
    Tendsto (fun r : ℝ => r ^ 2 * angularDisplacement e lam mu τ (e.denormalized (r • u.ofLp)) j)
      atTop (𝓝 (-(4 * Real.pi / 3 * ∏ i, e.semiaxis i) *
        ∑ k, ∑ l, τ k l * kelvinPartial lam mu
          (WithLp.toLp 2 (physicalDirection e u.ofLp)) j k l)) := by
  obtain ⟨T, hT⟩ := exists_polarFrame u hu
  let C := EuclideanSpace.basisFun (Fin 3) ℝ
  let B := C.map T
  have hp : (WithLp.toLp 2 (sphereDirection 0 0) : E) = C 2 := by
    apply WithLp.ofLp_injective 2
    funext i
    fin_cases i <;> simp [C, EuclideanSpace.basisFun_apply, sphereDirection,
      ContinuumMechanics.Spherical.radial, EuclideanSpace.single]
  have hB : B 2 = u := by
    change T (C 2) = u
    rwa [hp] at hT
  let z (φ : ℝ) := equatorEmbedding B (Real.cos φ, Real.sin φ)
  have he (φ : ℝ) : (WithLp.toLp 2 (sphereDirection (Real.pi / 2) φ) : E) =
      Real.cos φ • C 0 + Real.sin φ • C 1 := by
    apply WithLp.ofLp_injective 2
    funext i
    fin_cases i <;> simp [C, EuclideanSpace.basisFun_apply, sphereDirection,
      ContinuumMechanics.Spherical.radial, EuclideanSpace.single]
  have hz (φ : ℝ) : T (WithLp.toLp 2 (sphereDirection (Real.pi / 2) φ)) = z φ := by
    rw [he, map_add, map_smul, map_smul]
    rfl
  let P (k l : Fin 3) (y : E) := inverseAcoustic lam mu (reciprocalDirection e y) j k *
    reciprocalDirection e y l
  let D (k l : Fin 3) (φ : ℝ) := fderiv ℝ (P k l) (z φ) u
  let coeff (k l : Fin 3) : ℝ := τ k l
  have ho : IsOpen {y : E | y ≠ 0} := isClosed_singleton.isOpen_compl
  have hP (k l : Fin 3) : ContDiffOn ℝ 1 (P k l) {y | y ≠ 0} :=
    (contDiffOn_inverseAcoustic_reciprocalDirection e lam mu hμ hLong j k).mul
      (((EuclideanSpace.proj (𝕜 := ℝ) l).comp (reciprocalDirectionMap e)).contDiff.contDiffOn)
  have hz₀ (φ : ℝ) : z φ ≠ 0 := by
    have h := equatorEmbedding_dot_self B (Real.cos φ, Real.sin φ)
    change (z φ).ofLp ⬝ᵥ (z φ).ofLp = Real.cos φ ^ 2 + Real.sin φ ^ 2 at h
    rw [add_comm, Real.sin_sq_add_cos_sq] at h
    intro hn
    simp [hn] at h
  have hD (k l : Fin 3) : Continuous (D k l) := by
    rw [← continuousOn_univ]
    have hZ : Continuous z :=
      (equatorEmbedding B).continuous.comp (Real.continuous_cos.prodMk Real.continuous_sin)
    exact ((hP k l).continuousOn_fderiv_of_isOpen ho le_rfl |>.comp hZ.continuousOn
      (fun φ _ => hz₀ φ)).clm_apply continuousOn_const
  have hs (φ : ℝ) : fderiv ℝ (fun y => directionResponse e lam mu τ y j) (z φ) u =
      ∑ k, ∑ l, τ k l * D k l φ := by
    have hd (k l : Fin 3) : DifferentiableAt ℝ (P k l) (z φ) :=
      ((hP k l).contDiffAt (ho.mem_nhds (hz₀ φ))).differentiableAt (by simp)
    let A (k l : Fin 3) (y : E) := coeff k l * P k l y
    let row (k : Fin 3) (y : E) := ∑ l, A k l y
    have hf : (fun y => directionResponse e lam mu τ y j) = fun y => ∑ k, row k y := by
      funext y
      unfold directionResponse
      refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun l _ => ?_))
      change _ = coeff k l * P k l y
      dsimp only [P, coeff]
      ring
    have hA (k l : Fin 3) : DifferentiableAt ℝ (A k l) (z φ) := (hd k l).const_mul _
    have hrow (k : Fin 3) : DifferentiableAt ℝ (row k) (z φ) :=
      DifferentiableAt.fun_sum fun l _ => hA k l
    rw [hf, fderiv_fun_sum (A := row) (fun k _ => hrow k), sum_apply]
    apply Finset.sum_congr rfl
    intro k _
    change fderiv ℝ (fun y => ∑ l, A k l y) (z φ) u = ∑ l, coeff k l * D k l φ
    rw [fderiv_fun_sum (A := A k) (fun l _ => hA k l), sum_apply]
    apply Finset.sum_congr rfl
    intro l _
    change fderiv ℝ (fun y => coeff k l * P k l y) (z φ) u = _
    rw [fderiv_const_mul (hd k l), smul_apply, smul_eq_mul]
  let W (k l : Fin 3) (φ : ℝ) := coeff k l * D k l φ
  let S (k : Fin 3) (φ : ℝ) := ∑ l, W k l φ
  have hi (k l : Fin 3) : IntervalIntegrable (W k l) volume 0 (2 * Real.pi) :=
    (continuous_const.mul (hD k l)).intervalIntegrable _ _
  have hIntegral : (∫ φ in (0 : ℝ)..(2 * Real.pi),
      fderiv ℝ (fun y => directionResponse e lam mu τ y j) (z φ) u) =
      ∑ k, ∑ l, τ k l * (∫ φ in (0 : ℝ)..(2 * Real.pi), D k l φ) := by
    have hsum (k : Fin 3) : IntervalIntegrable (S k) volume 0 (2 * Real.pi) :=
      IntervalIntegrable.sum Finset.univ fun l _ => hi k l
    have hcongr : (∫ φ in (0 : ℝ)..(2 * Real.pi),
        fderiv ℝ (fun y => directionResponse e lam mu τ y j) (z φ) u) =
        ∫ φ in (0 : ℝ)..(2 * Real.pi), ∑ k, S k φ :=
      intervalIntegral.integral_congr (fun φ _ => hs φ)
    rw [hcongr, intervalIntegral.integral_finsetSum (f := S) (fun k _ => hsum k)]
    apply Finset.sum_congr rfl
    intro k _
    change (∫ φ in (0 : ℝ)..(2 * Real.pi), ∑ l, W k l φ) = _
    rw [intervalIntegral.integral_finsetSum (f := W k) (fun l _ => hi k l)]
    apply Finset.sum_congr rfl
    intro l _
    exact intervalIntegral.integral_const_mul _ _
  have hk (k l : Fin 3) : (∫ φ in (0 : ℝ)..(2 * Real.pi), D k l φ) =
      -((8 * Real.pi ^ 2) * (∏ i, e.semiaxis i) * kelvinPartial lam mu
        (WithLp.toLp 2 (physicalDirection e u.ofLp)) j k l) := by
    have h := integral_fderiv_acousticPolarization_eq_kelvinPartial e lam mu hμ hLong B j k l
    rw [hB] at h
    exact h
  let K (k l : Fin 3) := kelvinPartial lam mu (WithLp.toLp 2 (physicalDirection e u.ofLp)) j k l
  have hc (k l : Fin 3) : τ k l * (-(8 * Real.pi ^ 2 * (∏ i, e.semiaxis i) * K k l)) =
      -(8 * Real.pi ^ 2 * (∏ i, e.semiaxis i)) * (τ k l * K k l) := by ring
  have h := tendsto_sq_mul_angularDisplacement_ray_eq_integral e lam mu τ j hμ hLong T u hT
  simp_rw [hz, hIntegral, hk] at h
  change Tendsto _ atTop (𝓝 ((∑ k, ∑ l, τ k l * (-(8 * Real.pi ^ 2 *
    (∏ i, e.semiaxis i) * K k l))) / (6 * Real.pi))) at h
  simp_rw [hc, ← Finset.mul_sum] at h
  have hcoeff : -(8 * Real.pi ^ 2 * (∏ i, e.semiaxis i)) * (∑ k, ∑ l, τ k l * K k l) /
      (6 * Real.pi) = -(4 * Real.pi / 3 * ∏ i, e.semiaxis i) * (∑ k, ∑ l, τ k l * K k l) := by
    field_simp [Real.pi_ne_zero]
    ring
  rw [hcoeff] at h
  exact h

end LeanSolid.Elastostatics.Eshelby
