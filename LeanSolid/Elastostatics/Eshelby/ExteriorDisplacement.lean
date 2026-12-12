module

public import LeanSolid.Elastostatics.Eshelby.PolarDerivative
public import LeanSolid.Elastostatics.Eshelby.BoundaryDisplacement
public import LeanSolid.Elastostatics.Eshelby.PolarParametric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-! # Exterior displacement along normalized ellipsoidal rays -/

@[expose] public section

namespace LeanSolid.Elastostatics.Eshelby

open LeanSolid.Math MeasureTheory Filter
open scoped Topology

local notation "E" => EuclideanSpace ℝ (Fin 3)

/-- Reciprocal semiaxis scaling of a Cartesian direction. -/
noncomputable def reciprocalDirection (e : Ellipsoid) (z : E) : Vector 3 :=
  fun i => z.ofLp i / e.semiaxis i

/-- Displacement polarization in a direction specified as a vector. -/
noncomputable def directionResponse (e : Ellipsoid) (lam mu : ℝ) (τ : Tensor 3) (z : E) (j : Fin 3) : ℝ :=
  let ξ := reciprocalDirection e z
  ∑ k, ∑ l, inverseAcoustic lam mu ξ j k * τ k l * ξ l

theorem reciprocalDirection_dot_self_ne_zero (e : Ellipsoid) {z : E} (hz : z ≠ 0) :
    reciprocalDirection e z ⬝ᵥ reciprocalDirection e z ≠ 0 := by
  intro h
  have hs : ∑ i, (reciprocalDirection e z i) ^ 2 = 0 := by simpa only [dotProduct, pow_two] using h
  have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (reciprocalDirection e z i))).mp hs
  apply hz
  apply WithLp.ofLp_injective 2
  funext i
  have he : reciprocalDirection e z i = 0 := by
    by_contra hne
    exact pow_ne_zero 2 hne (hi i (Finset.mem_univ i))
  exact (div_eq_zero_iff.mp he).resolve_right (e.semiaxis_pos i).ne'

private theorem directionResponse_component (e : Ellipsoid) (lam mu : ℝ) (τ : Tensor 3) (z : E)
    (j : Fin 3) : directionResponse e lam mu τ z j =
    let ξ := reciprocalDirection e z
    let q := ξ ⬝ᵥ ξ
    ∑ k, ∑ l, ((mu * q)⁻¹ * (1 : Tensor 3) j k -
      ((lam + mu) / (mu * (lam + 2 * mu) * q ^ 2)) * (ξ j * ξ k)) * τ k l * ξ l := by
  simp only [directionResponse, inverseAcoustic, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, smul_eq_mul]

theorem directionResponse_neg (e : Ellipsoid) (lam mu : ℝ) (τ : Tensor 3) (z : E) (j : Fin 3) :
    directionResponse e lam mu τ (-z) j = -directionResponse e lam mu τ z j := by
  have hξ : reciprocalDirection e (-z) = -reciprocalDirection e z := by
    funext i
    simp [reciprocalDirection, neg_div]
  simp only [directionResponse_component, hξ, Pi.neg_apply, dotProduct, neg_mul_neg]
  simp only [mul_neg, Finset.sum_neg_distrib]

theorem measurable_directionResponse (e : Ellipsoid) (lam mu : ℝ) (τ : Tensor 3) (j : Fin 3) :
    Measurable (fun z : E => directionResponse e lam mu τ z j) := by
  have hξ (i : Fin 3) : Continuous (fun z : E => reciprocalDirection e z i) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).div_const _
  have hq : Continuous (fun z : E => reciprocalDirection e z ⬝ᵥ reciprocalDirection e z) :=
    continuous_finsetSum _ fun i _ => (hξ i).mul (hξ i)
  simp_rw [directionResponse_component]
  have hx (i : Fin 3) := (hξ i).measurable
  have hy := hq.measurable
  fun_prop

theorem contDiffOn_directionResponse (e : Ellipsoid) (lam mu : ℝ) (τ : Tensor 3) (j : Fin 3)
    (hμ : mu ≠ 0) (hLong : lam + 2 * mu ≠ 0) :
    ContDiffOn ℝ ⊤ (fun z : E => directionResponse e lam mu τ z j) {z | z ≠ 0} := by
  let ξ := reciprocalDirection e
  let q (z : E) := ξ z ⬝ᵥ ξ z
  have hξ (i : Fin 3) : ContDiff ℝ ⊤ (fun z : E => ξ z i) := by
    change ContDiff ℝ ⊤ (fun z : E => z i / e.semiaxis i)
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.div_const _
  have hq : ContDiff ℝ ⊤ q := ContDiff.sum fun i _ => (hξ i).mul (hξ i)
  simp_rw [directionResponse_component]
  refine ContDiffOn.sum fun k _ => ContDiffOn.sum fun l _ => ?_
  have hlin : ContDiffOn ℝ ⊤ (fun z : E => (mu * q z)⁻¹) {z | z ≠ 0} :=
    (contDiffOn_const.mul hq.contDiffOn).inv (fun z hz => mul_ne_zero hμ
      (reciprocalDirection_dot_self_ne_zero e hz))
  have hquad : ContDiffOn ℝ ⊤ (fun z : E => (lam + mu) / (mu * (lam + 2 * mu) * q z ^ 2)) {z | z ≠ 0} :=
    contDiffOn_const.div (contDiffOn_const.mul (hq.contDiffOn.pow 2))
      (fun z hz => mul_ne_zero (mul_ne_zero hμ hLong) (pow_ne_zero _ (reciprocalDirection_dot_self_ne_zero e hz)))
  exact ((((hlin.mul contDiffOn_const).sub
    (hquad.mul ((hξ j).contDiffOn.mul (hξ k).contDiffOn))).mul contDiffOn_const).mul (hξ l).contDiffOn)

theorem angularDisplacement_eq_polarFrame (e : Ellipsoid) (lam mu : ℝ) (τ : Tensor 3) (j : Fin 3)
    (hμ : mu ≠ 0) (hLong : lam + 2 * mu ≠ 0) (T : E ≃ₗᵢ[ℝ] E) (u : E) (r : ℝ)
    (hT : T (WithLp.toLp 2 (sphereDirection 0 0)) = u) :
    angularDisplacement e lam mu τ (e.denormalized (r • u.ofLp)) j =
      angularAverage (fun θ φ => directionResponse e lam mu τ
        (T (WithLp.toLp 2 (sphereDirection θ φ))) j * sectionProfile (r * Real.cos θ)) := by
  let g (z : E) := directionResponse e lam mu τ z j
  obtain ⟨M, hM⟩ := (isCompact_sphere (0 : E) 1).exists_bound_of_continuousOn
    ((contDiffOn_directionResponse e lam mu τ j hμ hLong).continuousOn.mono (fun z hz => by
      have hnorm : ‖z‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using hz
      exact fun hzero => by simp [hzero] at hnorm))
  have hb (z : E) (hz : ‖z‖ = 1) : ‖g z‖ ≤ max M 0 :=
    (hM z (by simpa only [Metric.mem_sphere, dist_zero_right] using hz)).trans (le_max_left _ _)
  have ha := angularAverage_sectionProfile_polarFrame T u r hT g
    (measurable_directionResponse e lam mu τ j) (le_max_right M 0) hb
  convert ha using 1
  unfold angularDisplacement
  apply congrArg angularAverage
  funext θ φ
  have hproj : e.projection (e.denormalized (r • u.ofLp)) (sphereDirection θ φ) =
      r * inner ℝ u (WithLp.toLp 2 (sphereDirection θ φ)) := by
    rw [Ellipsoid.projection, e.normalized_denormalized, PiLp.inner_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Pi.smul_apply, smul_eq_mul, Real.inner_apply]
    ring
  rw [hproj]
  rfl

/-- The actual angular displacement has the polar belt's radial derivative
limit on approaching any boundary point along a normalized exterior ray. -/
theorem tendsto_deriv_angularDisplacement_ray_boundary (e : Ellipsoid) (lam mu : ℝ)
    (τ : Tensor 3) (j : Fin 3) (hμ : mu ≠ 0) (hLong : lam + 2 * mu ≠ 0)
    (T : E ≃ₗᵢ[ℝ] E) (u : E) (hT : T (WithLp.toLp 2 (sphereDirection 0 0)) = u) :
    let g := fun θ φ => directionResponse e lam mu τ (T (WithLp.toLp 2 (sphereDirection θ φ))) j
    Tendsto (deriv (fun r : ℝ => angularDisplacement e lam mu τ (e.denormalized (r • u.ofLp)) j))
      (𝓝[Set.Ioi 1] 1) (𝓝 (polarBeltRadialDerivative g 1)) := by
  intro g
  let S (p : ℝ × ℝ) : E := T (WithLp.toLp 2 (sphereDirection p.1 p.2))
  have hS : Continuous S := by
    apply T.continuous.comp
    apply (PiLp.continuous_toLp 2 _).comp
    apply continuous_pi
    intro i
    have he (p : ℝ × ℝ) : sphereDirection p.1 p.2 i =
        e.scaledDirection p.1 p.2 i * e.semiaxis i := by
      rw [Ellipsoid.scaledDirection, div_mul_cancel₀ _ (e.semiaxis_pos i).ne']
    simp_rw [he]
    exact (continuous_scaledDirection e i).mul continuous_const
  have hne (p : ℝ × ℝ) : S p ≠ 0 := by
    intro h
    have hzero : (WithLp.toLp 2 (sphereDirection p.1 p.2) : E) = 0 :=
      T.injective (h.trans T.map_zero.symm)
    have he : sphereDirection p.1 p.2 = 0 := congrArg WithLp.ofLp hzero
    have hp := sphereDirection_sq_sum p.1 p.2
    simp [he] at hp
  have hg : Continuous (Function.uncurry g) := by
    rw [← continuousOn_univ]
    exact (contDiffOn_directionResponse e lam mu τ j hμ hLong).continuousOn.comp
      hS.continuousOn (fun p _ => hne p)
  have h := tendsto_deriv_angularAverage_sectionProfile_boundary g hg
  have he : (fun r : ℝ => angularDisplacement e lam mu τ (e.denormalized (r • u.ofLp)) j) =
      fun r : ℝ => angularAverage (fun θ φ => g θ φ * sectionProfile (r * Real.cos θ)) :=
    funext fun r => angularDisplacement_eq_polarFrame e lam mu τ j hμ hLong T u r hT
  rw [he]
  simpa only [polarBeltRadialDerivative, inv_one, one_pow, div_one, Real.arccos_one,
    Real.arccos_neg_one] using h

/-- The finite radial derivative expression on the surface is the affine
interior derivative minus the response at the outward direction. -/
theorem polarBeltRadialDerivative_eq_boundary (e : Ellipsoid) (lam mu : ℝ)
    (τ : Tensor 3) (j : Fin 3) (hμ : mu ≠ 0) (hLong : lam + 2 * mu ≠ 0)
    (u : E) (hu : ‖u‖ = 1) (T : E ≃ₗᵢ[ℝ] E)
    (hT : T (WithLp.toLp 2 (sphereDirection 0 0)) = u) :
    let g := fun θ φ => directionResponse e lam mu τ (T (WithLp.toLp 2 (sphereDirection θ φ))) j
    polarBeltRadialDerivative g 1 =
      ((angularGradient e lam mu τ).mulVec (e.denormalized u.ofLp - e.center)) j -
        directionResponse e lam mu τ u j := by
  intro g
  have hpos (φ : ℝ) : sphereDirection 0 φ = sphereDirection 0 0 := by
    simp [sphereDirection, ContinuumMechanics.Spherical.radial]
  have hneg (φ : ℝ) : sphereDirection Real.pi φ = -sphereDirection 0 0 := by
    ext i
    fin_cases i <;> simp [sphereDirection, ContinuumMechanics.Spherical.radial]
  have hAz₀ : azimuthIntegral g 0 = (2 * Real.pi) * directionResponse e lam mu τ u j := by
    unfold azimuthIntegral g
    simp_rw [hpos, hT]
    simp
  have hAzπ : azimuthIntegral g Real.pi = (2 * Real.pi) * -directionResponse e lam mu τ u j := by
    unfold azimuthIntegral g
    simp_rw [hneg, WithLp.toLp_neg, map_neg, hT, directionResponse_neg]
    simp
  have hbnd : ∑ i, (e.normalized (e.denormalized u.ofLp) i) ^ 2 = 1 := by
    rw [e.normalized_denormalized]
    have hn := PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) u
    rwa [hu, one_pow, eq_comm, show (∑ i, ‖u i‖ ^ 2) = ∑ i, (u.ofLp i) ^ 2 by
      simp only [Real.norm_eq_abs, sq_abs]] at hn
  have hl := angularDisplacement_eq_polarFrame e lam mu τ j hμ hLong T u 1 hT
  have hb := angularAverage_sectionProfile_eq_polarBelt g 1 le_rfl
  simp only [one_smul, one_mul, inv_one, Real.arccos_one, Real.arccos_neg_one] at hl hb
  have hbulk : (∫ θ in (0 : ℝ)..Real.pi, azimuthIntegral g θ * Real.cos θ * Real.sin θ) /
      (4 * Real.pi) = ((angularGradient e lam mu τ).mulVec (e.denormalized u.ofLp - e.center)) j := by
    unfold azimuthIntegral
    simp_rw [← intervalIntegral.integral_mul_const]
    rw [← hb, ← hl, angularDisplacement_eq_mulVec_of_boundary e lam mu τ hμ hLong _ hbnd]
  simp only [polarBeltRadialDerivative, inv_one, Real.arccos_one, Real.arccos_neg_one, one_pow, div_one]
  rw [add_div, hbulk, hAz₀, hAzπ]
  field_simp [Real.pi_ne_zero]
  ring

theorem tendsto_deriv_angularDisplacement_ray_boundary_eq (e : Ellipsoid) (lam mu : ℝ)
    (τ : Tensor 3) (j : Fin 3) (hμ : mu ≠ 0) (hLong : lam + 2 * mu ≠ 0)
    (u : E) (hu : ‖u‖ = 1) :
    Tendsto (deriv (fun r : ℝ => angularDisplacement e lam mu τ (e.denormalized (r • u.ofLp)) j))
      (𝓝[Set.Ioi 1] 1)
      (𝓝 (((angularGradient e lam mu τ).mulVec (e.denormalized u.ofLp - e.center)) j -
        directionResponse e lam mu τ u j)) := by
  obtain ⟨T, hT⟩ := exists_polarFrame u hu
  have h := tendsto_deriv_angularDisplacement_ray_boundary e lam mu τ j hμ hLong T u hT
  dsimp only at h
  rwa [polarBeltRadialDerivative_eq_boundary e lam mu τ j hμ hLong u hu T hT] at h

theorem directionResponse_eq_mulVec (e : Ellipsoid) (lam mu : ℝ) (τ : Tensor 3) (u : E) :
    directionResponse e lam mu τ u =
      (inverseAcoustic lam mu (reciprocalDirection e u)).mulVec
        (τ.mulVec (reciprocalDirection e u)) := by
  funext j
  unfold directionResponse Matrix.mulVec dotProduct
  simp_rw [Finset.mul_sum, mul_assoc]

/-- Proposed exterior trace of the displacement gradient. Its normal factor
is the gradient of the normalized radius at the surface point. -/
noncomputable def exteriorBoundaryGradient (e : Ellipsoid) (lam mu : ℝ) (τ : Tensor 3)
    (u : E) : Tensor 3 :=
  angularGradient e lam mu τ + Matrix.vecMulVec
    (-directionResponse e lam mu τ u) (reciprocalDirection e u)

theorem exteriorBoundaryGradient_mulVec_tangent (e : Ellipsoid) (lam mu : ℝ) (τ : Tensor 3)
    (u : E) (v : Vector 3) (hv : reciprocalDirection e u ⬝ᵥ v = 0) :
    (exteriorBoundaryGradient e lam mu τ u).mulVec v = (angularGradient e lam mu τ).mulVec v := by
  rw [exteriorBoundaryGradient, Matrix.add_mulVec, Matrix.vecMulVec_mulVec, hv,
    MulOpposite.op_zero, zero_smul, add_zero]

theorem exteriorBoundaryGradient_mulVec_ray (e : Ellipsoid) (lam mu : ℝ) (τ : Tensor 3)
    (u : E) (hu : ‖u‖ = 1) :
    (exteriorBoundaryGradient e lam mu τ u).mulVec (e.denormalized u.ofLp - e.center) =
      (angularGradient e lam mu τ).mulVec (e.denormalized u.ofLp - e.center) -
        directionResponse e lam mu τ u := by
  have hn : ∑ i : Fin 3, u.ofLp i ^ 2 = 1 := by
    have h := PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) u
    simpa only [hu, one_pow, Real.norm_eq_abs, sq_abs] using h.symm
  have hray : reciprocalDirection e u ⬝ᵥ (e.denormalized u.ofLp - e.center) = 1 := by
    rw [← hn]
    unfold dotProduct
    apply Finset.sum_congr rfl
    intro i _
    simp only [reciprocalDirection, Pi.sub_apply, Ellipsoid.denormalized, add_sub_cancel_left]
    field_simp [(e.semiaxis_pos i).ne']
  rw [exteriorBoundaryGradient, Matrix.add_mulVec, Matrix.vecMulVec_mulVec, hray,
    MulOpposite.op_one, one_smul]
  exact (sub_eq_add_neg _ _).symm

/-- The exterior strain traces at the three principal poles determine
whether the constant interior strain vanishes. At a pole the gradient
correction affects only the column normal to the interface. -/
theorem symPart_angularGradient_eq_zero_of_axial_exteriorTrace (e : Ellipsoid)
    (lam mu : ℝ) (τ : Tensor 3)
    (h : ∀ k : Fin 3, symPart
      (exteriorBoundaryGradient e lam mu τ (EuclideanSpace.single k 1)) = 0) :
    symPart (angularGradient e lam mu τ) = 0 := by
  ext i j
  obtain ⟨k, hki, hkj⟩ : ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by
    fin_cases i <;> fin_cases j <;> decide
  have hi : reciprocalDirection e (EuclideanSpace.single k 1) i = 0 := by
    simp [reciprocalDirection, EuclideanSpace.single, hki.symm]
  have hj : reciprocalDirection e (EuclideanSpace.single k 1) j = 0 := by
    simp [reciprocalDirection, EuclideanSpace.single, hkj.symm]
  have hh := congrArg (fun A : Tensor 3 => A i j) (h k)
  simpa [symPart, exteriorBoundaryGradient, Matrix.vecMulVec, Function.swap, hi, hj] using hh

/-- The predicted exterior trace and the interior elastic strain give the
same traction for the homogeneous eigenstrain inclusion. -/
theorem exteriorBoundaryGradient_traction (e : Ellipsoid) (lam mu : ℝ) (εstar : Tensor 3)
    (u : E) (hu : u ≠ 0) (hμ : mu ≠ 0) (hLong : lam + 2 * mu ≠ 0) :
    let τ := LinearElasticity.stress lam mu εstar
    let ξ := reciprocalDirection e u
    (LinearElasticity.stress lam mu (symPart (exteriorBoundaryGradient e lam mu τ u))).mulVec ξ =
      (LinearElasticity.stress lam mu (symPart (angularGradient e lam mu τ) - εstar)).mulVec ξ := by
  intro τ ξ
  rw [exteriorBoundaryGradient, symPart_add, LinearElasticity.stress_add, Matrix.add_mulVec,
    stress_symPart_mulVec_eq_acoustic, Matrix.mulVec_neg, directionResponse_eq_mulVec,
    Matrix.mulVec_mulVec, acoustic_mul_inverseAcoustic lam mu _ hμ hLong
      (reciprocalDirection_dot_self_ne_zero e hu), Matrix.one_mulVec]
  simp only [ξ, τ, ← LinearElasticity.stiffness_apply, sub_eq_add_neg, map_add, map_neg,
    Matrix.add_mulVec, Matrix.neg_mulVec]

/-- Along a radial ray the exterior derivative tends to the action of the
proposed boundary gradient on the ray direction. -/
theorem tendsto_deriv_angularDisplacement_ray_exteriorBoundaryGradient
    (e : Ellipsoid) (lam mu : ℝ) (τ : Tensor 3) (j : Fin 3)
    (hμ : mu ≠ 0) (hLong : lam + 2 * mu ≠ 0) (u : E) (hu : ‖u‖ = 1) :
    Tendsto (deriv (fun r : ℝ => angularDisplacement e lam mu τ (e.denormalized (r • u.ofLp)) j))
      (𝓝[Set.Ioi 1] 1)
      (𝓝 (((exteriorBoundaryGradient e lam mu τ u).mulVec (e.denormalized u.ofLp - e.center)) j)) := by
  rw [exteriorBoundaryGradient_mulVec_ray e lam mu τ u hu]
  exact tendsto_deriv_angularDisplacement_ray_boundary_eq e lam mu τ j hμ hLong u hu

/-- Direction response in a polar frame transported from a fixed reference
frame to a nearby axis. The radius is an independent parameter. -/
noncomputable def transportedDirectionResponse (e : Ellipsoid) (lam mu : ℝ) (τ : Tensor 3)
    (j : Fin 3) (T : E ≃ₗᵢ[ℝ] E) (u v : E) (θ φ : ℝ) : ℝ :=
  directionResponse e lam mu τ (directionFrameTransport u v (T (WithLp.toLp 2 (sphereDirection θ φ)))) j

private theorem contDiff_polarUnitVector :
    ContDiff ℝ ⊤ (fun p : ℝ × ℝ => (WithLp.toLp 2 (sphereDirection p.1 p.2) : E)) := by
  apply PiLp.contDiff_toLp.comp
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · change ContDiff ℝ ⊤ (fun p : ℝ × ℝ => Real.sin p.1 * Real.cos p.2)
    exact (Real.contDiff_sin.comp contDiff_fst).mul (Real.contDiff_cos.comp contDiff_snd)
  · change ContDiff ℝ ⊤ (fun p : ℝ × ℝ => Real.sin p.1 * Real.sin p.2)
    exact (Real.contDiff_sin.comp contDiff_fst).mul (Real.contDiff_sin.comp contDiff_snd)
  · change ContDiff ℝ ⊤ (fun p : ℝ × ℝ => Real.cos p.1)
    exact Real.contDiff_cos.comp contDiff_fst

private theorem polarUnitVector_ne_zero (θ φ : ℝ) :
    (WithLp.toLp 2 (sphereDirection θ φ) : E) ≠ 0 := by
  intro h
  have he : sphereDirection θ φ = 0 := congrArg WithLp.ofLp h
  have hsq := sphereDirection_sq_sum θ φ
  simp [he] at hsq

theorem contDiff_polarFrame_directionResponse (e : Ellipsoid) (lam mu : ℝ) (τ : Tensor 3)
    (j : Fin 3) (hμ : mu ≠ 0) (hLong : lam + 2 * mu ≠ 0) (T : E ≃ₗᵢ[ℝ] E) :
    ContDiff ℝ ⊤ (fun p : ℝ × ℝ => directionResponse e lam mu τ
      (T (WithLp.toLp 2 (sphereDirection p.1 p.2))) j) := by
  let S (p : ℝ × ℝ) : E := WithLp.toLp 2 (sphereDirection p.1 p.2)
  let L : E →L[ℝ] E := T.toContinuousLinearEquiv.toContinuousLinearMap
  have hS : ContDiff ℝ ⊤ S := contDiff_polarUnitVector
  have hL : ContDiff ℝ ⊤ (L ∘ S) := L.contDiff.comp hS
  have hm : Set.MapsTo (L ∘ S) Set.univ {z : E | z ≠ 0} := by
    intro p _ hp
    change T (S p) = 0 at hp
    exact polarUnitVector_ne_zero p.1 p.2 (T.injective (hp.trans T.map_zero.symm))
  rw [← contDiffOn_univ]
  change ContDiffOn ℝ ⊤ ((fun z => directionResponse e lam mu τ z j) ∘ (L ∘ S)) Set.univ
  exact (contDiffOn_directionResponse e lam mu τ j hμ hLong).comp hL.contDiffOn hm

private theorem contDiff_rotatedPolarUnitVector (T : E ≃ₗᵢ[ℝ] E) :
    ContDiff ℝ ⊤ (fun p : (E × ℝ) × ℝ => T (WithLp.toLp 2 (sphereDirection p.1.2 p.2))) := by
  let L : E →L[ℝ] E := T.toContinuousLinearEquiv.toContinuousLinearMap
  change ContDiff ℝ ⊤ (fun p : (E × ℝ) × ℝ => L (WithLp.toLp 2 (sphereDirection p.1.2 p.2)))
  exact L.contDiff.comp (contDiff_polarUnitVector.comp (contDiff_fst.snd.prodMk contDiff_snd))

private theorem contDiffOn_transportedPolarUnitVector (T : E ≃ₗᵢ[ℝ] E) (u : E) :
    ContDiffOn ℝ ⊤ (fun p : (E × ℝ) × ℝ =>
      directionFrameTransport u p.1.1 (T (WithLp.toLp 2 (sphereDirection p.1.2 p.2))))
      (({v | u + v ≠ 0} ×ˢ (Set.univ : Set ℝ)) ×ˢ (Set.univ : Set ℝ)) := by
  let S (p : (E × ℝ) × ℝ) : E := WithLp.toLp 2 (sphereDirection p.1.2 p.2)
  have hT : ContDiff ℝ ⊤ (fun p => T (S p)) := contDiff_rotatedPolarUnitVector T
  let V := (({v | u + v ≠ 0} ×ˢ (Set.univ : Set ℝ)) ×ˢ (Set.univ : Set ℝ))
  let Q (p : (E × ℝ) × ℝ) : E × E := (p.1.1, T (S p))
  have hQ : ContDiff ℝ ⊤ Q := contDiff_fst.fst.prodMk hT
  have hmapQ : Set.MapsTo Q V {p : E × E | u + p.1 ≠ 0} := fun _ hp => hp.1.1
  change ContDiffOn ℝ ⊤ ((fun p : E × E => directionFrameTransport u p.1 p.2) ∘ Q) V
  exact (contDiffOn_directionFrameTransport u).comp hQ.contDiffOn hmapQ

theorem contDiffOn_transportedDirectionResponse (e : Ellipsoid) (lam mu : ℝ) (τ : Tensor 3)
    (j : Fin 3) (hμ : mu ≠ 0) (hLong : lam + 2 * mu ≠ 0) (T : E ≃ₗᵢ[ℝ] E) (u : E) :
    ContDiffOn ℝ ⊤ (fun p : (E × ℝ) × ℝ =>
      transportedDirectionResponse e lam mu τ j T u p.1.1 p.1.2 p.2)
      (({v | u + v ≠ 0} ×ˢ (Set.univ : Set ℝ)) ×ˢ (Set.univ : Set ℝ)) := by
  let S (p : (E × ℝ) × ℝ) : E := WithLp.toLp 2 (sphereDirection p.1.2 p.2)
  let V := (({v | u + v ≠ 0} ×ˢ (Set.univ : Set ℝ)) ×ˢ (Set.univ : Set ℝ))
  let Z (p : (E × ℝ) × ℝ) : E := directionFrameTransport u p.1.1 (T (S p))
  have hframe : ContDiffOn ℝ ⊤ Z V := contDiffOn_transportedPolarUnitVector T u
  have hmapZ : Set.MapsTo Z V {z : E | z ≠ 0} := by
    intro p _
    change directionFrameTransport u p.1.1 (T (S p)) ≠ 0
    intro hz
    have hz' : T (S p) = 0 := (directionFrameTransport u p.1.1).injective
      (hz.trans (directionFrameTransport u p.1.1).map_zero.symm)
    exact polarUnitVector_ne_zero p.1.2 p.2 (T.injective (hz'.trans T.map_zero.symm))
  unfold transportedDirectionResponse
  change ContDiffOn ℝ ⊤ ((fun z : E => directionResponse e lam mu τ z j) ∘ Z) V
  exact (contDiffOn_directionResponse e lam mu τ j hμ hLong).comp hframe hmapZ

theorem contDiffOn_transportedPolarBelt (e : Ellipsoid) (lam mu : ℝ) (τ : Tensor 3)
    (j : Fin 3) (hμ : mu ≠ 0) (hLong : lam + 2 * mu ≠ 0) (T : E ≃ₗᵢ[ℝ] E) (u : E) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : E × (ℝ × ℝ) => ∫ θ in p.2.1..p.2.2,
      azimuthIntegral (transportedDirectionResponse e lam mu τ j T u p.1) θ *
        Real.cos θ * Real.sin θ)
      ({v | u + v ≠ 0} ×ˢ (Set.univ : Set (ℝ × ℝ))) := by
  apply contDiffOn_parametric_polarBelt ((isClosed_eq (continuous_const.add continuous_id)
    continuous_const).isOpen_compl)
  exact (contDiffOn_transportedDirectionResponse e lam mu τ j hμ hLong T u).of_le le_top

/-- The exterior displacement expressed in independent radius and axis
variables in a transported frame. -/
noncomputable def transportedPolarDisplacement (e : Ellipsoid) (lam mu : ℝ) (τ : Tensor 3)
    (j : Fin 3) (T : E ≃ₗᵢ[ℝ] E) (u : E) (r : ℝ) (v : E) : ℝ :=
  r * (∫ θ in (Real.arccos r⁻¹)..(Real.arccos (-r⁻¹)),
    azimuthIntegral (transportedDirectionResponse e lam mu τ j T u v) θ *
      Real.cos θ * Real.sin θ) / (4 * Real.pi)

theorem continuousAt_axisDerivative_transportedPolarDisplacement (e : Ellipsoid)
    (lam mu : ℝ) (τ : Tensor 3) (j : Fin 3) (hμ : mu ≠ 0) (hLong : lam + 2 * mu ≠ 0)
    (T : E ≃ₗᵢ[ℝ] E) (u : E) (hu : u + u ≠ 0) :
    ContinuousAt (fun p : ℝ × E =>
      fderiv ℝ (transportedPolarDisplacement e lam mu τ j T u p.1) p.2) (1, u) := by
  let B (p : E × (ℝ × ℝ)) := ∫ θ in p.2.1..p.2.2,
    azimuthIntegral (transportedDirectionResponse e lam mu τ j T u p.1) θ *
      Real.cos θ * Real.sin θ
  have hB : ContDiffOn ℝ 1 B ({v | u + v ≠ 0} ×ˢ (Set.univ : Set (ℝ × ℝ))) :=
    (contDiffOn_transportedPolarBelt e lam mu τ j hμ hLong T u).of_le (by simp)
  exact continuousAt_axisDerivative_polarBelt
    (isClosed_eq (continuous_const.add continuous_id) continuous_const).isOpen_compl u hu B hB

theorem transportedPolarDisplacement_eq_angularDisplacement (e : Ellipsoid)
    (lam mu : ℝ) (τ : Tensor 3) (j : Fin 3) (hμ : mu ≠ 0) (hLong : lam + 2 * mu ≠ 0)
    (T : E ≃ₗᵢ[ℝ] E) (u v : E) (hv : ‖u‖ = ‖v‖)
    (hT : T (WithLp.toLp 2 (sphereDirection 0 0)) = u) (r : ℝ) (hr : 1 ≤ r) :
    transportedPolarDisplacement e lam mu τ j T u r v =
      angularDisplacement e lam mu τ (e.denormalized (r • v.ofLp)) j := by
  let R := T.trans (directionFrameTransport u v)
  have hR : R (WithLp.toLp 2 (sphereDirection 0 0)) = v := by
    change directionFrameTransport u v (T (WithLp.toLp 2 (sphereDirection 0 0))) = v
    rw [hT, directionFrameTransport_eq u v hv]
  let g := transportedDirectionResponse e lam mu τ j T u v
  have h := angularDisplacement_eq_polarFrame e lam mu τ j hμ hLong R v r hR
  change angularDisplacement e lam mu τ (e.denormalized (r • v.ofLp)) j =
    angularAverage (fun θ φ => g θ φ * sectionProfile (r * Real.cos θ)) at h
  rw [h, angularAverage_sectionProfile_eq_polarBelt g r hr]
  unfold transportedPolarDisplacement
  change r * (∫ θ in (Real.arccos r⁻¹)..(Real.arccos (-r⁻¹)),
      azimuthIntegral g θ * Real.cos θ * Real.sin θ) / (4 * Real.pi) = _
  congr 1
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro θ _
  unfold azimuthIntegral
  simp_rw [mul_assoc, intervalIntegral.integral_mul_const]
  ring

theorem continuousAt_radialDerivative_transportedPolarDisplacement (e : Ellipsoid)
    (lam mu : ℝ) (τ : Tensor 3) (j : Fin 3) (hμ : mu ≠ 0) (hLong : lam + 2 * mu ≠ 0)
    (T : E ≃ₗᵢ[ℝ] E) (u : E) (hu : u + u ≠ 0) :
    ContinuousAt (fun p : ℝ × E => polarBeltRadialDerivative
      (transportedDirectionResponse e lam mu τ j T u p.2) p.1) (1, u) := by
  apply continuousAt_parametric_polarBeltRadialDerivative
    (isClosed_eq (continuous_const.add continuous_id) continuous_const).isOpen_compl _ u hu
  exact (contDiffOn_transportedDirectionResponse e lam mu τ j hμ hLong T u).of_le le_top

theorem contDiffAt_transportedPolarDisplacement (e : Ellipsoid)
    (lam mu : ℝ) (τ : Tensor 3) (j : Fin 3) (hμ : mu ≠ 0) (hLong : lam + 2 * mu ≠ 0)
    (T : E ≃ₗᵢ[ℝ] E) (u v : E) (hv : u + v ≠ 0) (r : ℝ) (hr : 1 < r) :
    ContDiffAt ℝ 1 (Function.uncurry (transportedPolarDisplacement e lam mu τ j T u)) (r, v) := by
  let P (p : ℝ × E) := (p.2, (Real.arccos p.1⁻¹, Real.arccos (-p.1⁻¹)))
  let B (p : E × (ℝ × ℝ)) := ∫ θ in p.2.1..p.2.2,
    azimuthIntegral (transportedDirectionResponse e lam mu τ j T u p.1) θ *
      Real.cos θ * Real.sin θ
  have hr₀ : 0 < r := zero_lt_one.trans hr
  have hi₀ : 0 < r⁻¹ := inv_pos.mpr hr₀
  have hi₁ : r⁻¹ < 1 := inv_lt_one_of_one_lt₀ hr
  have hi : ContDiffAt ℝ 1 (fun p : ℝ × E => p.1⁻¹) (r, v) :=
    contDiffAt_fst.inv hr₀.ne'
  have hA : ContDiffAt ℝ 1 Real.arccos r⁻¹ :=
    Real.contDiffAt_arccos (by linarith) hi₁.ne
  have hB : ContDiffAt ℝ 1 Real.arccos (-r⁻¹) :=
    Real.contDiffAt_arccos (by linarith) (by linarith)
  have ha : ContDiffAt ℝ 1 (fun p : ℝ × E => Real.arccos p.1⁻¹) (r, v) :=
    ContDiffAt.comp (g := Real.arccos) (f := fun p : ℝ × E => p.1⁻¹) (r, v) hA hi
  have hb : ContDiffAt ℝ 1 (fun p : ℝ × E => Real.arccos (-p.1⁻¹)) (r, v) :=
    ContDiffAt.comp (g := Real.arccos) (f := fun p : ℝ × E => -p.1⁻¹) (r, v) hB hi.neg
  have hp : ContDiffAt ℝ 1 P (r, v) := contDiffAt_snd.prodMk (ha.prodMk hb)
  have hopen : IsOpen ({v : E | u + v ≠ 0} ×ˢ (Set.univ : Set (ℝ × ℝ))) :=
    (isClosed_eq (continuous_const.add continuous_id) continuous_const).isOpen_compl.prod isOpen_univ
  have hbelt : ContDiffAt ℝ 1 B (P (r, v)) :=
    ((contDiffOn_transportedPolarBelt e lam mu τ j hμ hLong T u).contDiffAt
      (hopen.mem_nhds ⟨hv, Set.mem_univ _⟩)).of_le (by simp)
  change ContDiffAt ℝ 1 (fun p : ℝ × E => p.1 * (B ∘ P) p / (4 * Real.pi)) (r, v)
  have hd : ContDiffAt ℝ 1 (B ∘ P) (r, v) :=
    ContDiffAt.comp (g := B) (f := P) (r, v) hbelt hp
  have hm : ContDiffAt ℝ 1 (fun p : ℝ × E => p.1 * (B ∘ P) p) (r, v) :=
    contDiffAt_fst.mul hd
  exact hm.div_const (4 * Real.pi)

theorem differentiableAt_transportedPolarDisplacement (e : Ellipsoid)
    (lam mu : ℝ) (τ : Tensor 3) (j : Fin 3) (hμ : mu ≠ 0) (hLong : lam + 2 * mu ≠ 0)
    (T : E ≃ₗᵢ[ℝ] E) (u v : E) (hv : u + v ≠ 0) (r : ℝ) (hr : 1 < r) :
    DifferentiableAt ℝ (Function.uncurry (transportedPolarDisplacement e lam mu τ j T u)) (r, v) :=
  (contDiffAt_transportedPolarDisplacement e lam mu τ j hμ hLong T u v hv r hr).differentiableAt
    one_ne_zero

theorem hasDerivAt_radius_transportedPolarDisplacement (e : Ellipsoid)
    (lam mu : ℝ) (τ : Tensor 3) (j : Fin 3) (hμ : mu ≠ 0) (hLong : lam + 2 * mu ≠ 0)
    (T : E ≃ₗᵢ[ℝ] E) (u v : E) (hv : u + v ≠ 0) (r : ℝ) (hr : 1 < r) :
    HasDerivAt (fun t => transportedPolarDisplacement e lam mu τ j T u t v)
      (polarBeltRadialDerivative (transportedDirectionResponse e lam mu τ j T u v) r) r := by
  let g := transportedDirectionResponse e lam mu τ j T u v
  let Q (p : ℝ × ℝ) := ((v, p.1), p.2)
  have hQ : Continuous Q := (continuous_const.prodMk continuous_fst).prodMk continuous_snd
  have hmap : Set.MapsTo Q Set.univ
      (({v | u + v ≠ 0} ×ˢ (Set.univ : Set ℝ)) ×ˢ (Set.univ : Set ℝ)) :=
    fun _ _ => ⟨⟨hv, Set.mem_univ _⟩, Set.mem_univ _⟩
  have hg : Continuous (Function.uncurry g) := by
    rw [← continuousOn_univ]
    change ContinuousOn ((fun p : (E × ℝ) × ℝ =>
      transportedDirectionResponse e lam mu τ j T u p.1.1 p.1.2 p.2) ∘ Q) Set.univ
    exact (contDiffOn_transportedDirectionResponse e lam mu τ j hμ hLong T u).continuousOn.comp
      hQ.continuousOn hmap
  have he : (fun t => transportedPolarDisplacement e lam mu τ j T u t v) =ᶠ[𝓝 r]
      fun t => angularAverage (fun θ φ => g θ φ * sectionProfile (t * Real.cos θ)) := by
    filter_upwards [Ioi_mem_nhds hr] with t ht
    unfold transportedPolarDisplacement
    change t * (∫ θ in (Real.arccos t⁻¹)..(Real.arccos (-t⁻¹)),
        azimuthIntegral g θ * Real.cos θ * Real.sin θ) / (4 * Real.pi) = _
    rw [angularAverage_sectionProfile_eq_polarBelt g t (Set.mem_Ioi.mp ht).le]
    congr 1
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro θ _
    unfold azimuthIntegral
    simp_rw [mul_assoc, intervalIntegral.integral_mul_const]
    ring
  exact (hasDerivAt_angularAverage_sectionProfile g hg hr).congr_of_eventuallyEq he

private theorem fderiv_radius_axis_apply (F : ℝ × E → ℝ) (r : ℝ) (v : E)
    (hF : DifferentiableAt ℝ F (r, v)) (s : ℝ) (w : E) :
    fderiv ℝ F (r, v) (s, w) = deriv (fun t => F (t, v)) r * s +
      fderiv ℝ (fun z => F (r, z)) v w := by
  have h₁ : fderiv ℝ (fun t => F (t, v)) r =
      (fderiv ℝ F (r, v)).comp (ContinuousLinearMap.inl ℝ ℝ E) :=
    (hF.hasFDerivAt.comp r (hasFDerivAt_prodMk_left r v)).fderiv
  have h₂ : fderiv ℝ (fun z => F (r, z)) v =
      (fderiv ℝ F (r, v)).comp (ContinuousLinearMap.inr ℝ ℝ E) :=
    (hF.hasFDerivAt.comp v (hasFDerivAt_prodMk_right r v)).fderiv
  rw [← fderiv_eq_deriv_mul, h₁, h₂]
  change fderiv ℝ F (r, v) (s, w) = fderiv ℝ F (r, v) (s, 0) + fderiv ℝ F (r, v) (0, w)
  rw [← map_add]
  simp

/-- The exterior derivative is the sum of the radial contribution and the
variation in the observation axis at fixed radius. -/
theorem fderiv_transportedPolarDisplacement_apply (e : Ellipsoid)
    (lam mu : ℝ) (τ : Tensor 3) (j : Fin 3) (hμ : mu ≠ 0) (hLong : lam + 2 * mu ≠ 0)
    (T : E ≃ₗᵢ[ℝ] E) (u v : E) (hv : u + v ≠ 0) (r : ℝ) (hr : 1 < r)
    (s : ℝ) (w : E) :
    fderiv ℝ (Function.uncurry (transportedPolarDisplacement e lam mu τ j T u)) (r, v) (s, w) =
      polarBeltRadialDerivative (transportedDirectionResponse e lam mu τ j T u v) r * s +
        fderiv ℝ (transportedPolarDisplacement e lam mu τ j T u r) v w := by
  rw [fderiv_radius_axis_apply _ r v
    (differentiableAt_transportedPolarDisplacement e lam mu τ j hμ hLong T u v hv r hr)]
  simp only [Function.uncurry,
    (hasDerivAt_radius_transportedPolarDisplacement e lam mu τ j hμ hLong T u v hv r hr).deriv]

end LeanSolid.Elastostatics.Eshelby
