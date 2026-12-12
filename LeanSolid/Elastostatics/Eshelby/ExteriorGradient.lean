module

public import LeanSolid.Elastostatics.Eshelby.ExteriorDisplacement
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.Ring

/-! # Cartesian differentiation of the exterior displacement -/

@[expose] public section

namespace LeanSolid.Elastostatics.Eshelby

open LeanSolid.Math Filter
open scoped Topology

local notation "E" => EuclideanSpace ℝ (Fin 3)

/-- The Euclidean vector in normalized ellipsoidal coordinates. -/
noncomputable def normalizedEuclidean (e : Ellipsoid) (x : Vector 3) : E :=
  WithLp.toLp 2 (e.normalized x)

private noncomputable def normalizationLinear (e : Ellipsoid) : Vector 3 →L[ℝ] E :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap.comp
    (Matrix.diagonal (fun i => (e.semiaxis i)⁻¹)).toLin'.toContinuousLinearMap

private theorem normalizationLinear_apply (e : Ellipsoid) (w : Vector 3) (i : Fin 3) :
    (normalizationLinear e w).ofLp i = w i / e.semiaxis i := by
  change (Matrix.diagonal (fun i => (e.semiaxis i)⁻¹)).mulVec w i = _
  simp [Matrix.mulVec_diagonal, div_eq_mul_inv, mul_comm]

private theorem hasFDerivAt_normalizedEuclidean (e : Ellipsoid) (x : Vector 3) :
    HasFDerivAt (normalizedEuclidean e) (normalizationLinear e) x := by
  let L := normalizationLinear e
  have he (y : Vector 3) : normalizedEuclidean e y = L y + -L e.center := by
    rw [← map_neg, ← map_add, ← sub_eq_add_neg]
    apply WithLp.ofLp_injective 2
    funext i
    change e.normalized y i = (normalizationLinear e (y - e.center)).ofLp i
    rw [normalizationLinear_apply]
    rfl
  exact ((L.hasFDerivAt (x := x)).add_const (-L e.center)).congr_of_eventuallyEq
    (Eventually.of_forall he)

theorem contDiff_normalizedEuclidean (e : Ellipsoid) : ContDiff ℝ ⊤ (normalizedEuclidean e) := by
  apply PiLp.contDiff_toLp.comp
  apply contDiff_pi.mpr
  intro i
  exact ((contDiff_apply ℝ (fun _ : Fin 3 => ℝ) i).sub contDiff_const).div_const _

/-- Radius and unit direction in the normalized ball coordinates. -/
noncomputable def cartesianPolarCoordinates (e : Ellipsoid) (x : Vector 3) : ℝ × E :=
  let z := normalizedEuclidean e x
  (‖z‖, ‖z‖⁻¹ • z)

theorem isOpen_normalizedEuclidean_ne_zero (e : Ellipsoid) :
    IsOpen {x | normalizedEuclidean e x ≠ 0} :=
  (isClosed_eq (contDiff_normalizedEuclidean e).continuous continuous_const).isOpen_compl

theorem contDiffOn_cartesianPolarCoordinates (e : Ellipsoid) :
    ContDiffOn ℝ ⊤ (cartesianPolarCoordinates e) {x | normalizedEuclidean e x ≠ 0} := by
  let U := {x | normalizedEuclidean e x ≠ 0}
  have hnorm : ContDiffOn ℝ ⊤ (fun x => ‖normalizedEuclidean e x‖) U :=
    (contDiff_normalizedEuclidean e).contDiffOn.norm ℝ (fun _ hx => hx)
  exact hnorm.prodMk ((hnorm.inv (fun _ hx => norm_ne_zero_iff.mpr hx)).smul
    (contDiff_normalizedEuclidean e).contDiffOn)

theorem norm_cartesianPolarCoordinates_snd (e : Ellipsoid) (x : Vector 3)
    (hx : normalizedEuclidean e x ≠ 0) : ‖(cartesianPolarCoordinates e x).2‖ = 1 := by
  change ‖‖normalizedEuclidean e x‖⁻¹ • normalizedEuclidean e x‖ = 1
  have h := norm_pos_iff.mpr hx
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h), inv_mul_cancel₀ h.ne']

theorem denormalized_cartesianPolarCoordinates (e : Ellipsoid) (x : Vector 3)
    (hx : normalizedEuclidean e x ≠ 0) :
    e.denormalized ((cartesianPolarCoordinates e x).1 • (cartesianPolarCoordinates e x).2.ofLp) = x := by
  have hn := norm_ne_zero_iff.mpr hx
  change e.denormalized (‖normalizedEuclidean e x‖ •
    (‖normalizedEuclidean e x‖⁻¹ • normalizedEuclidean e x).ofLp) = x
  rw [WithLp.ofLp_smul, smul_smul, mul_inv_cancel₀ hn, one_smul]
  exact e.denormalized_normalized x

theorem normalizedEuclidean_norm_sq (e : Ellipsoid) (x : Vector 3) :
    ‖normalizedEuclidean e x‖ ^ 2 = ∑ i, (e.normalized x i) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [normalizedEuclidean, Real.norm_eq_abs, sq_abs]

theorem cartesianPolarCoordinates_at_boundary (e : Ellipsoid) (x : Vector 3)
    (hx : ∑ i, (e.normalized x i) ^ 2 = 1) :
    cartesianPolarCoordinates e x = (1, normalizedEuclidean e x) := by
  have h := (normalizedEuclidean_norm_sq e x).trans hx
  have hn : ‖normalizedEuclidean e x‖ = 1 := by
    nlinarith [norm_nonneg (normalizedEuclidean e x)]
  simp only [cartesianPolarCoordinates, hn, inv_one, one_smul]

/-- At the ellipsoid surface the differential of the normalized radius
is pairing with the outward normal covector. -/
theorem fderiv_cartesianPolarCoordinates_fst_at_boundary (e : Ellipsoid) (x w : Vector 3)
    (hx : ∑ i, (e.normalized x i) ^ 2 = 1) :
    (fderiv ℝ (cartesianPolarCoordinates e) x w).1 =
      reciprocalDirection e (normalizedEuclidean e x) ⬝ᵥ w := by
  let u := normalizedEuclidean e x
  have hnorm : ‖u‖ = 1 := congrArg Prod.fst (cartesianPolarCoordinates_at_boundary e x hx)
  have hs : ‖normalizedEuclidean e x‖ ^ 2 ≠ 0 := by simp [show normalizedEuclidean e x = u from rfl, hnorm]
  have hd := (hasFDerivAt_normalizedEuclidean e x).norm_sq
  have hd' := hd.sqrt hs
  have he : (fun y => Real.sqrt (‖normalizedEuclidean e y‖ ^ 2)) =
      fun y => (cartesianPolarCoordinates e y).1 := by
    funext y
    exact Real.sqrt_sq (norm_nonneg _)
  rw [he] at hd'
  have hne : normalizedEuclidean e x ≠ 0 := fun h => by
    have hzero : u = 0 := h
    simp [hzero] at hnorm
  have hC : DifferentiableAt ℝ (cartesianPolarCoordinates e) x :=
    ((contDiffOn_cartesianPolarCoordinates e).contDiffAt
      ((isOpen_normalizedEuclidean_ne_zero e).mem_nhds hne)).differentiableAt (by simp)
  have hf := congrArg (fun L : Vector 3 →L[ℝ] ℝ => L w) (fderiv.fst hC)
  rw [hd'.fderiv] at hf
  rw [← show _ = (fderiv ℝ (cartesianPolarCoordinates e) x w).1 from hf]
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    smul_eq_mul, show normalizedEuclidean e x = u from rfl, hnorm, one_pow, Real.sqrt_one, mul_one]
  change (1 / (2 : ℝ)) * (2 • inner ℝ u (normalizationLinear e w)) = _
  rw [show (1 / (2 : ℝ)) * (2 • inner ℝ u (normalizationLinear e w)) =
      inner ℝ u (normalizationLinear e w) by rw [two_nsmul]; ring, PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Real.inner_apply, mul_comm]
  rw [normalizationLinear_apply, reciprocalDirection]
  ring

theorem angularDisplacement_eq_transportedPolarCoordinates (e : Ellipsoid)
    (lam mu : ℝ) (τ : Tensor 3) (j : Fin 3) (hμ : mu ≠ 0) (hLong : lam + 2 * mu ≠ 0)
    (T : E ≃ₗᵢ[ℝ] E) (u : E) (hu : ‖u‖ = 1)
    (hT : T (WithLp.toLp 2 (sphereDirection 0 0)) = u)
    (x : Vector 3) (hx : 1 ≤ (cartesianPolarCoordinates e x).1) :
    angularDisplacement e lam mu τ x j =
      Function.uncurry (transportedPolarDisplacement e lam mu τ j T u) (cartesianPolarCoordinates e x) := by
  have hne : normalizedEuclidean e x ≠ 0 := by
    intro hz
    exact (by norm_num : ¬ (1 : ℝ) ≤ 0) (by simpa [cartesianPolarCoordinates, hz] using hx)
  rw [Function.uncurry, transportedPolarDisplacement_eq_angularDisplacement e lam mu τ j hμ hLong
    T u _ (hu.trans (norm_cartesianPolarCoordinates_snd e x hne).symm) hT _ hx,
    denormalized_cartesianPolarCoordinates e x hne]

/-- The angular displacement is continuously differentiable at each point
strictly outside the ellipsoid. -/
theorem contDiffAt_angularDisplacement_exterior (e : Ellipsoid)
    (lam mu : ℝ) (τ : Tensor 3) (j : Fin 3) (hμ : mu ≠ 0) (hLong : lam + 2 * mu ≠ 0)
    (x : Vector 3) (hx : 1 < (cartesianPolarCoordinates e x).1) :
    ContDiffAt ℝ 1 (fun y => angularDisplacement e lam mu τ y j) x := by
  let C := cartesianPolarCoordinates e
  let u := (C x).2
  have hne : normalizedEuclidean e x ≠ 0 := by
    intro hz
    exact (by norm_num : ¬ (1 : ℝ) < 0) (by simpa [cartesianPolarCoordinates, hz] using hx)
  have hu : ‖u‖ = 1 := norm_cartesianPolarCoordinates_snd e x hne
  obtain ⟨T, hT⟩ := exists_polarFrame u hu
  have hu₀ : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
  have hs : u + u ≠ 0 := by
    rw [← two_smul ℝ]
    exact smul_ne_zero (by norm_num) hu₀
  have hCx : ContDiffAt ℝ 1 C x := ((contDiffOn_cartesianPolarCoordinates e).contDiffAt
    ((isOpen_normalizedEuclidean_ne_zero e).mem_nhds hne)).of_le (by simp)
  have hF := contDiffAt_transportedPolarDisplacement e lam mu τ j hμ hLong T u u hs (C x).1 hx
  have hd : ContDiffAt ℝ 1
      (Function.uncurry (transportedPolarDisplacement e lam mu τ j T u) ∘ C) x :=
    hF.comp x hCx
  apply hd.congr_of_eventuallyEq
  have hcont : ContinuousAt (fun y => (C y).1) x := hCx.continuousAt.fst
  filter_upwards [hcont.eventually_mem (Ioi_mem_nhds hx)] with y hy
  exact angularDisplacement_eq_transportedPolarCoordinates e lam mu τ j hμ hLong T u hu hT y
    (Set.mem_Ioi.mp hy).le

theorem fderiv_angularDisplacement_exterior_apply (e : Ellipsoid)
    (lam mu : ℝ) (τ : Tensor 3) (j : Fin 3) (hμ : mu ≠ 0) (hLong : lam + 2 * mu ≠ 0)
    (T : E ≃ₗᵢ[ℝ] E) (u : E) (hu : ‖u‖ = 1)
    (hT : T (WithLp.toLp 2 (sphereDirection 0 0)) = u)
    (x w : Vector 3) (hx : 1 < (cartesianPolarCoordinates e x).1)
    (haxis : u + (cartesianPolarCoordinates e x).2 ≠ 0) :
    let p := cartesianPolarCoordinates e x
    let dp := fderiv ℝ (cartesianPolarCoordinates e) x w
    fderiv ℝ (fun y => angularDisplacement e lam mu τ y j) x w =
      polarBeltRadialDerivative (transportedDirectionResponse e lam mu τ j T u p.2) p.1 * dp.1 +
        fderiv ℝ (transportedPolarDisplacement e lam mu τ j T u p.1) p.2 dp.2 := by
  intro p dp
  let C := cartesianPolarCoordinates e
  let F := Function.uncurry (transportedPolarDisplacement e lam mu τ j T u)
  have hne : normalizedEuclidean e x ≠ 0 := by
    intro hz
    exact (by norm_num : ¬ (1 : ℝ) < 0) (by simpa [cartesianPolarCoordinates, hz] using hx)
  have hCx : ContDiffAt ℝ ⊤ C x := (contDiffOn_cartesianPolarCoordinates e).contDiffAt
    ((isOpen_normalizedEuclidean_ne_zero e).mem_nhds hne)
  have hF : DifferentiableAt ℝ F p :=
    differentiableAt_transportedPolarDisplacement e lam mu τ j hμ hLong T u p.2 haxis p.1 hx
  have he : (fun y => angularDisplacement e lam mu τ y j) =ᶠ[𝓝 x] F ∘ C := by
    have hcont : ContinuousAt (fun y => (C y).1) x := hCx.continuousAt.fst
    filter_upwards [hcont.eventually_mem (Ioi_mem_nhds hx)] with y hy
    exact angularDisplacement_eq_transportedPolarCoordinates e lam mu τ j hμ hLong T u hu hT y
      (Set.mem_Ioi.mp hy).le
  rw [he.fderiv_eq]
  have hchain := (hF.hasFDerivAt.comp x (hCx.differentiableAt (by simp)).hasFDerivAt).fderiv
  rw [hchain]
  change fderiv ℝ F p (dp.1, dp.2) = _
  exact fderiv_transportedPolarDisplacement_apply e lam mu τ j hμ hLong T u p.2 haxis p.1 hx dp.1 dp.2

/-- The full Cartesian displacement differential has a limit along arbitrary
exterior approaches to the surface. The limit is given here by the radial
and axis contributions in the transported frame. -/
theorem tendsto_fderiv_angularDisplacement_exterior_apply (e : Ellipsoid)
    (lam mu : ℝ) (τ : Tensor 3) (j : Fin 3) (hμ : mu ≠ 0) (hLong : lam + 2 * mu ≠ 0)
    (x w : Vector 3) (hx : ∑ i, (e.normalized x i) ^ 2 = 1)
    (T : E ≃ₗᵢ[ℝ] E) (hT : T (WithLp.toLp 2 (sphereDirection 0 0)) = normalizedEuclidean e x) :
    let u := normalizedEuclidean e x
    let dp := fderiv ℝ (cartesianPolarCoordinates e) x w
    Tendsto (fun y => fderiv ℝ (fun z => angularDisplacement e lam mu τ z j) y w)
      (𝓝[{y | 1 < (cartesianPolarCoordinates e y).1}] x)
      (𝓝 (polarBeltRadialDerivative (transportedDirectionResponse e lam mu τ j T u u) 1 * dp.1 +
        fderiv ℝ (transportedPolarDisplacement e lam mu τ j T u 1) u dp.2)) := by
  intro u dp
  let C := cartesianPolarCoordinates e
  let D (y : Vector 3) := fderiv ℝ C y w
  let R (p : ℝ × E) := polarBeltRadialDerivative
    (transportedDirectionResponse e lam mu τ j T u p.2) p.1
  let A (p : ℝ × E) := fderiv ℝ (transportedPolarDisplacement e lam mu τ j T u p.1) p.2
  have hCx : C x = (1, u) := cartesianPolarCoordinates_at_boundary e x hx
  have hn : ‖u‖ = 1 := congrArg Prod.fst hCx
  have hne : u ≠ 0 := fun h => by simp [h] at hn
  have huu : u + u ≠ 0 := by
    rw [← two_smul ℝ]
    exact smul_ne_zero (by norm_num) hne
  have hCd : ContDiffAt ℝ ⊤ C x := (contDiffOn_cartesianPolarCoordinates e).contDiffAt
    ((isOpen_normalizedEuclidean_ne_zero e).mem_nhds hne)
  have hR : ContinuousAt R (C x) := by
    rw [hCx]
    exact continuousAt_radialDerivative_transportedPolarDisplacement e lam mu τ j hμ hLong T u huu
  have hA : ContinuousAt A (C x) := by
    rw [hCx]
    exact continuousAt_axisDerivative_transportedPolarDisplacement e lam mu τ j hμ hLong T u huu
  have hD : ContinuousAt D x := (hCd.continuousAt_fderiv (by simp)).clm_apply continuousAt_const
  have hcont : ContinuousAt (fun y => R (C y) * (D y).1 + A (C y) (D y).2) x :=
    ((hR.comp hCd.continuousAt).mul hD.fst).add ((hA.comp hCd.continuousAt).clm_apply hD.snd)
  have hlim := hcont.continuousWithinAt
    (s := {y | 1 < (C y).1})
  have he : (fun y => R (C y) * (D y).1 + A (C y) (D y).2) =ᶠ[𝓝[{y | 1 < (C y).1}] x]
      fun y => fderiv ℝ (fun z => angularDisplacement e lam mu τ z j) y w := by
    have hopen : IsOpen {v : E | u + v ≠ 0} :=
      (isClosed_eq (continuous_const.add continuous_id) continuous_const).isOpen_compl
    have hnear : ∀ᶠ y in 𝓝 x, u + (C y).2 ≠ 0 :=
      hCd.continuousAt.snd.eventually_mem (hopen.mem_nhds (by rw [hCx]; exact huu))
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hnear] with y hy haxis
    exact (fderiv_angularDisplacement_exterior_apply e lam mu τ j hμ hLong T u hn hT y w hy haxis).symm
  have h := hlim.tendsto.congr' he
  simpa only [hCx, R, A, D, dp, C] using h

private theorem differentiableAt_transportedPolarDisplacement_one (e : Ellipsoid)
    (lam mu : ℝ) (τ : Tensor 3) (j : Fin 3) (hμ : mu ≠ 0) (hLong : lam + 2 * mu ≠ 0)
    (T : E ≃ₗᵢ[ℝ] E) (u : E) (hu : u + u ≠ 0) :
    DifferentiableAt ℝ (transportedPolarDisplacement e lam mu τ j T u 1) u := by
  let B (p : E × (ℝ × ℝ)) := ∫ θ in p.2.1..p.2.2,
    azimuthIntegral (transportedDirectionResponse e lam mu τ j T u p.1) θ *
      Real.cos θ * Real.sin θ
  let a : ℝ × ℝ := (Real.arccos (1 : ℝ)⁻¹, Real.arccos (-(1 : ℝ)⁻¹))
  have hs : IsOpen ({v : E | u + v ≠ 0} ×ˢ (Set.univ : Set (ℝ × ℝ))) :=
    (isClosed_eq (continuous_const.add continuous_id) continuous_const).isOpen_compl.prod isOpen_univ
  have hB : DifferentiableAt ℝ B (u, a) :=
    ((contDiffOn_transportedPolarBelt e lam mu τ j hμ hLong T u).contDiffAt
      (hs.mem_nhds ⟨hu, Set.mem_univ _⟩)).differentiableAt (by simp)
  have h := (hB.hasFDerivAt.comp u (hasFDerivAt_prodMk_left (𝕜 := ℝ) u a)).differentiableAt
  change DifferentiableAt ℝ (fun v => (1 : ℝ) * B (v, a) / (4 * Real.pi)) u
  simpa only [one_mul, div_eq_mul_inv, Function.comp_def] using h.mul_const ((4 * Real.pi)⁻¹)

private theorem denormalized_smul_sub_center (e : Ellipsoid) (r : ℝ) (v : Vector 3) :
    e.denormalized (r • v) - e.center = r • (e.denormalized v - e.center) := by
  funext i
  simp only [Pi.sub_apply, Pi.smul_apply, Ellipsoid.denormalized, add_sub_cancel_left, smul_eq_mul]
  ring

/-- The axis contribution at the surface is the affine gradient applied to
the part of the differential left after removing radial motion. -/
theorem fderiv_axis_transportedPolarDisplacement_boundary_apply (e : Ellipsoid)
    (lam mu : ℝ) (τ : Tensor 3) (j : Fin 3) (hμ : mu ≠ 0) (hLong : lam + 2 * mu ≠ 0)
    (x w : Vector 3) (hx : ∑ i, (e.normalized x i) ^ 2 = 1)
    (T : E ≃ₗᵢ[ℝ] E) (hT : T (WithLp.toLp 2 (sphereDirection 0 0)) = normalizedEuclidean e x) :
    let u := normalizedEuclidean e x
    let dp := fderiv ℝ (cartesianPolarCoordinates e) x w
    fderiv ℝ (transportedPolarDisplacement e lam mu τ j T u 1) u dp.2 =
      (angularGradient e lam mu τ).mulVec w j -
        (angularGradient e lam mu τ).mulVec (x - e.center) j * dp.1 := by
  intro u dp
  let C := cartesianPolarCoordinates e
  let F := transportedPolarDisplacement e lam mu τ j T u 1
  let M := angularGradient e lam mu τ
  let L : Vector 3 →L[ℝ] ℝ := (ContinuousLinearMap.proj j).comp M.toLin'.toContinuousLinearMap
  have hCx : C x = (1, u) := cartesianPolarCoordinates_at_boundary e x hx
  have hn : ‖u‖ = 1 := congrArg Prod.fst hCx
  have hne : u ≠ 0 := fun hh => by simp [hh] at hn
  have huu : u + u ≠ 0 := by
    rw [← two_smul ℝ]
    exact smul_ne_zero (by norm_num) hne
  have hC : DifferentiableAt ℝ C x := ((contDiffOn_cartesianPolarCoordinates e).contDiffAt
    ((isOpen_normalizedEuclidean_ne_zero e).mem_nhds hne)).differentiableAt (by simp)
  have hF : DifferentiableAt ℝ F u :=
    differentiableAt_transportedPolarDisplacement_one e lam mu τ j hμ hLong T u huu
  have hV : HasFDerivAt (fun y => (C y).2) ((ContinuousLinearMap.snd ℝ ℝ E).comp (fderiv ℝ C x)) x :=
    hC.hasFDerivAt.snd
  have hFc : HasFDerivAt (fun y => F (C y).2)
      ((fderiv ℝ F u).comp ((ContinuousLinearMap.snd ℝ ℝ E).comp (fderiv ℝ C x))) x := by
    have hvalue : (C x).2 = u := congrArg Prod.snd hCx
    have hFu : HasFDerivAt F (fderiv ℝ F u) (C x).2 := by
      rw [hvalue]
      exact hF.hasFDerivAt
    exact hFu.comp x hV
  have hR := hC.hasFDerivAt.fst
  have hprod := hR.mul hFc
  have hlocal (y : Vector 3) (hy : normalizedEuclidean e y ≠ 0) :
      (C y).1 * F (C y).2 = L (y - e.center) := by
    let v := (C y).2
    let z := e.denormalized v.ofLp
    have hv := norm_cartesianPolarCoordinates_snd e y hy
    have hz : ∑ i, (e.normalized z i) ^ 2 = 1 := by
      have he : normalizedEuclidean e z = v := by
        simp [normalizedEuclidean, z, e.normalized_denormalized]
      rw [← normalizedEuclidean_norm_sq, he, hv, one_pow]
    have hFz : F v = L (z - e.center) := by
      change transportedPolarDisplacement e lam mu τ j T u 1 v = _
      rw [transportedPolarDisplacement_eq_angularDisplacement e lam mu τ j hμ hLong T u v
        (hn.trans hv.symm) hT 1 le_rfl, one_smul,
        angularDisplacement_eq_mulVec_of_boundary e lam mu τ hμ hLong z hz]
      rfl
    have hyc : y - e.center = (C y).1 • (z - e.center) := by
      rw [← denormalized_smul_sub_center, denormalized_cartesianPolarCoordinates e y hy]
    change (C y).1 * F v = _
    rw [hFz, hyc, map_smul, smul_eq_mul]
  have hnear : (fun y => L y + -L e.center) =ᶠ[𝓝 x] fun y => (C y).1 * F (C y).2 := by
    filter_upwards [(isOpen_normalizedEuclidean_ne_zero e).mem_nhds hne] with y hy
    rw [hlocal y hy, map_sub, sub_eq_add_neg]
  have hl := ((L.hasFDerivAt (x := x)).add_const (-L e.center)).congr_of_eventuallyEq hnear.symm
  have he := congrArg (fun A : Vector 3 →L[ℝ] ℝ => A w) (hprod.fderiv.symm.trans hl.fderiv)
  have hval : F u = L (x - e.center) := by
    have h := hlocal x hne
    rwa [hCx, one_mul] at h
  change (C x).1 • fderiv ℝ F u dp.2 + F (C x).2 • dp.1 = L w at he
  rw [hCx, one_smul, hval, smul_eq_mul] at he
  change fderiv ℝ F u dp.2 = L w - L (x - e.center) * dp.1
  exact eq_sub_of_add_eq he

/-- The exterior Cartesian differential converges to the rank-one interface
jump formula for every approach through the matrix. -/
theorem tendsto_fderiv_angularDisplacement_boundaryGradient_apply (e : Ellipsoid)
    (lam mu : ℝ) (τ : Tensor 3) (j : Fin 3) (hμ : mu ≠ 0) (hLong : lam + 2 * mu ≠ 0)
    (x w : Vector 3) (hx : ∑ i, (e.normalized x i) ^ 2 = 1) :
    Tendsto (fun y => fderiv ℝ (fun z => angularDisplacement e lam mu τ z j) y w)
      (𝓝[{y | 1 < (cartesianPolarCoordinates e y).1}] x)
      (𝓝 ((exteriorBoundaryGradient e lam mu τ (normalizedEuclidean e x)).mulVec w j)) := by
  let u := normalizedEuclidean e x
  let dp := fderiv ℝ (cartesianPolarCoordinates e) x w
  have hu : ‖u‖ = 1 := congrArg Prod.fst (cartesianPolarCoordinates_at_boundary e x hx)
  obtain ⟨T, hT⟩ := exists_polarFrame u hu
  have h := tendsto_fderiv_angularDisplacement_exterior_apply e lam mu τ j hμ hLong x w hx T hT
  change Tendsto _ _ (𝓝 (polarBeltRadialDerivative (transportedDirectionResponse e lam mu τ j T u u) 1 * dp.1 +
    fderiv ℝ (transportedPolarDisplacement e lam mu τ j T u 1) u dp.2)) at h
  have haxis := fderiv_axis_transportedPolarDisplacement_boundary_apply e lam mu τ j hμ hLong x w hx T hT
  change fderiv ℝ (transportedPolarDisplacement e lam mu τ j T u 1) u dp.2 = _ at haxis
  rw [haxis] at h
  let R := T.trans (directionFrameTransport u u)
  have hR : R (WithLp.toLp 2 (sphereDirection 0 0)) = u := by
    change directionFrameTransport u u (T (WithLp.toLp 2 (sphereDirection 0 0))) = u
    rw [hT, directionFrameTransport_eq u u rfl]
  have hrad := polarBeltRadialDerivative_eq_boundary e lam mu τ j hμ hLong u hu R hR
  change polarBeltRadialDerivative (transportedDirectionResponse e lam mu τ j T u u) 1 = _ at hrad
  have hcoord : e.denormalized u.ofLp = x := e.denormalized_normalized x
  rw [hrad, hcoord] at h
  have hd : dp.1 = reciprocalDirection e u ⬝ᵥ w :=
    fderiv_cartesianPolarCoordinates_fst_at_boundary e x w hx
  convert h using 2
  rw [exteriorBoundaryGradient, Matrix.add_mulVec, Matrix.vecMulVec_mulVec, ← hd]
  simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, op_smul_eq_mul, dp, u]
  ring

/-- The Cartesian displacement gradient has an exterior trace at each point
of the ellipsoid surface. -/
theorem tendsto_displacementGradient_exterior_boundary (e : Ellipsoid)
    (lam mu : ℝ) (τ : Tensor 3) (hμ : mu ≠ 0) (hLong : lam + 2 * mu ≠ 0)
    (x : Vector 3) (hx : ∑ i, (e.normalized x i) ^ 2 = 1) :
    Tendsto (LinearElasticity.displacementGradient (angularDisplacement e lam mu τ))
      (𝓝[{y | 1 < ∑ i, (e.normalized y i) ^ 2}] x)
      (𝓝 (exteriorBoundaryGradient e lam mu τ (normalizedEuclidean e x))) := by
  have he : {y | 1 < (cartesianPolarCoordinates e y).1} =
      {y | 1 < ∑ i, (e.normalized y i) ^ 2} := by
    ext y
    change 1 < ‖normalizedEuclidean e y‖ ↔ 1 < ∑ i, (e.normalized y i) ^ 2
    rw [← normalizedEuclidean_norm_sq]
    simpa only [one_pow] using (pow_lt_pow_iff_left₀ (a := (1 : ℝ))
      (b := ‖normalizedEuclidean e y‖) zero_le_one (norm_nonneg _) (by decide : (2 : ℕ) ≠ 0)).symm
  apply tendsto_pi_nhds.mpr
  intro j
  apply tendsto_pi_nhds.mpr
  intro i
  have h := tendsto_fderiv_angularDisplacement_boundaryGradient_apply e lam mu τ j hμ hLong
    x (Pi.single i 1) hx
  rw [he, Matrix.mulVec_single_one] at h
  exact h

/-- The exterior strain trace is the symmetric part of the explicit
boundary gradient. -/
theorem tendsto_strainField_exterior_boundary (e : Ellipsoid)
    (lam mu : ℝ) (τ : Tensor 3) (hμ : mu ≠ 0) (hLong : lam + 2 * mu ≠ 0)
    (x : Vector 3) (hx : ∑ i, (e.normalized x i) ^ 2 = 1) :
    Tendsto (LinearElasticity.strainField (angularDisplacement e lam mu τ))
      (𝓝[{y | 1 < ∑ i, (e.normalized y i) ^ 2}] x)
      (𝓝 (symPart (exteriorBoundaryGradient e lam mu τ (normalizedEuclidean e x)))) := by
  have hs : Continuous (symPart : Tensor 3 → Tensor 3) := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    change Continuous (fun G : Tensor 3 => (1 / 2 : ℝ) * (G i j + G j i))
    have hc (k l : Fin 3) : Continuous (fun G : Tensor 3 => G k l) :=
      Continuous.comp (f := fun G : Tensor 3 => G k) (continuous_apply l) (continuous_apply k)
    exact continuous_const.mul ((hc i j).add (hc j i))
  exact hs.continuousAt.tendsto.comp (tendsto_displacementGradient_exterior_boundary e lam mu τ hμ hLong x hx)

/-- Vanishing classical strain in the open exterior forces the affine
interior displacement to have zero symmetric gradient. -/
theorem symPart_angularGradient_eq_zero_of_exteriorStrain_eq_zero
    (e : Ellipsoid) (lam mu : ℝ) (τ : Tensor 3)
    (hμ : mu ≠ 0) (hLong : lam + 2 * mu ≠ 0)
    (h : ∀ y : Vector 3, 1 < ∑ i, (e.normalized y i) ^ 2 →
      LinearElasticity.strainField (angularDisplacement e lam mu τ) y = 0) :
    symPart (angularGradient e lam mu τ) = 0 := by
  apply symPart_angularGradient_eq_zero_of_axial_exteriorTrace
  intro k
  let u : E := EuclideanSpace.single k 1
  let ray (r : ℝ) : Vector 3 := e.denormalized (r • u.ofLp)
  have hnorm (r : ℝ) : ∑ i, (e.normalized (ray r) i) ^ 2 = r ^ 2 := by
    rw [show e.normalized (ray r) = r • u.ofLp from e.normalized_denormalized _]
    simp [u, EuclideanSpace.single, PiLp.ofLp_single, Pi.single_apply, mul_ite]
  have hx : ∑ i, (e.normalized (ray 1) i) ^ 2 = 1 := by rw [hnorm, one_pow]
  have hu : normalizedEuclidean e (ray 1) = u := by
    simp [normalizedEuclidean, ray, e.normalized_denormalized]
  have hc : Continuous ray := by
    unfold ray Ellipsoid.denormalized
    exact continuous_pi fun i => continuous_const.add
      (continuous_const.mul (continuous_id.mul continuous_const))
  have hr : Tendsto ray (𝓝[Set.Ioi (1 : ℝ)] 1)
      (𝓝[{y | 1 < ∑ i, (e.normalized y i) ^ 2}] (ray 1)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with r (hr : 1 < r)
    show 1 < ∑ i, (e.normalized (ray r) i) ^ 2
    rw [hnorm]
    nlinarith
  have ht := ((tendsto_strainField_exterior_boundary e lam mu τ hμ hLong (ray 1) hx).comp hr)
  rw [hu] at ht
  have hz : Tendsto (fun r => LinearElasticity.strainField (angularDisplacement e lam mu τ) (ray r))
      (𝓝[Set.Ioi (1 : ℝ)] 1) (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with r (hr : 1 < r)
    exact (h (ray r) (by rw [hnorm]; nlinarith)).symm
  exact tendsto_nhds_unique ht hz

/-- An almost-everywhere exterior strain identity with zero suffices for
the axial trace test, because the exterior strain is continuous. -/
theorem symPart_angularGradient_eq_zero_of_exteriorStrain_ae_zero
    (e : Ellipsoid) (lam mu : ℝ) (τ : Tensor 3)
    (hμ : mu ≠ 0) (hLong : lam + 2 * mu ≠ 0)
    (h : LinearElasticity.strainField (angularDisplacement e lam mu τ) =ᵐ[
      MeasureTheory.volume.restrict {y | 1 < (cartesianPolarCoordinates e y).1}]
        fun _ => 0) :
    symPart (angularGradient e lam mu τ) = 0 := by
  let Ω := {y | 1 < (cartesianPolarCoordinates e y).1}
  have hΩ : IsOpen Ω := isOpen_lt continuous_const (contDiff_normalizedEuclidean e).continuous.norm
  have hp (i j : Fin 3) : ContinuousOn
      (partialDeriv (fun y => angularDisplacement e lam mu τ y i) j) Ω := by
    have hd : ContDiffOn ℝ 1 (fun y => angularDisplacement e lam mu τ y i) Ω :=
      fun y hy => (contDiffAt_angularDisplacement_exterior e lam mu τ i hμ hLong y hy).contDiffWithinAt
    exact (hd.continuousOn_fderiv_of_isOpen hΩ le_rfl).clm_apply continuousOn_const
  have hc : ContinuousOn (LinearElasticity.strainField (angularDisplacement e lam mu τ)) Ω := by
    apply continuousOn_pi.mpr
    intro i
    apply continuousOn_pi.mpr
    intro j
    simp only [LinearElasticity.strainField_apply]
    exact continuousOn_const.mul ((hp i j).add (hp j i))
  have hz := MeasureTheory.Measure.eqOn_open_of_ae_eq h hΩ hc continuousOn_const
  apply symPart_angularGradient_eq_zero_of_exteriorStrain_eq_zero e lam mu τ hμ hLong
  intro y hy
  apply hz
  change 1 < ‖normalizedEuclidean e y‖
  rw [← normalizedEuclidean_norm_sq] at hy
  nlinarith [norm_nonneg (normalizedEuclidean e y)]

/-- The matrix stress immediately outside the inclusion is obtained by
applying matrix stiffness to the exterior strain trace. -/
theorem tendsto_stress_exterior_boundary (e : Ellipsoid)
    (lam mu : ℝ) (τ : Tensor 3) (hμ : mu ≠ 0) (hLong : lam + 2 * mu ≠ 0)
    (x : Vector 3) (hx : ∑ i, (e.normalized x i) ^ 2 = 1) :
    Tendsto (fun y => LinearElasticity.stress lam mu
      (LinearElasticity.strainField (angularDisplacement e lam mu τ) y))
      (𝓝[{y | 1 < ∑ i, (e.normalized y i) ^ 2}] x)
      (𝓝 (LinearElasticity.stress lam mu
        (symPart (exteriorBoundaryGradient e lam mu τ (normalizedEuclidean e x))))) :=
  (LinearElasticity.stiffness 3 lam mu).toContinuousLinearMap.continuous.continuousAt.tendsto.comp
    (tendsto_strainField_exterior_boundary e lam mu τ hμ hLong x hx)

end LeanSolid.Elastostatics.Eshelby
