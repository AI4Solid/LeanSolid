module

public import LeanSolid.Elastostatics.Eshelby.EquatorScaling
public import LeanSolid.Elastostatics.Eshelby.FarField
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Rotation of an equator as its unit normal varies -/

@[expose] public section

namespace LeanSolid.Elastostatics.Eshelby

open scoped InnerProductSpace Topology

local notation "E" => EuclideanSpace ℝ (Fin 3)

/-- Transport by two reflections, first across the original equator and
then across the plane perpendicular to the sum of the normals. -/
noncomputable def equatorTransport (u n : E) : E ≃ₗᵢ[ℝ] E :=
  ((ℝ ∙ u)ᗮ.reflection).trans ((ℝ ∙ (u + n))ᗮ.reflection)

theorem equatorTransport_normal (u n : E) (h : ‖u‖ = ‖n‖) :
    equatorTransport u n u = n := by
  change (ℝ ∙ (u + n))ᗮ.reflection ((ℝ ∙ u)ᗮ.reflection u) = n
  rw [Submodule.reflection_orthogonalComplement_singleton_eq_neg, map_neg]
  have he : (ℝ ∙ (u + n))ᗮ.reflection u = -n := by
    have hn : ‖u‖ = ‖-n‖ := by rwa [norm_neg]
    simpa only [sub_neg_eq_add] using Submodule.reflection_sub hn
  rw [he, neg_neg]

theorem equatorTransport_apply_of_inner_eq_zero (u n z : E) (hz : ⟪u, z⟫_ℝ = 0) :
    equatorTransport u n z = z - (2 * ⟪u + n, z⟫_ℝ / ‖u + n‖ ^ 2) • (u + n) := by
  change (ℝ ∙ (u + n))ᗮ.reflection ((ℝ ∙ u)ᗮ.reflection z) = _
  have he : (ℝ ∙ u)ᗮ.reflection z = z :=
    Submodule.reflection_mem_subspace_eq_self
      (Submodule.mem_orthogonal_singleton_iff_inner_left.mpr (by rwa [real_inner_comm]))
  rw [he, Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply,
    neg_sub, two_smul ℕ, ← add_smul, ← two_mul, ← mul_div_assoc]
  simp only [RCLike.ofReal_real_eq_id, id_eq]

/-- At the original equator, moving the normal with velocity `v` moves each
tangent direction `z` by `-⟪v,z⟫ u` to first order. -/
theorem hasDerivAt_equatorTransport (u z v : E) (hu : ‖u‖ = 1)
    (hz : ⟪u, z⟫_ℝ = 0) (n : ℝ → E) (h₀ : n 0 = u) (hn : HasDerivAt n v 0) :
    HasDerivAt (fun t => equatorTransport u (n t) z) (-⟪v, z⟫_ℝ • u) 0 := by
  let w (t : ℝ) := u + n t
  have hw : HasDerivAt w v 0 := HasDerivAt.const_add u hn
  have hw₀ : w 0 = (2 : ℝ) • u := by rw [show w 0 = u + n 0 from rfl, h₀, two_smul]
  have hwNorm : ‖w 0‖ = 2 := by
    rw [hw₀, norm_smul, hu, mul_one, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
  have hwInner : ⟪w 0, z⟫_ℝ = 0 := by rw [hw₀, real_inner_smul_left, hz, mul_zero]
  have hi : HasDerivAt (fun t => ⟪w t, z⟫_ℝ) ⟪v, z⟫_ℝ 0 := by
    simpa only [inner_zero_right, zero_add] using hw.inner ℝ (hasDerivAt_const (0 : ℝ) z)
  have hden : ‖w 0‖ ^ 2 ≠ 0 := by rw [hwNorm]; norm_num
  have hd := (hi.const_mul 2).div hw.norm_sq hden
  have hcoef : HasDerivAt (fun t => 2 * ⟪w t, z⟫_ℝ / ‖w t‖ ^ 2) (⟪v, z⟫_ℝ / 2) 0 := by
    convert hd using 1
    rw [hwNorm, hwInner]
    ring
  have h := HasDerivAt.sub (hasDerivAt_const (0 : ℝ) z) (hcoef.smul hw)
  have he : 0 - ((2 * ⟪w 0, z⟫_ℝ / ‖w 0‖ ^ 2) • v + (⟪v, z⟫_ℝ / 2) • w 0) =
      -⟪v, z⟫_ℝ • u := by
    rw [hwInner, mul_zero, zero_div, zero_smul, zero_add, hw₀, zero_sub, smul_smul,
      div_mul_cancel₀ _ (by norm_num), neg_smul]
  rw [he] at h
  simp_rw [equatorTransport_apply_of_inner_eq_zero u _ z hz]
  exact h

/-- Unit direction along a line through the observation vector. -/
noncomputable def observationNormal (u v : E) (t : ℝ) : E :=
  ‖u + t • v‖⁻¹ • (u + t • v)

theorem observationNormal_zero (u v : E) (hu : ‖u‖ = 1) : observationNormal u v 0 = u := by
  simp [observationNormal, hu]

theorem norm_observationNormal {u v : E} {t : ℝ} (h : u + t • v ≠ 0) :
    ‖observationNormal u v t‖ = 1 := by
  have hn := norm_pos_iff.mpr h
  rw [observationNormal, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn), inv_mul_cancel₀ hn.ne']

theorem contDiffAt_observationNormal (u v : E) {t : ℝ} (h : u + t • v ≠ 0) :
    ContDiffAt ℝ 1 (observationNormal u v) t := by
  have hp : ContDiffAt ℝ 1 (fun s : ℝ => u + s • v) t :=
    contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)
  exact ((hp.norm ℝ h).inv (norm_ne_zero_iff.mpr h)).smul hp

/-- For tangent directions depending smoothly on azimuth, the transport
is jointly smooth wherever the sum of the two normals is nonzero. -/
theorem contDiffAt_equatorTransport_joint (u : E) (n z : ℝ → E) (p : ℝ × ℝ)
    (hn : ContDiffAt ℝ 1 n p.1) (hz : ContDiffAt ℝ 1 z p.2)
    (horth : ∀ φ, ⟪u, z φ⟫_ℝ = 0) (hne : u + n p.1 ≠ 0) :
    ContDiffAt ℝ 1 (fun q : ℝ × ℝ => equatorTransport u (n q.1) (z q.2)) p := by
  let w (q : ℝ × ℝ) := u + n q.1
  let Z (q : ℝ × ℝ) := z q.2
  have hw : ContDiffAt ℝ 1 w p := contDiffAt_const.add (hn.comp p contDiffAt_fst)
  have hZ : ContDiffAt ℝ 1 Z p := hz.comp p contDiffAt_snd
  have hden : ‖w p‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hne)
  have hcoef : ContDiffAt ℝ 1 (fun q => 2 * ⟪w q, Z q⟫_ℝ / ‖w q‖ ^ 2) p :=
    (contDiffAt_const.mul (hw.inner ℝ hZ)).div (hw.norm_sq ℝ) hden
  simp_rw [equatorTransport_apply_of_inner_eq_zero u _ _ (horth _)]
  exact hZ.sub (hcoef.smul hw)

private theorem hasDerivAt_observationLine (u v : E) :
    HasDerivAt (fun t : ℝ => u + t • v) v 0 := by
  have h := ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add u
  simp only [one_smul, id_eq] at h
  with_unfolding_all exact h

/-- The radial distance along the observation line has the radial component
of the line's velocity as its derivative at a unit vector. -/
theorem hasDerivAt_observationRadius (u v : E) (hu : ‖u‖ = 1) :
    HasDerivAt (fun t : ℝ => ‖u + t • v‖) ⟪u, v⟫_ℝ 0 := by
  have hp := hasDerivAt_observationLine u v
  have h := hp.norm_sq.sqrt (by simp [hu])
  have he : (2 * ⟪u, v⟫_ℝ) / (2 * (1 : ℝ)) = ⟪u, v⟫_ℝ := by ring
  simpa only [Real.sqrt_sq (norm_nonneg _), zero_smul, add_zero, hu, one_pow, Real.sqrt_one, he] using h

/-- Normalizing an observation vector removes the radial component of its
velocity. -/
theorem hasDerivAt_observationNormal (u v : E) (hu : ‖u‖ = 1) :
    HasDerivAt (observationNormal u v) (v - ⟪u, v⟫_ℝ • u) 0 := by
  have hp := hasDerivAt_observationLine u v
  have h := ((hasDerivAt_observationRadius u v hu).inv (by simp [hu])).smul hp
  simp only [Pi.inv_apply, zero_smul, add_zero, hu, inv_one, one_smul, one_pow, div_one, neg_smul] at h
  rw [sub_eq_add_neg]
  with_unfolding_all exact h

/-- The tangent velocity of a transported equator point depends only on
the original line's tangential velocity. -/
theorem hasDerivAt_equatorTransport_observationNormal (u z v : E) (hu : ‖u‖ = 1)
    (hz : ⟪u, z⟫_ℝ = 0) :
    HasDerivAt (fun t => equatorTransport u (observationNormal u v t) z)
      (-⟪v, z⟫_ℝ • u) 0 := by
  simpa only [inner_sub_left, real_inner_smul_left, hz, mul_zero, sub_zero] using
    hasDerivAt_equatorTransport u z (v - ⟪u, v⟫_ℝ • u) hu hz (observationNormal u v)
      (observationNormal_zero u v hu) (hasDerivAt_observationNormal u v hu)

/-- Differentiation of a transported equator integral with the inverse
observation radius as weight. -/
theorem hasDerivAt_radialWeighted_equatorIntegral (u v : E) (hu : ‖u‖ = 1)
    (z : ℝ → E) (hz : ContDiff ℝ 1 z) (hz₀ : ∀ φ, z φ ≠ 0)
    (horth : ∀ φ, ⟪u, z φ⟫_ℝ = 0) (A : E → ℝ)
    (hA : ContDiffOn ℝ 1 A {x | x ≠ 0}) :
    HasDerivAt (fun t : ℝ => ∫ φ in (0 : ℝ)..(2 * Real.pi),
      ‖u + t • v‖⁻¹ * A (equatorTransport u (observationNormal u v t) (z φ)))
      (∫ φ in (0 : ℝ)..(2 * Real.pi),
        -(⟪u, v⟫_ℝ * A (z φ) + ⟪v, z φ⟫_ℝ * fderiv ℝ A (z φ) u)) 0 := by
  let p (t : ℝ) := u + t • v
  let n := observationNormal u v
  let F (q : ℝ × ℝ) := ‖p q.1‖⁻¹ * A (equatorTransport u (n q.1) (z q.2))
  have hu₀ : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
  have hp₀ : p 0 = u := by simp [p]
  have hn₀ : n 0 = u := observationNormal_zero u v hu
  have hopen : IsOpen {x : E | x ≠ 0} := isClosed_singleton.isOpen_compl
  have h₁ : ∀ᶠ t in 𝓝 (0 : ℝ), p t ≠ 0 :=
    (hasDerivAt_observationLine u v).continuousAt (hopen.mem_nhds (show p 0 ≠ 0 by rwa [hp₀]))
  have h₂ : ∀ᶠ t in 𝓝 (0 : ℝ), u + n t ≠ 0 := by
    have hc : ContinuousAt (fun t => u + n t) 0 :=
      continuousAt_const.add (hasDerivAt_observationNormal u v hu).continuousAt
    apply hc (hopen.mem_nhds _)
    change u + n 0 ≠ 0
    rw [hn₀, ← two_smul ℝ]
    exact smul_ne_zero (by norm_num) hu₀
  obtain ⟨U, hU, hUopen, hU₀⟩ := mem_nhds_iff.mp (h₁.and h₂)
  have hF : ContDiffOn ℝ 1 F (U ×ˢ Set.univ) := by
    intro q hq
    obtain ⟨hp, hw⟩ := hU hq.1
    have hc : ContDiffAt ℝ 1 p q.1 := contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)
    have hr := ((hc.norm ℝ hp).inv (norm_ne_zero_iff.mpr hp)).comp q contDiffAt_fst
    have he := contDiffAt_equatorTransport_joint u n z q
      (contDiffAt_observationNormal u v hp) hz.contDiffAt horth hw
    have hAz := hA.contDiffAt (hopen.mem_nhds (show equatorTransport u (n q.1) (z q.2) ≠ 0 from
      fun h => hz₀ q.2 ((equatorTransport u (n q.1)).injective
        (h.trans (equatorTransport u (n q.1)).map_zero.symm))))
    exact (hr.mul (hAz.comp q he)).contDiffWithinAt
  have heq (φ : ℝ) : equatorTransport u (n 0) (z φ) = z φ := by
    rw [hn₀, equatorTransport_apply_of_inner_eq_zero u u _ (horth φ), inner_add_left,
      horth φ, add_zero, mul_zero, zero_div, zero_smul, sub_zero]
  have hd (φ : ℝ) : deriv (fun t => F (t, φ)) 0 =
      -(⟪u, v⟫_ℝ * A (z φ) + ⟪v, z φ⟫_ℝ * fderiv ℝ A (z φ) u) := by
    have ht := hasDerivAt_equatorTransport_observationNormal u (z φ) v hu (horth φ)
    have hAd := ((hA.contDiffAt (hopen.mem_nhds (hz₀ φ))).differentiableAt (by simp)).hasFDerivAt
    have hAc : HasDerivAt (fun t => A (equatorTransport u (n t) (z φ)))
        (fderiv ℝ A (z φ) (-⟪v, z φ⟫_ℝ • u)) 0 := by
      have h := hAd.comp_hasDerivAt_of_eq 0 ht (heq φ).symm
      with_unfolding_all exact h
    have hr := (hasDerivAt_observationRadius u v hu).inv (by simp [hu])
    have h := (hr.mul hAc).deriv
    change deriv (fun t => F (t, φ)) 0 = _ at h
    rw [h]
    simp only [heq, Pi.inv_apply, zero_smul, add_zero, hu, one_pow, div_one, inv_one, one_mul,
      map_smul, smul_eq_mul]
    ring
  have h := hasDerivAt_azimuthIntegral_parameter hUopen hU₀ F hF
  simpa only [hd] using h

end LeanSolid.Elastostatics.Eshelby
