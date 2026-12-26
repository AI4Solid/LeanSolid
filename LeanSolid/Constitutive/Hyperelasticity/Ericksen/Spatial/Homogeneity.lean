module

public import LeanSolid.Constitutive.Hyperelasticity.Ericksen.Spatial.Reconstruction
public import LeanSolid.Constitutive.Hyperelasticity.Ericksen.Spatial.Classification
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Connected.Clopen

/-!
# Constant spatial metrics and homogeneous deformations

The last step of Ericksen §3 is geometric. We first compare realizations of a
constant metric, then prove the result for a given deformation by using its
local inverse charts. Only the final two consequences use admissibility.
-/

@[expose] public section

noncomputable section
namespace LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial.Homogeneity

open LeanSolid.ContinuumMechanics
open LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial.Reconstruction

variable {Ω D : Set V} {χ ψ : V → V} {c : V → Mat}
variable {X : V} {a : Mat}

open Filter
open scoped Matrix Matrix.Norms.Operator Topology

/-- A linear map with positive determinant is affine with translation zero. -/
theorem linear_affine {G : Mat} (hg : 0 < G.det) :
    IsAffineOn D (fun x => G.mulVec x) :=
  ⟨G, 0, hg, fun _ _ => (add_zero _).symm⟩

/-- A fixed Gram factor gives linear material coordinates on the whole open set. -/
theorem linear_development (ho : IsOpen D) (ha : a.PosDef) (he : ∀ x ∈ D, c x = a) :
    ∃ G : Mat, 0 < G.det ∧ rightCauchyGreen G = a ∧
      IsDevelopmentOn D c (fun x => G.mulVec x) := by
  obtain ⟨G,hg,hgram⟩ := gram_of_posDef ha
  have hF (x : V) : deformationGradient (fun y => G.mulVec y) x = G :=
    gradient_linear (asLinear G).hasFDerivAt
  refine ⟨G,hg,hgram,ho,⟨(asLinear G).contDiff.contDiffOn,?_⟩,?_⟩
  · intro x _
    rw [hF]
    exact hg
  · intro x hx
    rw [spatialMetric, hF, hgram, he x hx]

/-- Rigidity relative to the linear realization fixes a single affine formula. -/
theorem affine_of_constant_development (hd : IsConnected D) (hp : IsDevelopmentOn D c ψ)
    (ha : a.PosDef) (he : ∀ x ∈ D, c x = a) : IsAffineOn D ψ := by
  obtain ⟨G,hG,_,h₀⟩ := linear_development hp.1 ha he
  obtain ⟨Q,b,hQ,hψ⟩ := developments_rigid hd (metric_of_development hp) h₀ hp
  refine ⟨Q * G,b,?_,?_⟩
  · rw [Matrix.det_mul, hQ.2, one_mul]
    exact hG
  · intro x hx
    rw [hψ x hx, Matrix.mulVec_mulVec]

theorem constant_of_affine_development (hp : IsDevelopmentOn D c ψ) (h : IsAffineOn D ψ) :
    ∃ a : Mat, a.PosDef ∧ ∀ x ∈ D, c x = a := by
  obtain ⟨B,b,hB,he⟩ := h
  refine ⟨rightCauchyGreen B, rightCauchyGreen_posDef B hB.ne', ?_⟩
  intro x hx
  rw [← hp.2.2 hx, spatialMetric, gradient_of_affine_on hp.1 he hx]

/-- Constancy characterizes affine material coordinates, even without prior injectivity. -/
theorem development_constant_iff_affine (hd : IsConnected D) (hp : IsDevelopmentOn D c ψ) :
    (∃ a : Mat, a.PosDef ∧ ∀ x ∈ D, c x = a) ↔ IsAffineOn D ψ := by
  constructor
  · rintro ⟨a,ha,he⟩
    exact affine_of_constant_development hd hp ha he
  · exact constant_of_affine_development hp

/-- Pull an affine formula back through a left inverse, including its translation. -/
theorem affine_of_affine_left_inverse (hm : Set.MapsTo χ Ω D)
    (hi : Set.LeftInvOn ψ χ Ω) (ha : IsAffineOn D ψ) : IsAffineOn Ω χ := by
  obtain ⟨B,b,hB,hψ⟩ := ha
  have hu : IsUnit B.det := isUnit_iff_ne_zero.mpr hB.ne'
  refine ⟨B⁻¹, -((B⁻¹).mulVec b), ?_, ?_⟩
  · rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
    exact inv_pos.mpr hB
  · intro X hx
    have he := (hψ _ (hm hx)).symm.trans (hi hx)
    have ht := congrArg (B⁻¹).mulVec he
    rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul B hu,
      Matrix.one_mulVec] at ht
    rw [← sub_eq_add_neg]
    exact eq_sub_of_add_eq ht

/-- Affineness passes in both directions through the specified inverse chart. -/
theorem inverse_affine_iff (hi : IsInverseChart Ω χ ψ) :
    IsAffineOn (χ '' Ω) ψ ↔ IsAffineOn Ω χ := by
  have hinv := hi.2.2.1
  exact ⟨affine_of_affine_left_inverse (fun _ hx => Set.mem_image_of_mem χ hx) hinv.1,
    affine_of_affine_left_inverse (hinv.1.mapsTo (Set.Subset.refl _)) hinv.symm.1⟩

/-- Ericksen §3 for a specified reconstruction of the spatial metric. -/
theorem reconstruction_constant_iff_affine (hr : IsReconstructionOn D c Ω χ ψ) :
    (∃ a : Mat, a.PosDef ∧ ∀ x ∈ D, c x = a) ↔ IsAffineOn Ω χ := by
  obtain ⟨hΩ,hχ,hi,rfl,he⟩ := hr
  have hd := hΩ.2.image χ hχ.1.continuousOn
  have hp : IsDevelopmentOn (χ '' Ω) c ψ := ⟨hi.2.1, (flip_chart hχ hi).1, he⟩
  exact (development_constant_iff_affine hd hp).trans (inverse_affine_iff hi)

/-- A constant positive metric admits a homogeneous reconstruction with image exactly D. -/
theorem constant_iff_affine_reconstruction (ho : IsOpen D) (hd : IsConnected D) :
    (∃ a : Mat, a.PosDef ∧ ∀ x ∈ D, c x = a) ↔
      ∃ (Ω : Set V) (χ ψ : V → V), IsReconstructionOn D c Ω χ ψ ∧ IsAffineOn Ω χ := by
  constructor
  · rintro ⟨a,ha,he⟩
    obtain ⟨G,hG,_,hp⟩ := linear_development ho ha he
    have hi := affine_injOn (linear_affine (D := D) hG)
    obtain ⟨Ω,χ,hr⟩ := (reconstruction_iff_injective hd _).mpr ⟨hp,hi⟩
    exact ⟨Ω,χ,_,hr,(reconstruction_constant_iff_affine hr).mp ⟨a,ha,he⟩⟩
  · rintro ⟨Ω,χ,ψ,hr,hχ⟩
    exact (reconstruction_constant_iff_affine hr).mpr hχ

/-- Shrink a local inverse chart to a connected neighborhood of a prescribed point. -/
theorem connected_inverse_neighborhood (ho : IsOpen Ω) (hχ : IsDeformationOn Ω χ) (hX : X ∈ Ω) :
    ∃ (U : Set V) (ψ : V → V), U ⊆ Ω ∧ X ∈ U ∧ IsConnected U ∧ IsInverseChart U χ ψ := by
  obtain ⟨S,hs,hXS,ψ,hi⟩ := inverse_cover ho hχ X hX
  obtain ⟨r,hr,hrS⟩ := Metric.mem_nhds_iff.mp (hi.1.mem_nhds hXS)
  have hsub := hrS.trans hs
  have hinj := hi.2.2.1.1.injOn.mono hrS
  exact ⟨Metric.ball X r, _, hsub, Metric.mem_ball_self hr, Metric.isConnected_ball hr,
    inverse_chart_of_injOn Metric.isOpen_ball (restrict_deformation hχ hsub) hinj⟩

/-- The value and gradient recover the same affine parameters at every interior point. -/
theorem affine_parameters (ho : IsOpen Ω) {A : Mat} {b : V}
    (he : ∀ Y ∈ Ω, χ Y = A.mulVec Y + b) (hx : X ∈ Ω) :
    (deformationGradient χ X, χ X - (deformationGradient χ X).mulVec X) = (A,b) := by
  rw [gradient_of_affine_on ho he hx, he X hx, add_sub_cancel_left]

theorem parameters_agree (hd : IsConnected Ω) (hl : ∀ X ∈ Ω,
    ∃ U : Set V, U ⊆ Ω ∧ X ∈ U ∧ IsOpen U ∧ IsAffineOn U χ)
    {Y : V} (hx : X ∈ Ω) (hy : Y ∈ Ω) :
    (deformationGradient χ X, χ X - (deformationGradient χ X).mulVec X) =
    (deformationGradient χ Y, χ Y - (deformationGradient χ Y).mulVec Y) := by
  let p := fun Z => (deformationGradient χ Z, χ Z - (deformationGradient χ Z).mulVec Z)
  have hnear (Z : V) (hz : Z ∈ Ω) : ∀ᶠ W in 𝓝[Ω] Z, p Z = p W := by
    obtain ⟨U,_,hzu,ho,A,b,_,he⟩ := hl Z hz
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hzu)] with W hw
    exact (affine_parameters ho he hzu).trans (affine_parameters ho he hw).symm
  exact hd.isPreconnected.induction₂ (fun Z W => p Z = p W) hnear
    (fun _ _ _ _ _ _ h k => h.trans k) (fun _ _ _ _ h => h.symm) hx hy

/-- Connectedness glues the local affine formulas, including their translations. -/
theorem affine_of_locally_affine (hd : IsConnected Ω) (hl : ∀ X ∈ Ω,
    ∃ U : Set V, U ⊆ Ω ∧ X ∈ U ∧ IsOpen U ∧ IsAffineOn U χ) :
    IsAffineOn Ω χ := by
  obtain ⟨X,hx⟩ := hd.nonempty
  obtain ⟨U,_,hxU,ho,A,b,hA,he⟩ := hl X hx
  refine ⟨A,b,hA,?_⟩
  intro Y hy
  have h := (parameters_agree hd hl hy hx).trans (affine_parameters ho he hxU)
  obtain ⟨hF,hb⟩ := Prod.mk.inj h
  rw [hF] at hb
  exact (sub_eq_iff_eq_add.mp hb).trans (add_comm _ _)

/-- A connected inverse chart is a reconstruction of its own spatial metric. -/
theorem chart_constant_iff_affine (hd : IsConnected Ω) (hχ : IsDeformationOn Ω χ)
    (hi : IsInverseChart Ω χ ψ) :
    (∃ a : Mat, a.PosDef ∧ ∀ x ∈ χ '' Ω, spatialMetric ψ x = a) ↔ IsAffineOn Ω χ :=
  reconstruction_constant_iff_affine ⟨⟨hi.1,hd⟩,hχ,hi,rfl,Set.eqOn_refl _ _⟩

/-- The chart and the constant metric may initially depend on the material point. -/
theorem locally_constant_metric_iff_affine (hΩ : IsBody Ω) (hχ : IsDeformationOn Ω χ) :
    (∀ X ∈ Ω, ∃ (U : Set V) (ψ : V → V) (a : Mat),
      U ⊆ Ω ∧ X ∈ U ∧ IsConnected U ∧ IsInverseChart U χ ψ ∧
      a.PosDef ∧ ∀ x ∈ χ '' U, spatialMetric ψ x = a) ↔ IsAffineOn Ω χ := by
  constructor
  · intro hl
    apply affine_of_locally_affine hΩ.2
    intro X hx
    obtain ⟨U,ψ,a,hs,hU,hd,hi,ha,he⟩ := hl X hx
    have h := chart_constant_iff_affine hd (restrict_deformation hχ hs) hi
    exact ⟨U,hs,hU,hi.1,h.mp ⟨a,ha,he⟩⟩
  · rintro ⟨A,b,hA,he⟩ X hx
    obtain ⟨U,ψ,hs,hU,hd,hi⟩ := connected_inverse_neighborhood hΩ.1 hχ hx
    have hu : IsAffineOn U χ := ⟨A,b,hA,fun Y hy => he Y (hs hy)⟩
    obtain ⟨a,ha,hm⟩ := (chart_constant_iff_affine hd (restrict_deformation hχ hs) hi).mpr hu
    exact ⟨U,ψ,a,hs,hU,hd,hi,ha,hm⟩

/-- The inverse left Cauchy–Green tensor can be tested without assuming global injectivity. -/
theorem constant_inverse_left_iff_affine (hΩ : IsBody Ω) (hχ : IsDeformationOn Ω χ) :
    (∃ a : Mat, a.PosDef ∧ ∀ X ∈ Ω, (leftCauchyGreen (deformationGradient χ X))⁻¹ = a) ↔
      IsAffineOn Ω χ := by
  constructor
  · rintro ⟨a,ha,he⟩
    apply (locally_constant_metric_iff_affine hΩ hχ).mp
    intro X hx
    obtain ⟨U,ψ,hs,hU,hd,hi⟩ := connected_inverse_neighborhood hΩ.1 hχ hx
    refine ⟨U,ψ,a,hs,hU,hd,hi,ha,?_⟩
    rintro _ ⟨Y,hy,rfl⟩
    exact (metric_at_image (restrict_deformation hχ hs) hi hy).trans (he Y (hs hy))
  · rintro ⟨A,b,hA,he⟩
    refine ⟨(leftCauchyGreen A)⁻¹, (leftCauchyGreen_posDef A hA.ne').inv, ?_⟩
    intro X hx
    rw [gradient_of_affine_on hΩ.1 he hx]

/-- An independent admissible spatial field has a homogeneous realization. -/
theorem affine_reconstruction_of_admissible (hd : IsConnected D) (hc : IsAdmissibleOn D c) :
    ∃ (Ω : Set V) (χ ψ : V → V), IsReconstructionOn D c Ω χ ψ ∧ IsAffineOn Ω χ := by
  exact (constant_iff_affine_reconstruction hc.1.1 hd).mp
    (Classification.admissible_constant hd hc)

/-- Ericksen's necessity argument via local spatial admissibility and metric constancy. -/
theorem affine_of_universal_via_spatial (hΩ : IsBody Ω) (hχ : IsDeformationOn Ω χ) (hu : IsUniversalOn Ω χ) :
    IsAffineOn Ω χ := by
  have ha := (universal_iff_locally_admissible hΩ hχ).mp hu
  apply (locally_constant_metric_iff_affine hΩ hχ).mp
  intro X hx
  obtain ⟨U,ψ,hs,hU,hd,hi⟩ := connected_inverse_neighborhood hΩ.1 hχ hx
  have hD := hd.image χ (restrict_deformation hχ hs).1.continuousOn
  obtain ⟨a,hp,he⟩ := Classification.admissible_constant hD (ha.2 U hs ψ hi)
  exact ⟨U,ψ,a,hs,hU,hd,hi,hp,he⟩

end LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial.Homogeneity
