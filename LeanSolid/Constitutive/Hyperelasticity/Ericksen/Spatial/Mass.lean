module

public import LeanSolid.Constitutive.Hyperelasticity.Ericksen.Spatial.Charts
public import LeanSolid.ContinuumMechanics.Transport
import LeanSolid.ContinuumMechanics.Momentum
import LeanSolid.Constitutive.Hyperelasticity.Ericksen.Spatial.Universal
import Mathlib.Topology.TietzeExtension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FunProp

/-!
# Mass conservation and Ericksen (2.2)

The two density fields are independent data. Compare finite masses on compact
material parts on which the placement is injective. The inverse function
theorem supplies such neighborhoods even without global injectivity.
-/

@[expose] public section

noncomputable section
namespace LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial

open LeanSolid.Math LeanSolid.ContinuumMechanics
open MeasureTheory Set
open scoped ContDiff Topology

/-- Finite mass of each compact, non-overlapping material part agrees with
the mass of its image. Both integrals are required to be well-defined. -/
def MassConservedOn (Ω : Set V) (χ : V → V) (ρ₀ ρ : V → ℝ) : Prop :=
  ∀ K : Set V, K ⊆ Ω → IsCompact K → InjOn χ K →
    IntegrableOn ρ₀ K ∧ IntegrableOn ρ (χ '' K) ∧
      (∫ x in χ '' K, ρ x) = ∫ X in K, ρ₀ X

/-- Change variables on one part only. -/
theorem mass_pullback {Ω K : Set V} {χ : V → V}
    (ho : IsOpen Ω) (hχ : IsDeformationOn Ω χ)
    (hs : K ⊆ Ω) (hk : IsCompact K) (hi : InjOn χ K) (ρ : V → ℝ) :
    (∫ x in χ '' K, ρ x) =
      ∫ X in K, jacobian (deformationGradient χ X) * ρ (χ X) := by
  refine integral_image_placement volume hk.measurableSet χ ?_ hi (fun X hx => hχ.2 X (hs hx)) ρ
  intro X hx
  exact (hχ.1.contDiffAt (ho.mem_nhds (hs hx))).differentiableAt (by norm_num)

theorem pulled_density_continuous {Ω : Set V} {χ : V → V} {ρ : V → ℝ}
    (ho : IsOpen Ω) (hχ : IsDeformationOn Ω χ) (hρ : ContinuousOn ρ (χ '' Ω)) :
    ContinuousOn (fun X => jacobian (deformationGradient χ X) * ρ (χ X)) Ω := by
  have hj : ContinuousOn (fun X => jacobian (deformationGradient χ X)) Ω := by
    intro X hx
    have h (i j : Fin 3) : ContinuousAt (fun Y => deformationGradient χ Y i j) X :=
      (partial_c2_at (contDiffAt_pi.mp (hχ.1.contDiffAt (ho.mem_nhds hx)) i) j).continuousAt
    apply ContinuousAt.continuousWithinAt
    simp only [jacobian, Matrix.det_fin_three]
    fun_prop (disch := apply h)
  exact hj.mul (hρ.comp hχ.1.continuousOn (mapsTo_image χ Ω))

/-- LeanSolid's box criterion takes a globally continuous function. Extend only
from a closed ball about X and use the criterion inside that ball. -/
theorem localize_box_integrals {U : Set V} {f : V → ℝ} {X : V}
    (ho : IsOpen U) (hf : ContinuousOn f U)
    (hz : ∀ a b : V, a ≤ b → Icc a b ⊆ U → (∫ Y in Icc a b, f Y) = 0)
    (hx : X ∈ U) : f X = 0 := by
  obtain ⟨r, hr, hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hx)
  let F : C(Metric.closedBall X r, ℝ) := ⟨_, (hf.mono hs).domRestrict⟩
  obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq Metric.isClosed_closedBall F
  have he : EqOn g f (Metric.ball X r) := fun Y hy =>
    ContinuousMap.congr_fun hg ⟨Y, Metric.ball_subset_closedBall hy⟩
  have hX := Metric.mem_ball_self (x := X) hr
  rw [← he hX]
  refine eq_zero_of_integral_box_eq_zero Metric.isOpen_ball g g.continuous ?_ hX
  intro a b hab hsub
  rw [setIntegral_congr_fun measurableSet_Icc (he.mono hsub)]
  exact hz a b hab (hsub.trans (Metric.ball_subset_closedBall.trans hs))

/-- Integral mass conservation forces the pointwise identity even at points
where other branches of the placement might have the same image. -/
theorem MassConservedOn.pointwise {Ω : Set V} {χ : V → V} {ρ₀ ρ : V → ℝ} {X : V}
    (hm : MassConservedOn Ω χ ρ₀ ρ) (ho : IsOpen Ω) (hχ : IsDeformationOn Ω χ)
    (h₀ : ContinuousOn ρ₀ Ω) (hρ : ContinuousOn ρ (χ '' Ω)) (hx : X ∈ Ω) :
    jacobian (deformationGradient χ X) * ρ (χ X) = ρ₀ X := by
  obtain ⟨U, hs, hu, ψ, hp⟩ := inverse_cover ho hχ X hx
  have hd := pulled_density_continuous ho hχ hρ
  apply sub_eq_zero.mp
  refine localize_box_integrals hp.1 ((hd.sub h₀).mono hs) ?_ hu
  intro a b _ hab
  have hK := hab.trans hs
  have hi : InjOn χ (Icc a b) := hp.2.2.1.1.injOn.mono hab
  obtain ⟨hi₀, _, he⟩ := hm _ hK isCompact_Icc hi
  rw [mass_pullback ho hχ hK isCompact_Icc hi ρ] at he
  change (∫ Y in Icc a b, jacobian (deformationGradient χ Y) * ρ (χ Y) - ρ₀ Y) = 0
  rw [integral_sub (hd.mono hK).integrableOn_Icc hi₀, he, sub_self]

/-- Conversely, continuity on the two domains guarantees finite mass on
compact parts, and the pointwise identity gives equality of their masses. -/
theorem mass_of_pointwise {Ω : Set V} {χ : V → V} {ρ₀ ρ : V → ℝ}
    (ho : IsOpen Ω) (hχ : IsDeformationOn Ω χ) (h₀ : ContinuousOn ρ₀ Ω)
    (hρ : ContinuousOn ρ (χ '' Ω))
    (he : ∀ X ∈ Ω, jacobian (deformationGradient χ X) * ρ (χ X) = ρ₀ X) :
    MassConservedOn Ω χ ρ₀ ρ := by
  intro K hs hk hi
  have hki := hk.image_of_continuousOn (hχ.1.continuousOn.mono hs)
  refine ⟨(h₀.mono hs).integrableOn_compact hk,
    (hρ.mono (image_mono hs)).integrableOn_compact hki, ?_⟩
  rw [mass_pullback ho hχ hs hk hi]
  exact setIntegral_congr_fun hk.measurableSet fun X hx => he X (hs hx)

theorem mass_iff_pointwise {Ω : Set V} {χ : V → V} {ρ₀ ρ : V → ℝ}
    (ho : IsOpen Ω) (hχ : IsDeformationOn Ω χ)
    (h₀ : ContinuousOn ρ₀ Ω) (hρ : ContinuousOn ρ (χ '' Ω)) :
    MassConservedOn Ω χ ρ₀ ρ ↔
      ∀ X ∈ Ω, jacobian (deformationGradient χ X) * ρ (χ X) = ρ₀ X :=
  ⟨fun hm _ hx => hm.pointwise ho hχ h₀ hρ hx, mass_of_pointwise ho hχ h₀ hρ⟩

/-- The product formula requires no division by a density. -/
theorem density_of_mass {Ω U : Set V} {χ ψ : V → V} {ρ₀ ρ : V → ℝ} {X : V}
    (ho : IsOpen Ω) (hχ : IsDeformationOn Ω χ) (h₀ : ContinuousOn ρ₀ Ω)
    (hρ : ContinuousOn ρ (χ '' Ω)) (hm : MassConservedOn Ω χ ρ₀ ρ)
    (hs : U ⊆ Ω) (hp : IsInverseChart U χ ψ) (hx : X ∈ U) :
    ρ (χ X) = ρ₀ X * densityRatio (spatialMetric ψ (χ X)) := by
  have hu : IsDeformationOn U χ := restrict_deformation hχ hs
  rw [density_at_image hu hp hx, ← hm.pointwise ho hχ h₀ hρ (hs hx),
    mul_comm (jacobian (deformationGradient χ X)), mul_inv_cancel_right₀ (hχ.2 X (hs hx)).ne']

/-- Ericksen (2.2) at x. The reference density is evaluated at the material
point on the chosen inverse branch. -/
theorem spatial_density_of_mass {Ω U : Set V} {χ ψ : V → V} {ρ₀ ρ : V → ℝ} {x : V}
    (ho : IsOpen Ω) (hχ : IsDeformationOn Ω χ) (h₀ : ContinuousOn ρ₀ Ω)
    (hρ : ContinuousOn ρ (χ '' Ω)) (hm : MassConservedOn Ω χ ρ₀ ρ)
    (hs : U ⊆ Ω) (hp : IsInverseChart U χ ψ) (hx : x ∈ χ '' U) :
    ρ x = ρ₀ (ψ x) * Real.sqrt (spatialMetric ψ x).det := by
  obtain ⟨X, hX, rfl⟩ := hx
  rw [hp.2.2.1.1 hX]
  exact density_of_mass ho hχ h₀ hρ hm hs hp hX

/-- Positivity of ρ₀ at X is used only to form the quotient. -/
theorem density_ratio_of_mass {Ω U : Set V} {χ ψ : V → V} {ρ₀ ρ : V → ℝ} {X : V}
    (ho : IsOpen Ω) (hχ : IsDeformationOn Ω χ) (h₀ : ContinuousOn ρ₀ Ω)
    (hρ : ContinuousOn ρ (χ '' Ω)) (hm : MassConservedOn Ω χ ρ₀ ρ)
    (hs : U ⊆ Ω) (hp : IsInverseChart U χ ψ) (hx : X ∈ U) (hpos : 0 < ρ₀ X) :
    ρ (χ X) / ρ₀ X = densityRatio (spatialMetric ψ (χ X)) ∧
    ρ (χ X) / ρ₀ X = (jacobian (deformationGradient χ X))⁻¹ := by
  have he := (div_eq_iff hpos.ne').mpr
    ((density_of_mass ho hχ h₀ hρ hm hs hp hx).trans (mul_comm _ _))
  exact ⟨he, he.trans (density_at_image (restrict_deformation hχ hs) hp hx)⟩

/-- Non-unit sanity check. Stretching the first axis by two sends reference
density two to current density one, on every compact material part. -/
theorem mass_stretch_example :
    let A : Mat := Matrix.diagonal ![2, 1, 1]
    IsDeformationOn Set.univ A.mulVec ∧
    MassConservedOn Set.univ A.mulVec (fun _ => 2) (fun _ => 1) := by
  intro A
  have hj (X : V) : jacobian (deformationGradient A.mulVec X) = 2 := by
    have he : ∀ Y ∈ (Set.univ : Set V), A.mulVec Y = A.mulVec Y + 0 :=
      fun _ _ => (add_zero _).symm
    rw [gradient_of_affine_on isOpen_univ he (Set.mem_univ X)]
    simp [jacobian, A, Matrix.det_diagonal, Fin.prod_univ_three]
  have hd : IsDeformationOn Set.univ A.mulVec := by
    refine ⟨A.toLin'.toContinuousLinearMap.contDiff.contDiffOn, ?_⟩
    intro X _
    rw [hj]
    norm_num
  refine ⟨hd, mass_of_pointwise isOpen_univ hd continuousOn_const continuousOn_const ?_⟩
  intro X _
  rw [hj, mul_one]

end LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial
