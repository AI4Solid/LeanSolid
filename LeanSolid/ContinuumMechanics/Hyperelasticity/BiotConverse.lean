module

public import LeanSolid.ContinuumMechanics.Hyperelasticity.Biot
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace LeanSolid.ContinuumMechanics.Hyperelasticity
open LeanSolid.Math

/-! Biot (1963), §3, pp. 176–177. Converse restricted to the plane-strain
loading path. S is the axial stress with zero transverse stress. -/

/-- Axial stress per reference shear modulus on the plane strain path
with positive axial stretch x, transverse stretch 1/x and fixed third axis. -/
def biotPlaneLaw (x : ℝ) : ℝ := x^2 - 1/x^2

theorem biot_plane_law_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt biotPlaneLaw (2*x + 2/x^3) x := by
  have h := (hasDerivAt_id' x).pow 2
  convert h.sub ((hasDerivAt_const x (1:ℝ)).div h (show x^2 ≠ 0 by positivity)) using 1
  · rfl
  · norm_num [Pi.pow_apply]
    field_simp
    ring

private theorem law_ne {x : ℝ} (hx : 0 < x) (hn : x ≠ 1) :
    x^4 - 1 ≠ 0 ∧ biotPlaneLaw x ≠ 0 := by
  have h : x^4 ≠ 1 := by
    rcases hn.lt_or_gt with h | h
    · exact (pow_lt_one₀ hx.le h (by decide)).ne
    · exact (one_lt_pow₀ h (by decide : (4:ℕ) ≠ 0)).ne'
  refine ⟨sub_ne_zero.mpr h, ?_⟩
  unfold biotPlaneLaw
  intro he
  field_simp at he
  apply h
  linarith

/-- Compatibility of (3.31) and (3.32) with the *same* incremental modulus
in normal and shear loading. The normal coefficient is four times the
modulus for the in-plane stress difference, the shear coefficient twice. -/
theorem biot_isotropy_ode {S : ℝ → ℝ} {x m : ℝ}
    (hn : x * deriv S x = 4*m)
    (hs : S x * ((x^4+1)/(x^4-1)) = 2*m) :
    x * deriv S x = 2*S x * ((x^4+1)/(x^4-1)) := by
  linarith

private theorem ratio_const {S : ℝ → ℝ} {x : ℝ}
    (hx : 0 < x) (hn : x ≠ 1) (hd : DifferentiableAt ℝ S x)
    (he : x * deriv S x = 2*S x * ((x^4+1)/(x^4-1))) :
    HasDerivAt (fun t => S t / biotPlaneLaw t) 0 x := by
  obtain ⟨h₁,h₂⟩ := law_ne hx hn
  have h := hd.hasDerivAt.div (biot_plane_law_deriv hx) h₂
  convert h using 1
  · symm
    apply div_eq_zero_iff.mpr
    left
    unfold biotPlaneLaw
    field_simp at he ⊢
    linear_combination he


private theorem law_branch {S : ℝ → ℝ} {m : ℝ} {D E : Set ℝ}
    (ho : IsOpen D) (hc : IsPreconnected D)
    (hp : ∀ t ∈ D, 0 < t ∧ t ≠ 1)
    (hE : ∀ t ∈ E, t = 1 ∨ t ∈ D) (hu : UniqueDiffWithinAt ℝ E 1)
    (hs : S 1 = 0) (hm : HasDerivAt S (4*m) 1)
    (hd : ∀ t ∈ D, DifferentiableAt ℝ S t)
    (he : ∀ t ∈ D, t * deriv S t = 2*S t * ((t^4+1)/(t^4-1)))
    {x : ℝ} (hx : x ∈ D) : S x = m * biotPlaneLaw x := by
  let c := S x / biotPlaneLaw x
  have h (t) (ht : t ∈ D) :=
    ratio_const (hp t ht).1 (hp t ht).2 (hd t ht) (he t ht)
  have hz (t) (ht : t ∈ D) : S t = c * biotPlaneLaw t := by
    apply (div_eq_iff (law_ne (hp t ht).1 (hp t ht).2).2).mp
    exact ho.is_const_of_deriv_eq_zero hc
      (fun y hy => (h y hy).differentiableAt.differentiableWithinAt)
      (fun y hy => (h y hy).deriv) ht hx
  have h₁ : HasDerivAt biotPlaneLaw 4 1 := by
    have hl := biot_plane_law_deriv (x := 1) (by norm_num)
    norm_num at hl
    exact hl
  have h₂ : HasDerivWithinAt S (c*4) E 1 := by
    apply (h₁.const_mul c).hasDerivWithinAt.congr _ (by simp [hs, biotPlaneLaw])
    intro y hy
    rcases hE y hy with rfl | ht
    · simp [hs, biotPlaneLaw]
    · exact hz y ht
  have eq := (hm.hasDerivWithinAt.derivWithin hu).symm.trans (h₂.derivWithin hu)
  rw [hz x hx, show c = m by linarith]

/-- Biot's converse (3.33) on both sides of the singular natural state.
The tangent at one fixes the integration constants on both branches.
There is no uniqueness assertion for energies away from this loading path. -/
theorem biot_plane_converse {S : ℝ → ℝ} {m : ℝ}
    (hs : S 1 = 0) (hm : HasDerivAt S (4*m) 1)
    (hd : ∀ t : ℝ, 0 < t → DifferentiableAt ℝ S t)
    (hi : ∀ t : ℝ, 0 < t → t ≠ 1 → ∃ a : ℝ,
      t * deriv S t = 4*a ∧ S t * ((t^4+1)/(t^4-1)) = 2*a)
    {x : ℝ} (hx : 0 < x) : S x = m * biotPlaneLaw x := by
  have he (t : ℝ) (ht : 0 < t) (hn : t ≠ 1) :
      t * deriv S t = 2*S t * ((t^4+1)/(t^4-1)) := by
    obtain ⟨_,ha,hb⟩ := hi t ht hn
    exact biot_isotropy_ode ha hb
  rcases lt_trichotomy x 1 with h | rfl | h
  · exact law_branch (D := Set.Ioo 0 1) (E := Set.Icc x 1) isOpen_Ioo
      isPreconnected_Ioo (fun _ ht => ⟨ht.1,ht.2.ne⟩)
      (fun t ht => by
        rcases ht.2.eq_or_lt with e | lt
        · exact Or.inl e
        · exact Or.inr ⟨by linarith [ht.1],lt⟩)
      (uniqueDiffOn_Icc h 1 ⟨h.le,le_rfl⟩) hs hm
      (fun t ht => hd t ht.1) (fun t ht => he t ht.1 ht.2.ne) ⟨hx,h⟩
  · simp [hs, biotPlaneLaw]
  · exact law_branch (D := Set.Ioi 1) (E := Set.Ici 1) isOpen_Ioi
      isPreconnected_Ioi (fun t ht => ⟨zero_lt_one.trans ht, ne_of_gt ht⟩)
      (fun _ ht => (le_iff_eq_or_lt.mp ht).imp_left Eq.symm)
      (uniqueDiffWithinAt_Ici 1) hs hm
      (fun t ht => hd t (zero_lt_one.trans ht))
      (fun t ht => he t (zero_lt_one.trans ht) (ne_of_gt ht)) h

end LeanSolid.ContinuumMechanics.Hyperelasticity
