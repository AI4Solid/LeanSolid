module

public import LeanSolid.Noether.Logarithmic
public import LeanSolid.Noether.CurrentLift
import Mathlib.Tactic.FunProp

/-! Noether §§5–6. Gauge currents and an explicit subgroup of translations
of field space, without a Banach chart on the arbitrary functions. -/
@[expose] public section
noncomputable section
open LeanSolid.Math Set MeasureTheory
open scoped ContDiff
namespace LeanSolid.Noether

variable {d m ρ : ℕ} {κ : Type*} [Fintype κ]
    {ds : Fin ρ → κ → List (Fin d)}
    {G H : Fin ρ → Fin m → κ → Vector d → ℝ}
    {f g : Fin ρ → Vector d → ℝ}
    {E F : Fin m → Vector d → ℝ}

/-- The two parameter tuples can differ. Their characteristics must
correspond by (20), as in the relative Euler pairing. -/
theorem relative_gauge (hg : ∀ b a k, ContDiff ℝ ∞ (G b a k))
    (hh : ∀ b a k, ContDiff ℝ ∞ (H b a k))
    (he : ∀ a, ContDiff ℝ ∞ (E a)) (hv : ∀ a, ContDiff ℝ ∞ (F a))
    (hf : ∀ b, ContDiff ℝ ∞ (f b)) (hr : ∀ b, ContDiff ℝ ∞ (g b))
    (x y : Vector d) (j : ℝ) (D : Vector m → Vector m)
    (hp : ∀ z : Vector m, (∑ a, E a x * z a) = j * ∑ a, F a y * D z a)
    (ht : D (fun a => gaugeFamily ds G f a x) = fun a => gaugeFamily ds H g a y)
    (h₁ : ∀ b, gaugeAdjoint (ds b) (G b) E x = 0)
    (h₂ : ∀ b, gaugeAdjoint (ds b) (H b) F y = 0) :
    coordinateDivergence (gaugeFlux ds G E f) x =
      j * coordinateDivergence (gaugeFlux ds H F g) y ∧
    (∑ b, gaugeAdjoint (ds b) (G b) E x * f b x) =
      j * ∑ b, gaugeAdjoint (ds b) (H b) F y * g b y := by
  have h := hp (fun a => gaugeFamily ds G f a x)
  rw [ht] at h
  constructor
  · rw [← gauge_converse_pairing hg he hf x h₁,← gauge_converse_pairing hh hv hr y h₂]
    exact h
  · simp [h₁,h₂]

/-- The subgroup of translations given by smooth arbitrary functions. -/
def gaugeTranslations (ds : Fin ρ → κ → List (Fin d))
    (G : Fin ρ → Fin m → κ → Vector d → ℝ) : AddSubgroup (Fin m → Vector d → ℝ) where
  carrier := {q | ∃ f, (∀ b, ContDiff ℝ ∞ (f b)) ∧ q = gaugeFamily ds G f}
  zero_mem' := ⟨0,fun _ => contDiff_const,(gaugeFamily_zero ds G).symm⟩
  add_mem' := by
    rintro _ _ ⟨f,hf,rfl⟩ ⟨g,hg,rfl⟩
    exact ⟨f+g,fun b => (hf b).add (hg b),(gaugeFamily_add ds G hf hg).symm⟩
  neg_mem' := by
    rintro _ ⟨f,hf,rfl⟩
    refine ⟨-f,fun b => (hf b).neg,?_⟩
    have h := gaugeFamily_add ds G hf (g := -f) (fun b => (hf b).neg)
    rw [add_neg_cancel,gaugeFamily_zero] at h
    exact (eq_neg_of_add_eq_zero_right h.symm).symm

/-- For field-independent generators, the actual subgroup criterion
requires no tangent exhaustion hypothesis or regularity on function space. -/
theorem hilbert_translations (hg : ∀ b a k, ContDiff ℝ ∞ (G b a k))
    (S : AddSubgroup (Fin m → Vector d → ℝ)) (hs : ∀ q ∈ S, ∀ a, Continuous (q a)) :
    (∀ q ∈ S, ∃ f, (∀ b, ContDiff ℝ ∞ (f b)) ∧ Improper ds G q f) ↔
      S ≤ gaugeTranslations ds G := by
  constructor
  · intro h q hq
    obtain ⟨f,hf,he⟩ := h q hq
    exact ⟨f,hf,(improper_iff_specialization hg hf (hs q hq)).mp he⟩
  · intro h q hq
    obtain ⟨f,hf,he⟩ := h hq
    exact ⟨f,hf,(improper_iff_specialization hg hf (hs q hq)).mpr he⟩

/-- Before setting either adjoint row to zero, the weighted row
transforms precisely when the integration-by-parts divergence does. -/
theorem relative_adjoint_iff (hg : ∀ b a k, ContDiff ℝ ∞ (G b a k))
    (hh : ∀ b a k, ContDiff ℝ ∞ (H b a k))
    (he : ∀ a, ContDiff ℝ ∞ (E a)) (hv : ∀ a, ContDiff ℝ ∞ (F a))
    (hf : ∀ b, ContDiff ℝ ∞ (f b)) (hr : ∀ b, ContDiff ℝ ∞ (g b))
    (x y : Vector d) (j : ℝ)
    (hp : (∑ a, E a x * gaugeFamily ds G f a x) = j * ∑ a, F a y * gaugeFamily ds H g a y) :
    ((∑ b, gaugeAdjoint (ds b) (G b) E x * f b x) =
      j * ∑ b, gaugeAdjoint (ds b) (H b) F y * g b y) ↔
    coordinateDivergence (gaugeFlux ds G E f) x =
      j * coordinateDivergence (gaugeFlux ds H F g) y := by
  rw [gauge_pairing_decomposition hg he hf,gauge_pairing_decomposition hh hv hr,mul_add] at hp
  constructor
  · intro h; rw [h] at hp; exact add_left_cancel hp
  · intro h; rw [h] at hp; exact add_right_cancel hp

/-- Footnote 24. The free-particle equation survives an affine change of
field, but the value of the intercept integral changes under translation. -/
theorem intercept_example (u : ℝ → ℝ) (hu : Differentiable ℝ u)
    (x a b : ℝ) (ha : a ≠ 0) :
    let v := fun t => u t + (a + t*b)
    deriv (deriv v) x = deriv (deriv u) x ∧
      v x - x * deriv v x ≠ u x - x * deriv u x := by
  intro v
  have hd : deriv v = fun t => deriv u t + b := by
    funext t
    simpa only [one_mul] using! ((hu t).hasDerivAt.add
      (((hasDerivAt_id' t).mul_const b).const_add a)).deriv
  rw [hd]
  constructor
  · exact deriv_add_const b
  · unfold v
    intro h
    apply ha
    linarith

end LeanSolid.Noether
