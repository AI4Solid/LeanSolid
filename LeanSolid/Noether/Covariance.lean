module

public import LeanSolid.Noether.Relative
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FunProp

/-! Noether §5, equation (20) and transformation of first integrals. -/
@[expose] public section
noncomputable section
open LeanSolid.Math Set
open scoped ContDiff
namespace LeanSolid.Noether

variable {d m : ℕ} {A : Vector d ≃ Vector d} {B : Vector d × Vector m → Vector m}
    {u : Vector d → Vector m}

/-- Differentiate the conjugated path at the image point, then subtract
the displacement tangent to the transformed graph. -/
theorem conjugate_characteristic (ha : ContDiff ℝ ∞ A) (hi : ContDiff ℝ ∞ A.symm)
    (hb : ContDiff ℝ ∞ B) (hu : ContDiff ℝ ∞ u)
    {x : Vector d} {X : ℝ → Vector d} {U : ℝ → Vector m}
    (hx : X 0 = x) (hz : U 0 = u x) {ξ : Vector d} {η : Vector m}
    (hd : HasDerivAt X ξ 0) (he : HasDerivAt U η 0) :
    deriv (fun t => B (X t,U t)) 0 -
      fderiv ℝ (transform A B u) (A x) (deriv (fun t => A (X t)) 0) =
        verticalMap B u x (η - fderiv ℝ u x ξ) := by
  have ht : ContDiff ℝ ∞ (transform A B u) := by unfold transform; fun_prop
  have hy := ((ha.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt 0 hd
  have hv := ((ht.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt 0 hy
  have hw := ((hu.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt 0 hd
  have h₁ := ((hb.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt 0 (hd.prodMk he)
  have h₂ := ((hb.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt 0 (hd.prodMk hw)
  have eq : (transform A B u ∘ (A ∘ X)) = B ∘ (fun t => (X t,(u ∘ X) t)) := by
    ext t; simp [transform]
  rw [eq] at hv
  have h := hv.unique h₂
  simp only [Function.comp_apply,hx,hz] at h h₁ hy
  rw [show deriv (fun t => B (X t,U t)) 0 = _ from h₁.deriv,
      show deriv (fun t => A (X t)) 0 = _ from hy.deriv,h,← map_sub]
  simp [verticalMap,Prod.mk_sub_mk]

/-- The two divergence laws use the same transformed parameter.
Neither current is required to transform as a vector. -/
theorem relative_divergences {j e e' : ℝ} {b b' c c' : Vector d → Vector d}
    {x y : Vector d} (h : e = j * e')
    (hb : coordinateDivergence b x = e) (hb' : coordinateDivergence b' y = e')
    (hc : coordinateDivergence c x = e) (hc' : coordinateDivergence c' y = e')
    (db : ContDiff ℝ ∞ b) (db' : ContDiff ℝ ∞ b')
    (dc : ContDiff ℝ ∞ c) (dc' : ContDiff ℝ ∞ c') :
    coordinateDivergence b x = j * coordinateDivergence b' y ∧
    coordinateDivergence c x = j * coordinateDivergence c' y ∧
    coordinateDivergence (b-c) x = j * coordinateDivergence (b'-c') y ∧
    coordinateDivergence (b-c) x = 0 := by
  have sub (f g : Vector d → Vector d) (p : Vector d)
      (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
      coordinateDivergence (f-g) p = coordinateDivergence f p - coordinateDivergence g p := by
    unfold coordinateDivergence
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => congrFun
      (partial_sub ((contDiff_pi.mp hf i).differentiable (by simp))
        ((contDiff_pi.mp hg i).differentiable (by simp)) i) p
  simp [sub b c x db dc,sub b' c' y db' dc',hb,hb',hc,hc',h]

/-- Each transformed first integral is constant on the transformed
interval. Its numerical constant can depend on the parameter. -/
theorem relative_first_integrals {P : Type*} [AddCommGroup P] [Module ℝ P]
    (R : P ≃ₗ[ℝ] P) (A : ℝ ≃ ℝ) (I : Set ℝ)
    (ho : IsOpen (A '' I)) (hc : IsPreconnected (A '' I))
    (B C : P → ℝ → ℝ) (hd : ∀ p, Differentiable ℝ (C p))
    (hn : ∀ x ∈ I, deriv A x ≠ 0)
    (hr : ∀ x ∈ I, ∀ p, deriv (B p) x = deriv A x * deriv (C (R p)) (A x))
    (hz : ∀ x ∈ I, ∀ p, deriv (B p) x = 0) (q : P) {y z : ℝ}
    (hy : y ∈ A '' I) (hw : z ∈ A '' I) : C q y = C q z := by
  refine ho.is_const_of_fderiv_eq_zero hc (fun t _ => (hd q t).differentiableWithinAt) ?_ hy hw
  rintro _ ⟨x,hx,rfl⟩
  have h := hr x hx (R.symm q)
  rw [hz x hx,R.apply_symm_apply] at h
  simp [← toSpanSingleton_deriv,(mul_eq_zero.mp h.symm).resolve_left (hn x hx)]

end LeanSolid.Noether
