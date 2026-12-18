module

public import LeanSolid.Noether.Regular
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Module
import Mathlib.Tactic.FunProp

/-! A noncommutative example with a nonlinear residual.
Taking V to be a space of continuous functions gives a mixed group. -/

@[expose] public section
noncomputable section
open Filter
open scoped ContDiff Topology
namespace LeanSolid.Noether

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Ambient exponential scaling, field translation and independent
translation of a scalar observable. Parameters are nondimensional. -/
def affineMap (a : (ℝ × V) × ℝ) : Equiv.Perm (V × ℝ) where
  toFun w := (Real.exp a.1.1 • w.1 + a.1.2, w.2 + a.2 - a.1.1^2)
  invFun w := (Real.exp (-a.1.1) • (w.1 - a.1.2), w.2 - a.2 + a.1.1^2)
  left_inv := by
    intro w
    apply Prod.ext
    · simp [smul_smul,← Real.exp_add]
    · dsimp; ring
  right_inv := by
    intro w
    apply Prod.ext
    · simp [smul_smul,← Real.exp_add]
    · dsimp; ring

theorem affineMap_injective [Nontrivial V] : Function.Injective (affineMap (V := V)) := by
  intro a b he
  have h (x : V) : Real.exp a.1.1 • x + a.1.2 = Real.exp b.1.1 • x + b.1.2 :=
    congrArg (fun f : Equiv.Perm (V × ℝ) => (f (x,0)).1) he
  have ht : a.1.2 = b.1.2 := by simpa using h 0
  obtain ⟨v,hv⟩ := exists_ne (0:V)
  have hv' := h v
  rw [ht,add_left_inj] at hv'
  have hs := Real.exp_injective (smul_left_injective ℝ hv hv')
  have hc : (0:ℝ) + a.2 - a.1.1^2 = 0 + b.2 - b.1.1^2 :=
    congrArg (fun f : Equiv.Perm (V × ℝ) => (f (0,0)).2) he
  rw [hs] at hc
  exact Prod.ext (Prod.ext hs ht) (by simpa using hc)

/-- Ambient chart before imposing preservation of the second component.
The coordinate correction gives a curved zero residual. -/
def affineChart (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [Nontrivial V] :
    AmbientChart ((ℝ × V) × ℝ) (V × ℝ) where
  act := affineMap
  mul := fun (a,b) => ((a.1.1 + b.1.1, Real.exp a.1.1 • b.1.2 + a.1.2),
    a.2 + b.2 + 2*a.1.1*b.1.1)
  rev := fun a => ((-a.1.1, -(Real.exp (-a.1.1) • a.1.2)), -a.2 + 2*a.1.1^2)
  base := by ext w <;> simp [affineMap]
  mul_zero := by simp
  rev_zero := by simp
  smooth_mul := by dsimp; fun_prop
  smooth_rev := by fun_prop
  faithful := Eventually.of_forall fun _ h => affineMap_injective h
  composition := by
    apply Eventually.of_forall
    rintro ⟨a,b⟩
    ext w
    · simp [affineMap,Real.exp_add,smul_add,smul_smul,add_assoc]
    · simp [affineMap]; ring
  inversion := by
    apply Eventually.of_forall
    intro a
    ext w
    · simp [affineMap,sub_eq_add_neg]
    · simp [affineMap]; ring

/-- Observable change in the ambient affine family. -/
def affineResidual (a : (ℝ × V) × ℝ) := a.2 - a.1.1^2

theorem affineResidual_linearization :
    fderiv ℝ (affineResidual (V := V)) 0 = ContinuousLinearMap.snd ℝ (ℝ × V) ℝ := by
  let D := (ContinuousLinearMap.fst ℝ ℝ V).comp (ContinuousLinearMap.fst ℝ (ℝ × V) ℝ)
  have hd := D.hasFDerivAt (x := 0)
  have hh := (ContinuousLinearMap.snd ℝ (ℝ × V) ℝ).hasFDerivAt.sub (hd.mul hd)
  unfold affineResidual
  simp only [sq]
  change fderiv ℝ ((ContinuousLinearMap.snd ℝ (ℝ × V) ℝ : (ℝ × V) × ℝ → ℝ) - (D : (ℝ × V) × ℝ → ℝ) * (D : (ℝ × V) × ℝ → ℝ)) 0 = _
  simpa only [D,map_zero,zero_smul,add_zero,sub_zero] using hh.fderiv

variable [Nontrivial V]

/-- Reconstruct the exact local stabilizer from its infinitesimal
directions. The missing coordinate is quadratic in the scale parameter. -/
theorem reconstruct_affine [CompleteSpace V] :
    ∃ F : ℝ × V → (ℝ × V) × ℝ,
      SymmetryChart (affineChart V) affineResidual (ContinuousLinearMap.fst ℝ (ℝ × V) ℝ) F ∧
      fderiv ℝ F 0 = ContinuousLinearMap.inl ℝ (ℝ × V) ℝ ∧
      ∀ᶠ p in 𝓝 (0 : ℝ × V), F p = (p,p.1^2) := by
  have hs : ContDiffAt ℝ ∞ (affineResidual (V := V)) 0 := by unfold affineResidual; fun_prop
  have he (w : (ℝ × V) × ℝ) :
      affineResidual w = 0 ↔ ∀ x, ((affineChart V).act w x).2 = x.2 := by
    constructor
    · intro h x
      change x.2 + w.2 - w.1.1^2 = x.2
      rw [add_sub_assoc,show w.2 - w.1.1^2 = 0 from h,add_zero]
    · intro h
      have hz := h (0,0)
      change (0:ℝ) + w.2 - w.1.1^2 = 0 at hz
      simpa only [affineResidual,zero_add] using hz
  obtain ⟨F,hf,hd⟩ := reconstruct_symmetry_chart (affineChart V) Prod.snd hs
    (Eventually.of_forall he) (ContinuousLinearMap.inl ℝ (ℝ × V) ℝ)
    (ContinuousLinearMap.fst ℝ (ℝ × V) ℝ) (ContinuousLinearMap.inr ℝ (ℝ × V) ℝ)
    (fun a => by rw [affineResidual_linearization]; rfl) (fun _ => rfl)
    (fun v hv => by
      rw [affineResidual_linearization] at hv
      exact ⟨v.1,Prod.ext rfl (show (0:ℝ) = v.2 from hv.symm)⟩)
    (fun b => by rw [affineResidual_linearization]; rfl)
  refine ⟨F,hf,hd,?_⟩
  filter_upwards [hf.exactness] with p hp
  have ht : (F p).1 = p := hp.1
  have hb : (F p).2 - (F p).1.1^2 = 0 := hp.2
  rw [ht] at hb
  exact Prod.ext ht (sub_eq_zero.mp hb)

omit [Nontrivial V] in
/-- A nonzero translation and a nonzero log-scale fail to commute,
including at arbitrarily small parameter magnitudes. -/
theorem affine_noncommuting (t : ℝ) (v : V) (ht : t ≠ 0) (hv : v ≠ 0) :
    let a := affineMap ((t,(0:V)),t^2)
    let b := affineMap (((0:ℝ),v),0)
    a*b ≠ b*a := by
  intro a b h
  have hh := congrArg (fun e : Equiv.Perm (V × ℝ) => (e (0,0)).1) h
  have he : Real.exp t • v = (1:ℝ) • v := by
    simpa [a,b,affineMap] using hh
  exact ht (Real.exp_injective ((smul_left_injective ℝ hv he).trans Real.exp_zero.symm))
end LeanSolid.Noether
