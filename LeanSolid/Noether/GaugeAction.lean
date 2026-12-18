module

public import LeanSolid.Noether.Mixed
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FunProp

/-! Exact gauge transformations on compact regions and parameter restrictions. -/

@[expose] public section
noncomputable section
open LeanSolid.Math MeasureTheory Set
open scoped ContDiff
namespace LeanSolid.Noether

variable {d m ρ : ℕ} {κ : Type*} [Fintype κ] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {L : Vector d × (ι → ℝ) → ℝ} {o : ι → Fin m} {r : ι → List (Fin d)}
    {u : Vector d → Vector m} {K : Set (Vector d)}
    {ds : Fin ρ → κ → List (Fin d)}
    {G : Fin ρ → Fin m → κ → Vector d → ℝ}
    {f : Fin ρ → Vector d → ℝ}

/-- Integrate all of (16) for the additive differential action, with no
boundary assumption on L. No finite transformation is supplied. -/
theorem gaugeShift_action (hL : ContDiff ℝ ∞ L) (hu : ContDiff ℝ ∞ u)
    (hg : ∀ b a k, ContDiff ℝ ∞ (G b a k)) (hf : ∀ b, ContDiff ℝ ∞ (f b))
    (hk : IsCompact K) (hc : ∀ b, tsupport (f b) ⊆ K)
    (h : ∀ w : Vector d → Vector m, ContDiff ℝ ∞ w → ∀ x b,
      gaugeAdjoint (ds b) (G b) (eulerField L o r w) x = 0) :
    (∫ x in K, L (x,fieldSlots o r (gaugeShift ds G f u) x)) =
      ∫ x in K, L (x,fieldSlots o r u x) := by
  let v := fun y a => gaugeFamily ds G f a y
  let U := fun p : ℝ × Vector d => u p.2 + p.1 • v p.2
  have hv : ContDiff ℝ ∞ v := gauge_characteristic_smooth ds hg hf
  have hs : ContDiff ℝ ∞ U := by unfold U; fun_prop
  have h0 : (fun y => U (0,y)) = u := by funext y; simp [U]
  have h1 : (fun y => U (1,y)) = gaugeShift ds G f u := by
    funext y
    simp only [U,one_smul]
    rfl
  have hh : (∫ x in K, pathDensity L o r U (1,x)) =
      ∫ x in K, pathDensity L o r U (0,x) := by
    apply gauge_action_invariant hL hs ds hk isOpen_univ isPreconnected_univ
      (mem_univ _) (mem_univ _)
    intro t _
    have hw : ContDiff ℝ ∞ (fun y => U (t,y)) := hs.comp (contDiff_const.prodMk contDiff_id)
    refine ⟨G,f,hg,hf,hc,?_,h _ hw⟩
    intro x a
    simpa only [U,Pi.add_apply,Pi.smul_apply,smul_eq_mul,one_mul,v] using
      (((hasDerivAt_id' t).mul_const (v x a)).const_add (u x a)).deriv
  simpa only [pathDensity,h0,h1] using hh

omit [DecidableEq ι] in
/-- Parameters depending on the field and finitely many field derivatives
restrict along a smooth graph to ordinary smooth functions of x.
Subsequent ordered spatial differentiation is total differentiation of
the composite and includes every chain rule term. -/
theorem restrict_parameter_slots (o : ι → Fin m) (r : ι → List (Fin d))
    (hu : ContDiff ℝ ∞ u) (P : Fin ρ → Vector d × (ι → ℝ) → ℝ)
    (hp : ∀ b, ContDiff ℝ ∞ (P b)) :
    ∃ f : Fin ρ → Vector d → ℝ, (∀ b, ContDiff ℝ ∞ (f b)) ∧
      ∀ b js, iteratedPartial js (f b) =
        iteratedPartial js (fun y => P b (y,fieldSlots o r u y)) := by
  refine ⟨fun b y => P b (y,fieldSlots o r u y),?_,fun _ _ => rfl⟩
  intro b
  exact (hp b).comp (contDiff_id.prodMk (fieldSlots_smooth o r hu))
end LeanSolid.Noether
