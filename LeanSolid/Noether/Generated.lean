module

public import LeanSolid.Noether.HilbertExamples
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Linarith

/-! Generating a symmetry group from complete characteristics in §6.
Completeness is an existence assumption for individual trajectories.
No group operations or prior symmetry of the observable are assumed. -/
@[expose] public section
noncomputable section
open LeanSolid.Math Set
open scoped ContDiff
namespace LeanSolid.Noether

variable {M : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]

theorem complete_steps {X : M → M} (hx : ContDiff ℝ 1 X)
    (hc : ∀ w, ∃ c : ℝ → M, c 0 = w ∧ ∀ t, HasDerivAt c (X (c t)) t) :
    ∃ U : ℝ → Equiv.Perm M, U 0 = 1 ∧ (∀ s t, U (s+t) = U s * U t) ∧
      ∀ w t, HasDerivAt (fun r => U r w) (X (U t w)) t := by
  choose F h0 hd using hc
  have h (w : M) (s t : ℝ) : F (F w t) s = F w (s+t) := by
    have hz : (0:ℝ) ∈ Ioo (-|s|-1) (|s|+1) := by
      constructor <;> linarith [abs_nonneg s]
    have hs : s ∈ Ioo (-|s|-1) (|s|+1) := by
      constructor <;> linarith [neg_abs_le s,le_abs_self s]
    exact local_trajectory_unique (f := F (F w t)) (g := fun r => F w (r+t))
      hx hz (fun r _ => hd _ r) (fun r _ => (hd w (r+t)).comp_add_const r t)
      (by simp [h0]) hs
  let U := fun t : ℝ => (⟨fun w => F w t,fun w => F w (-t),
    fun w => by simp [h,h0],fun w => by simp [h,h0]⟩ : Equiv.Perm M)
  exact ⟨U,Equiv.ext h0,fun s t => Equiv.ext fun w => (h w s t).symm,hd⟩

/-- The generated group preserves the action I by its first variation.
The result covers every finite specialization simultaneously. -/
theorem generate_symmetries {P : Type*} (X : P → M → M) (I : M → ℝ)
    (hx : ∀ p, ContDiff ℝ 1 (X p)) (hi : Differentiable ℝ I)
    (hz : ∀ p w, fderiv ℝ I w (X p w) = 0)
    (hc : ∀ p w, ∃ c : ℝ → M, c 0 = w ∧ ∀ t, HasDerivAt c (X p (c t)) t) :
    ∃ U : P → ℝ → Equiv.Perm M, (∀ p, U p 0 = 1) ∧
      (∀ p s t, U p (s+t) = U p s * U p t) ∧
      (∀ p w t, HasDerivAt (fun r => U p r w) (X p (U p t w)) t) ∧
      (∀ g ∈ flowGroup U, ∀ w, I (g w) = I w) ∧
      ∀ (n : ℕ) (T : Fin n → ℝ → Equiv.Perm M) (p : Fin n → P),
        (∀ j, T j 0 = 1) →
        (∀ j w t, t ∈ Icc (-1:ℝ) 1 →
          HasDerivAt (fun s => T j s w) (X (p j) (T j t w)) t) →
        flowGroup T ≤ flowGroup U := by
  choose U h0 hm hd using fun p => complete_steps (hx p) (hc p)
  refine ⟨U,h0,hm,hd,?_,?_⟩
  · intro g hg
    induction hg using Subgroup.closure_induction with
    | mem g h =>
      obtain ⟨p,t,_,rfl⟩ := h
      intro w
      have hr (s : ℝ) : HasDerivAt (fun r => I (U p r w)) 0 s :=
        ((hi _).hasFDerivAt.comp_hasDerivAt s (hd p w s)).congr_deriv (hz p _)
      have he := isOpen_univ.is_const_of_fderiv_eq_zero isPreconnected_univ
        (fun s _ => (hr s).differentiableAt.differentiableWithinAt)
        (fun s _ => by simp [← toSpanSingleton_deriv,(hr s).deriv]) (mem_univ t) (mem_univ 0)
      simpa [h0] using he
    | one => intro w; rfl
    | mul a b _ _ ha hb => intro w; exact (ha (b w)).trans (hb w)
    | inv a _ ha => intro w; simpa using (ha (a⁻¹ w)).symm
  · intro n T p hb ht
    unfold flowGroup
    rw [Subgroup.closure_le]
    rintro _ ⟨j,t,hj,rfl⟩
    apply Subgroup.subset_closure
    refine ⟨p j,t,hj,Equiv.ext fun w => ?_⟩
    exact local_trajectory_unique (hx (p j)) (by constructor <;> norm_num)
      (fun s _ => hd (p j) w s) (ht j w) (by simp [h0,hb]) hj

/-- Construct the containing group from an infinitesimal family.
The hypothesis on the action is its derivative along gauge directions,
as obtained under the boundary hypotheses of the variational converse.
The input supplies individual global solutions, no group or inclusion. -/
theorem containing_group {d m ρ n : ℕ} {κ : Type*} [Fintype κ]
    (ds : Fin ρ → κ → List (Fin d))
    (G : M → Fin ρ → Fin m → κ → Vector d → ℝ)
    (read : M → M → Fin m → Vector d → ℝ) (sep : ∀ w, Function.Injective (read w))
    (hg : ∀ w b a k, ContDiff ℝ ∞ (G w b a k))
    (Y : (Fin ρ → Vector d → ℝ) → M → M)
    (I : M → ℝ) (hi : Differentiable ℝ I)
    (hy : ∀ f, (∀ b, ContDiff ℝ ∞ (f b)) →
      ContDiff ℝ 1 (Y f) ∧ (∀ w, read w (Y f w) = gaugeFamily ds (G w) f) ∧
      (∀ w, fderiv ℝ I w (Y f w) = 0) ∧
      ∀ w, ∃ c : ℝ → M, c 0 = w ∧ ∀ t, HasDerivAt c (Y f (c t)) t)
    (T : Fin n → ℝ → Equiv.Perm M) (X : Fin n → M → M)
    (hb : ∀ j, T j 0 = 1) (hq : ∀ j w a, Continuous (read w (X j w) a))
    (ht : ∀ j w t, t ∈ Icc (-1:ℝ) 1 →
      HasDerivAt (fun s => T j s w) (X j (T j t w)) t)
    (h : ∀ j, ∃ f, (∀ b, ContDiff ℝ ∞ (f b)) ∧
      ∀ w, Improper ds (G w) (read w (X j w)) f) :
    ∃ H : Subgroup (Equiv.Perm M), flowGroup T ≤ H ∧
      (∀ g ∈ H, ∀ w, I (g w) = I w) ∧
      ∀ f, (∀ b, ContDiff ℝ ∞ (f b)) →
        ∃ U : ℝ → Equiv.Perm M, U 0 = 1 ∧ (∀ t ∈ Ioo (-1:ℝ) 1, U t ∈ H) ∧
          ∀ w t, HasDerivAt (fun s => U s w) (Y f (U t w)) t := by
  let P := {f : Fin ρ → Vector d → ℝ // ∀ b, ContDiff ℝ ∞ (f b)}
  obtain ⟨U,h0,_,hd,hinv,hincl⟩ := generate_symmetries (fun f : P => Y f.val) I
    (fun f => (hy _ f.property).1) hi (fun f => (hy _ f.property).2.2.1)
    (fun f => (hy _ f.property).2.2.2)
  choose f hf he using h
  refine ⟨flowGroup U,hincl n T (fun j => ⟨f j,hf j⟩) hb ?_,hinv,?_⟩
  · intro j w t hmem
    have eq (z) : X j z = Y (f j) z := sep z
      (((improper_iff_specialization (hg z) (hf j) (hq j z)).mp (he j z)).trans
        ((hy _ (hf j)).2.1 z).symm)
    simpa only [eq] using ht j w t hmem
  · intro g hh
    let p : P := ⟨g,hh⟩
    exact ⟨U p,h0 p,fun t hmem => Subgroup.subset_closure ⟨p,t,hmem,rfl⟩,hd p⟩

end LeanSolid.Noether
