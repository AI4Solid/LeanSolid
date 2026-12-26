module

public import LeanSolid.Constitutive.Hyperelasticity.Ericksen.Spatial.Reconstruction.Global
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Module
import Mathlib.Tactic.Abel
import Mathlib.Analysis.Normed.Module.Connected
import LeanSolid.ContinuumMechanics.Theorems
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.UnitInterval
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section
namespace LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial.Reconstruction

open LeanSolid.Math LeanSolid.ContinuumMechanics LeanSolid.RigidBody

variable {D : Set V} {c : V → Mat} {ψ φ : V → V}
variable {x : V} {A : Mat} {r : ℝ} {G : V → Mat}

open Filter
open scoped Topology Matrix ContDiff
open scoped Matrix.Norms.Operator

set_option backward.isDefEq.respectTransparency false

open scoped unitInterval

variable {p q w : PlacementJet}

theorem step_eq (h : JetStep D c p q) (he : p.point = q.point) : p = q := by
  obtain ⟨_,_,g,_,_,_,_,_,hp,hq⟩ := h
  rw [he] at hp
  exact hp.symm.trans hq

theorem Patch.trans (U : Patch D c) (hc : IsMetricOn D c)
    (hp : p.point ∈ U.dom) (hq : q.point ∈ U.dom) (hw : w.point ∈ U.dom)
    (h : JetStep D c p q) (k : JetStep D c q w) : JetStep D c p w := by
  obtain ⟨g,hg,he⟩ := U.fit (step_valid (step_symm h)) hp
  have heq := step_follow hc U.sub (convex_ball _ _) hg hp hq he h
  have hew := step_follow hc U.sub (convex_ball _ _) hg hq hw heq k
  have hs := U.step hg hp hw
  rw [he,hew] at hs
  exact hs

theorem step_refl (hc : IsMetricOn D c) (hf : IsFlatOn D c) (hp : Valid D c p) :
    JetStep D c p p := by
  obtain ⟨U,hU⟩ := patch_at hc hf hp.1
  obtain ⟨q,h,e⟩ := U.advance hp hU hU
  have he := step_eq h e.symm
  rw [← he] at h
  exact h

/-- A lift needs only continuous base points and local agreement of jets. -/
def Lifted (D : Set V) (c : V → Mat) (F : ℝ → PlacementJet) : Prop :=
  Continuous (fun t => (F t).point) ∧ ∀ t, ∀ᶠ s in 𝓝 t, JetStep D c (F t) (F s)

theorem lift_step (h : JetStep D c p q) :
    ∃ F, Lifted D c F ∧ F 0 = p ∧ F 1 = q := by
  obtain ⟨a,s,g,hs,hD,hp,hq,hg,he,hk⟩ := h
  let u := Set.projIcc (0 : ℝ) 1 zero_le_one
  let γ := fun t => (1 - (u t : ℝ)) • p.point + (u t : ℝ) • q.point
  have hγ (t : ℝ) : γ t ∈ Metric.ball a s :=
    convex_ball a s hp hq (sub_nonneg.mpr (u t).property.2) (u t).property.1 (sub_add_cancel _ _)
  have h0 : γ 0 = p.point := by simp [γ, u]
  have h1 : γ 1 = q.point := by simp [γ, u]
  refine ⟨fun t => jetAt g (γ t), ⟨?_,?_⟩, ?_, ?_⟩
  · change Continuous γ
    unfold γ u
    fun_prop
  · exact fun t => Eventually.of_forall fun v =>
      ⟨a,s,g,hs,hD,hγ t,hγ v,hg,rfl,rfl⟩
  · exact (congrArg (jetAt g) h0).trans he
  · exact (congrArg (jetAt g) h1).trans hk

variable {F H : ℝ → PlacementJet}

theorem Lifted.reparam (h : Lifted D c F) {f : ℝ → ℝ} (hf : Continuous f) :
    Lifted D c (F ∘ f) :=
  ⟨h.1.comp hf, fun t => (hf.tendsto t).eventually (h.2 (f t))⟩

theorem Lifted.glue (h : Lifted D c F) (k : Lifted D c H) (a : ℝ) (he : F a = H a) :
    Lifted D c (fun t => if t ≤ a then F t else H t) := by
  constructor
  · simp only [apply_ite PlacementJet.point]
    exact h.1.if_le k.1 continuous_id continuous_const (fun t ht => by
      change t = a at ht
      subst t
      exact congrArg PlacementJet.point he)
  intro t
  rcases lt_trichotomy t a with ht | rfl | ht
  · filter_upwards [Iio_mem_nhds ht,h.2 t] with s hs hu
    rw [ite_eq_left ht.le, ite_eq_left (le_of_lt hs)]
    exact hu
  · filter_upwards [h.2 t,k.2 t] with s hs hu
    rw [ite_eq_left le_rfl]
    split
    · exact hs
    · rw [he]
      exact hu
  · filter_upwards [Ioi_mem_nhds ht,k.2 t] with s hs hu
    rw [ite_eq_right ht.not_ge, ite_eq_right (not_le_of_gt hs)]
    exact hu

theorem lift_concat (h : Lifted D c F) (k : Lifted D c H) (he : F 1 = H 0) :
    ∃ G, Lifted D c G ∧ G 0 = F 0 ∧ G 1 = H 1 := by
  have hf := h.reparam (f := fun t => 2 * t) (by fun_prop)
  have hk := k.reparam (f := fun t => 2 * t - 1) (by fun_prop)
  refine ⟨_, hf.glue hk (1/2) (by norm_num [Function.comp_def]; exact he), ?_, ?_⟩ <;>
    norm_num [Function.comp_def]

theorem lift_chain (hc : IsMetricOn D c) (hf : IsFlatOn D c) (hp : Valid D c p)
    (h : Continues D c p q) : ∃ F, Lifted D c F ∧ F 0 = p ∧ F 1 = q := by
  unfold Continues at h
  induction h with
  | refl => exact lift_step (step_refl hc hf hp)
  | tail _ h ih =>
    obtain ⟨F,hF,h0,h1⟩ := ih
    obtain ⟨H,hH,k0,k1⟩ := lift_step h
    obtain ⟨G,hG,g0,g1⟩ := lift_concat hF hH (h1.trans k0.symm)
    exact ⟨G,hG,g0.trans h0,g1.trans k1⟩

theorem Lifted.interval (h : Lifted D c F) (hc : IsMetricOn D c)
    (U : Patch D c) {a b : I} (hab : a ≤ b)
    (hs : ∀ t ∈ Set.Icc a b, (F t).point ∈ U.dom) : JetStep D c (F a) (F b) := by
  refine isPreconnected_Icc.induction₂ (fun t s : I => JetStep D c (F t) (F s))
    ?_ ?_ (fun _ _ _ _ => step_symm) (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab)
  · intro t _
    exact ((continuous_subtype_val.tendsto t).eventually (h.2 t)).filter_mono nhdsWithin_le_nhds
  · exact fun _ _ _ ht hu hv => U.trans hc (hs _ ht) (hs _ hu) (hs _ hv)

end LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial.Reconstruction
