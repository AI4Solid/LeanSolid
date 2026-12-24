module

public import LeanSolid.Constitutive.Hyperelasticity.Ericksen.Spatial.Reconstruction.Lifts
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

variable {p q w : PlacementJet} {γ δ : ℕ → V} {n : ℕ}

/-- Consecutive jets along a sampled row of a homotopy. -/
inductive Walk (D : Set V) (c : V → Mat) (γ : ℕ → V) (p : PlacementJet) :
    ℕ → PlacementJet → Prop
  | start (h : p.point = γ 0) : Walk D c γ p 0 p
  | next {n : ℕ} {q w : PlacementJet} (prev : Walk D c γ p n q)
      (step : JetStep D c q w) (endpt : w.point = γ (n+1)) : Walk D c γ p (n+1) w

theorem Walk.point (h : Walk D c γ p n q) : q.point = γ n := by
  cases h with
  | start he => exact he
  | next _ _ he => exact he

theorem Walk.constant (h : Walk D c γ p n q) (he : ∀ i, γ i = p.point) : p = q := by
  induction h with
  | start _ => rfl
  | next prev step endpt ih =>
    exact ih.trans (step_eq step ((prev.point.trans (he _)).trans (endpt.trans (he _)).symm))

/-- Consecutive points of two sequences lie in a common patch at each step. -/
def RowCover (D : Set V) (c : V → Mat) (γ δ : ℕ → V) : Prop :=
  ∀ i, ∃ U : Patch D c, γ i ∈ U.dom ∧ γ (i+1) ∈ U.dom ∧ δ i ∈ U.dom ∧ δ (i+1) ∈ U.dom

theorem Walk.transfer (h : Walk D c γ p n q) (hc : IsMetricOn D c) (hf : IsFlatOn D c)
    (hp : Valid D c p) (hδ : p.point = δ 0) (cover : RowCover D c γ δ) :
    ∃ q', Walk D c δ p n q' ∧ JetStep D c q q' := by
  induction h with
  | start _ => exact ⟨_,.start hδ,step_refl hc hf hp⟩
  | @next i a b prev step endpt ih =>
    obtain ⟨a',ha',hstep⟩ := ih
    obtain ⟨U,ha,hb,hv,hw⟩ := cover i
    rw [← prev.point] at ha
    rw [← endpt] at hb
    rw [← ha'.point] at hv
    obtain ⟨w,hs,he⟩ := U.advance (step_valid step) hb hw
    rw [← he] at hw
    have hdiag := U.trans hc hv ha hb (step_symm hstep) step
    exact ⟨w,.next ha' (U.trans hc hv hb hw hdiag hs) he,hs⟩

theorem walk_rows (hc : IsMetricOn D c) (hf : IsFlatOn D c)
    (hp : Valid D c p) (R : ℕ → ℕ → V) (hstart : ∀ i, R i 0 = p.point)
    (hend : ∀ i, R i n = q.point) (hcov : ∀ i, RowCover D c (R i) (R (i+1)))
    (h : Walk D c (R 0) p n q) (i : ℕ) : Walk D c (R i) p n q := by
  induction i with
  | zero => exact h
  | succ i ih =>
    obtain ⟨w,hw,hs⟩ := ih.transfer hc hf hp (hstart _).symm (hcov i)
    have e := step_eq hs (hw.point.trans (hend _)).symm
    rw [e]
    exact hw

/-- Each rectangle of the sampled homotopy is contained in a single realization ball. -/
def Grid (D : Set V) (c : V → Mat) (H : I × I → V) (t : ℕ → I) : Prop :=
  ∀ i j, ∃ U : Patch D c, Set.Icc (t i) (t (i+1)) ×ˢ Set.Icc (t j) (t (j+1)) ⊆ H ⁻¹' U.dom

variable {H : I × I → V} {t : ℕ → I} {F : ℝ → PlacementJet}

theorem grid_exists (hc : IsMetricOn D c) (hf : IsFlatOn D c)
    (hH : Continuous H) (hm : ∀ u, H u ∈ D) :
    ∃ (t : ℕ → I) (n : ℕ), t 0 = 0 ∧ t n = 1 ∧ Monotone t ∧ Grid D c H t := by
  let cover := fun U : Patch D c => H ⁻¹' U.dom
  have ho (U : Patch D c) : IsOpen (cover U) := U.realizes.1.preimage hH
  have hcov : Set.univ ⊆ ⋃ U, cover U := by
    intro u _
    obtain ⟨U,hU⟩ := patch_at hc hf (hm u)
    exact Set.mem_iUnion.mpr ⟨U,hU⟩
  obtain ⟨t,h0,ht,⟨n,hn⟩,hg⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval_prod_self ho hcov
  exact ⟨t,n,h0,hn n le_rfl,ht,hg⟩

theorem Grid.rows (h : Grid D c H t) (ht : Monotone t) (i : ℕ) :
    RowCover D c (fun j => H (t i,t j)) (fun j => H (t (i+1),t j)) := by
  intro j
  obtain ⟨U,hu⟩ := h i j
  have hi := ht (Nat.le_succ i)
  have hj := ht (Nat.le_succ j)
  exact ⟨U,hu ⟨⟨le_rfl,hi⟩,⟨le_rfl,hj⟩⟩, hu ⟨⟨le_rfl,hi⟩,⟨hj,le_rfl⟩⟩,
    hu ⟨⟨hi,le_rfl⟩,⟨le_rfl,hj⟩⟩, hu ⟨⟨hi,le_rfl⟩,⟨hj,le_rfl⟩⟩⟩

theorem Grid.first (h : Grid D c H t) (hc : IsMetricOn D c) (ht : Monotone t)
    (hF : Lifted D c F) (hbase : ∀ a : I, H (t 0,a) = (F a).point)
    (n : ℕ) : Walk D c (fun j => H (t 0,t j)) (F (t 0)) n (F (t n)) := by
  induction n with
  | zero => exact .start (hbase _).symm
  | succ n ih =>
    obtain ⟨U,hU⟩ := h 0 n
    refine .next ih (hF.interval hc U (ht (Nat.le_succ _)) ?_) (hbase _).symm
    intro a ha
    rw [← hbase]
    exact hU ⟨⟨le_rfl,ht (Nat.le_succ 0)⟩,ha⟩

theorem lift_contract (hc : IsMetricOn D c) (hf : IsFlatOn D c)
    (hF : Lifted D c F) (h0 : F 0 = p) (h1 : F 1 = q)
    (hH : Continuous H) (hm : ∀ u, H u ∈ D)
    (hbot : ∀ a : I, H (0,a) = (F a).point)
    (htop : ∀ a : I, H (1,a) = p.point)
    (hleft : ∀ a : I, H (a,0) = p.point)
    (hright : ∀ a : I, H (a,1) = q.point) : p = q := by
  obtain ⟨t,n,ht0,ht1,ht,hg⟩ := grid_exists hc hf hH hm
  have hp := step_valid (hF.2 0).self_of_nhds
  rw [h0] at hp
  let R := fun i j => H (t i,t j)
  have hs (i : ℕ) : R i 0 = p.point := by unfold R; rw [ht0,hleft]
  have he (i : ℕ) : R i n = q.point := by unfold R; rw [ht1,hright]
  have base : Walk D c (R 0) p n q := by
    have h := hg.first hc ht hF (by rw [ht0]; exact hbot) n
    have e0 : F (t 0) = p := by rw [ht0]; exact h0
    have e1 : F (t n) = q := by rw [ht1]; exact h1
    rw [e0,e1] at h
    exact h
  exact (walk_rows hc hf hp R hs he (hg.rows ht) base n).constant (by
    intro i
    unfold R
    rw [ht1,htop])

theorem lift_loop (hs : IsSimplyConnected D) (hc : IsMetricOn D c) (hf : IsFlatOn D c)
    (hF : Lifted D c F) (h0 : F 0 = p) (h1 : F 1 = q) (he : p.point = q.point) :
    p = q := by
  let γ : Path p.point p.point :=
    { toFun := fun a => (F a).point
      continuous_toFun := hF.1.comp continuous_subtype_val
      source' := congrArg PlacementJet.point h0
      target' := (congrArg PlacementJet.point h1).trans he.symm }
  have hmem : ∀ a, γ a ∈ D := fun a => (step_valid (hF.2 a).self_of_nhds).1
  obtain ⟨K,hK⟩ := (isSimplyConnected_iff_exists_homotopy_refl_forall_mem.mp hs).2
    _ γ hmem
  exact lift_contract hc hf hF h0 h1 K.continuous hK
    K.toHomotopy.map_zero_left K.toHomotopy.map_one_left K.source
    (fun a => (K.target a).trans he)

theorem monodromy_of_simplyConnected (hs : IsSimplyConnected D)
    (hc : IsMetricOn D c) (hf : IsFlatOn D c) :
    HasTrivialMonodromy D c := by
  intro p q h he
  rcases Relation.ReflTransGen.cases_tail (chain_symm h) with e | ⟨_,_,hw⟩
  · exact e
  obtain ⟨F,hF,h0,h1⟩ := lift_chain hc hf (step_valid hw) h
  exact lift_loop hs hc hf hF h0 h1 he

theorem exists_development_of_simplyConnected (hs : IsSimplyConnected D)
    (hc : IsMetricOn D c) (hf : IsFlatOn D c) :
    ∃ ψ : V → V, IsDevelopmentOn D c ψ := by
  exact (development_iff hs.isPathConnected.isConnected hc).mpr
    ⟨hf,monodromy_of_simplyConnected hs hc hf⟩

theorem reconstruction_iff_of_simplyConnected (hs : IsSimplyConnected D)
    (hc : IsMetricOn D c) (hf : IsFlatOn D c) :
    (∃ (Ω : Set V) (χ ψ : V → V), IsReconstructionOn D c Ω χ ψ) ↔
      SeparatesPoints D c := by
  rw [global_reconstruction_iff hs.isPathConnected.isConnected hc]
  exact ⟨fun h => h.2.2,fun h => ⟨hf,monodromy_of_simplyConnected hs hc hf,h⟩⟩

end LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial.Reconstruction
