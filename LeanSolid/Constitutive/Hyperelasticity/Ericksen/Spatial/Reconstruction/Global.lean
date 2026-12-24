module

public import LeanSolid.Constitutive.Hyperelasticity.Ericksen.Spatial.Reconstruction.Jets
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

variable {p q : PlacementJet}

theorem dev_flat (hc : IsMetricOn D c) (hg : IsDevelopmentOn D c ψ) : IsFlatOn D c := by
  apply (flat_iff_locally_realizable hc).mpr
  intro y hy
  obtain ⟨s,hs,hsub,hi⟩ := dev_ball hg hy
  obtain ⟨Ω,χ,hχ⟩ := (reconstruction_iff_injective (c := c) (Metric.isConnected_ball hs) ψ).mpr
    ⟨restrict_dev hg Metric.isOpen_ball hsub,hi⟩
  exact ⟨s,hs,hsub,Ω,χ,ψ,hχ⟩

theorem dev_monodromy (hc : IsMetricOn D c) (hg : IsDevelopmentOn D c ψ) :
    HasTrivialMonodromy D c := by
  intro p q h he
  rcases global_chain_data hc hg h with h | ⟨φ,_,hp,hq⟩
  · exact h
  rw [he] at hp
  exact hp.symm.trans hq

theorem local_jet_section (U : Patch D c) (hm : HasTrivialMonodromy D c)
    (hp : Valid D c p) (J : V → PlacementJet)
    (hr : ∀ z ∈ D, Continues D c p (J z)) (hb : ∀ z ∈ D, (J z).point = z) :
    ∃ φ, IsDevelopmentOn U.dom c φ ∧ ∀ z ∈ U.dom, J z = jetAt φ z := by
  have hx : U.center ∈ U.dom := Metric.mem_ball_self U.pos
  have ht := hr _ (U.sub hx)
  have he := hb _ (U.sub hx)
  obtain ⟨g,hg,hj⟩ := U.fit (chain_valid ht hp) (he.symm ▸ hx)
  rw [he] at hj
  refine ⟨g,hg,?_⟩
  intro z hz
  have hs := U.step hg hx hz
  rw [hj] at hs
  exact hm _ _ (Relation.ReflTransGen.trans (chain_symm (hr _ (U.sub hz)))
    (Relation.ReflTransGen.tail ht hs)) (hb _ (U.sub hz))

theorem section_dev (hc : IsMetricOn D c) (hf : IsFlatOn D c)
    (hm : HasTrivialMonodromy D c) (hp : Valid D c p) (J : V → PlacementJet)
    (hr : ∀ z ∈ D, Continues D c p (J z)) (hb : ∀ z ∈ D, (J z).point = z) :
    IsDevelopmentOn D c (fun z => (J z).value) := by
  let g := fun z => (J z).value
  have h (z : V) (hz : z ∈ D) : ContDiffAt ℝ 3 g z ∧ 0 < jacobian (deformationGradient g z) ∧
      spatialMetric g z = c z := by
    obtain ⟨U,hU⟩ := patch_at hc hf hz
    obtain ⟨φ,hφ,he⟩ := local_jet_section U hm hp J hr hb
    have hn := hφ.1.mem_nhds hU
    have heq : g =ᶠ[𝓝 z] φ := eventually_of_mem hn fun y hy =>
      congrArg PlacementJet.value (he y hy)
    refine ⟨(hφ.2.1.1.contDiffAt hn).congr_of_eventuallyEq heq, ?_⟩
    rw [spatialMetric, gradient_congr heq]
    exact ⟨hφ.2.1.2 z hU,hφ.2.2 hU⟩
  exact ⟨hc.1,⟨fun z hz => (h z hz).1.contDiffWithinAt,fun z hz => (h z hz).2.1⟩,
    fun z hz => (h z hz).2.2⟩

theorem development_iff (hd : IsConnected D) (hc : IsMetricOn D c) :
    (∃ ψ : V → V, IsDevelopmentOn D c ψ) ↔
      IsFlatOn D c ∧ HasTrivialMonodromy D c := by
  constructor
  · rintro ⟨ψ,hψ⟩
    exact ⟨dev_flat hc hψ, dev_monodromy hc hψ⟩
  rintro ⟨hf,hm⟩
  obtain ⟨x,hx⟩ := hd.nonempty
  obtain ⟨A,ha,he⟩ := gram_of_posDef (hc.2.1 x hx)
  let : Nonempty PlacementJet := ⟨⟨x,0,A⟩⟩
  choose! J hr hb using continue_to_point hd hc hf hx 0 ha he
  exact ⟨_, section_dev hc hf hm (p := ⟨x,0,A⟩) ⟨hx,ha,he⟩ J hr hb⟩

theorem dev_inj_transfer (hd : IsConnected D) (hc : IsMetricOn D c)
    (hg : IsDevelopmentOn D c ψ) (hi : Set.InjOn ψ D) (hφ : IsDevelopmentOn D c φ) :
    Set.InjOn φ D := by
  obtain ⟨Q,b,hQ,h⟩ := developments_rigid hd hc hg hφ
  have hu : IsUnit Q := (Matrix.isUnit_iff_isUnit_det Q).mpr (by rw [hQ.2]; exact isUnit_one)
  intro z hz w hw he
  rw [h z hz, h w hw] at he
  exact hi hz hw (Matrix.mulVec_injective_of_isUnit hu (add_right_cancel he))

theorem dev_separates (hd : IsConnected D) (hc : IsMetricOn D c)
    (hg : IsDevelopmentOn D c ψ) (hi : Set.InjOn ψ D) : SeparatesPoints D c := by
  intro p q h he
  rcases Relation.ReflTransGen.cases_tail h with e | ⟨w,_,hw⟩
  · exact congrArg PlacementJet.point e.symm
  have hq := step_valid hw
  have hp := chain_valid (chain_symm h) hq
  obtain ⟨φ,hφ,hj⟩ := fit_jet hg hp
  have hk := chain_global hc hφ h hj
  exact dev_inj_transfer hd hc hg hi hφ hp.1 hq.1
    ((congrArg PlacementJet.value hj).trans (he.trans (congrArg PlacementJet.value hk).symm))

theorem dev_chain (hd : IsConnected D) (hc : IsMetricOn D c)
    (hg : IsDevelopmentOn D c ψ) (hx : x ∈ D) {y : V} (hy : y ∈ D) :
    Continues D c (jetAt ψ x) (jetAt ψ y) := by
  obtain ⟨q,hq,he⟩ := continue_to_point hd hc (dev_flat hc hg) hx (ψ x)
    (hg.2.1.2 x hx) (hg.2.2 hx) y hy
  have h := chain_global hc hg hq rfl
  rw [he] at h
  rw [h]
  exact hq

theorem global_reconstruction_iff (hd : IsConnected D) (hc : IsMetricOn D c) :
    (∃ (Ω : Set V) (χ ψ : V → V), IsReconstructionOn D c Ω χ ψ) ↔
      IsFlatOn D c ∧ HasTrivialMonodromy D c ∧ SeparatesPoints D c := by
  constructor
  · rintro ⟨Ω,χ,ψ,h⟩
    obtain ⟨hg,hi⟩ := (reconstruction_iff_injective (c := c) hd ψ).mp ⟨Ω,χ,h⟩
    exact ⟨dev_flat hc hg,dev_monodromy hc hg,dev_separates hd hc hg hi⟩
  rintro ⟨hf,hm,hs⟩
  obtain ⟨ψ,hψ⟩ := (development_iff hd hc).mpr ⟨hf,hm⟩
  have hi : Set.InjOn ψ D := fun _ hx _ hy e => hs _ _ (dev_chain hd hc hψ hx hy) e
  obtain ⟨Ω,χ,h⟩ := (reconstruction_iff_injective hd ψ).mpr ⟨hψ,hi⟩
  exact ⟨Ω,χ,ψ,h⟩

end LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial.Reconstruction
