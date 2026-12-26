module

public import LeanSolid.Constitutive.Hyperelasticity.Ericksen.Spatial.Reconstruction.Rigidity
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

variable {p q w : PlacementJet} {a y : V}

/-- A jet over D with positive determinant whose gradient induces the metric c at its point. -/
def Valid (D : Set V) (c : V → Mat) (p : PlacementJet) : Prop :=
  p.point ∈ D ∧ 0 < jacobian p.grad ∧ rightCauchyGreen p.grad = c p.point

theorem jet_valid (hp : IsDevelopmentOn D c ψ) (hx : x ∈ D) :
    Valid D c (jetAt ψ x) := ⟨hx, hp.2.1.2 x hx, hp.2.2 hx⟩

theorem move_dev (hp : IsDevelopmentOn D c ψ) {Q : Mat} (hQ : IsRotationMatrix Q)
    (b : V) : IsDevelopmentOn D c (fun y => Q.mulVec (ψ y) + b) := by
  refine ⟨hp.1, ⟨?_, ?_⟩, ?_⟩
  · exact ((asLinear Q).contDiff.comp_contDiffOn hp.2.1.1).add contDiffOn_const
  · intro z hz
    rw [rigid_gradient hp hz, jacobian_mul, show jacobian Q = 1 from hQ.2, one_mul]
    exact hp.2.1.2 z hz
  · intro z hz
    rw [spatialMetric, rigid_gradient hp hz, rightCauchyGreen, Matrix.transpose_mul,
      Matrix.mul_assoc, ← Matrix.mul_assoc Q.transpose, hQ.1, Matrix.one_mul]
    exact hp.2.2 hz

theorem fit_jet (hp : IsDevelopmentOn D c ψ) (hv : Valid D c p) :
    ∃ φ : V → V, IsDevelopmentOn D c φ ∧ jetAt φ p.point = p := by
  let B := deformationGradient ψ p.point
  let Q := p.grad * B⁻¹
  have hb : 0 < jacobian B := hp.2.1.2 p.point hv.1
  have hQ : IsRotationMatrix Q := match_rotation hv.2.1 hb
    (hv.2.2.trans (hp.2.2 hv.1).symm)
  let b := p.value - Q.mulVec (ψ p.point)
  refine ⟨_, move_dev hp hQ b, ?_⟩
  have h1 : Q * B = p.grad :=
    Matrix.nonsing_inv_mul_cancel_right B p.grad (isUnit_iff_ne_zero.mpr hb.ne')
  unfold jetAt
  dsimp only
  rw [rigid_gradient hp hv.1, h1, show Q.mulVec (ψ p.point) + b = p.value by unfold b; abel]

theorem jet_unique (hd : IsConnected D) (hc : IsMetricOn D c)
    (hψ : IsDevelopmentOn D c ψ) (hφ : IsDevelopmentOn D c φ)
    (hx : x ∈ D) (he : jetAt ψ x = jetAt φ x) (hy : y ∈ D) :
    jetAt ψ y = jetAt φ y := by
  obtain ⟨Q,b,hQ,heq⟩ := developments_rigid hd hc hψ hφ
  have hgrad (z : V) (hz : z ∈ D) :
      deformationGradient φ z = Q * deformationGradient ψ z :=
    (gradient_congr (f := φ) (g := fun u => Q.mulVec (ψ u) + b)
      (eventually_of_mem (hc.1.mem_nhds hz) heq)).trans (rigid_gradient hψ hz Q b)
  have h0 : deformationGradient ψ x = deformationGradient φ x :=
    congrArg PlacementJet.grad he
  have hu := isUnit_iff_ne_zero.mpr (show (deformationGradient ψ x).det ≠ 0 from
    (hψ.2.1.2 x hx).ne')
  have hi : Q = 1 := by
    rw [← Matrix.mul_nonsing_inv_cancel_right (deformationGradient ψ x) Q hu,
      ← hgrad x hx, ← h0, Matrix.mul_nonsing_inv _ hu]
  subst Q
  have hval : ψ x = φ x := congrArg PlacementJet.value he
  rw [heq x hx, Matrix.one_mulVec] at hval
  have hb : b = 0 := add_left_cancel (hval.symm.trans (add_zero _).symm)
  unfold jetAt
  rw [heq y hy, hgrad y hy, hb, add_zero, Matrix.one_mulVec, Matrix.one_mul]

theorem metric_restrict (hc : IsMetricOn D c) {U : Set V} (ho : IsOpen U)
    (hs : U ⊆ D) : IsMetricOn U c :=
  ⟨ho, fun z hz => hc.2.1 z (hs hz), fun i j => (hc.2.2 i j).mono hs⟩

/-- One ball with an available local development. -/
structure Patch (D : Set V) (c : V → Mat) where
  center : V
  radius : ℝ
  pos : 0 < radius
  sub : Metric.ball center radius ⊆ D
  dev : V → V
  realizes : IsDevelopmentOn (Metric.ball center radius) c dev

/-- The ball on which a patch gives its development. -/
abbrev Patch.dom (U : Patch D c) := Metric.ball U.center U.radius

theorem patch_at (hc : IsMetricOn D c) (hf : IsFlatOn D c) (hx : x ∈ D) :
    ∃ U : Patch D c, x ∈ U.dom := by
  obtain ⟨s,hs,hD,Ω,χ,g,h⟩ := (flat_iff_locally_realizable hc).mp hf x hx
  have hg := (reconstruction_iff_injective (c := c) (Metric.isConnected_ball hs) g).mp
    ⟨Ω,χ,h⟩
  exact ⟨⟨x,s,hs,hD,g,hg.1⟩, Metric.mem_ball_self hs⟩

theorem Patch.step (U : Patch D c) (hψ : IsDevelopmentOn U.dom c ψ)
    (hx : x ∈ U.dom) (hy : y ∈ U.dom) : JetStep D c (jetAt ψ x) (jetAt ψ y) :=
  ⟨U.center,U.radius,ψ,U.pos,U.sub,hx,hy,hψ,rfl,rfl⟩

theorem Patch.fit (U : Patch D c) (hp : Valid D c p) (hx : p.point ∈ U.dom) :
    ∃ g, IsDevelopmentOn U.dom c g ∧ jetAt g p.point = p :=
  fit_jet U.realizes ⟨hx, hp.2⟩

theorem step_symm (h : JetStep D c p q) : JetStep D c q p := by
  obtain ⟨a,s,g,hs,hsub,hp,hq,hg,h1,h2⟩ := h
  exact ⟨a,s,g,hs,hsub,hq,hp,hg,h2,h1⟩

theorem step_valid (h : JetStep D c p q) : Valid D c q := by
  obtain ⟨a,s,g,hs,hsub,_,hq,hg,_,he⟩ := h
  have hv := jet_valid hg hq
  exact he ▸ (show Valid D c (jetAt g q.point) from ⟨hsub hq,hv.2⟩)

theorem step_follow (hc : IsMetricOn D c) {U : Set V} (hs : U ⊆ D) (hv : Convex ℝ U)
    (hg : IsDevelopmentOn U c ψ) (hp : p.point ∈ U) (hq : q.point ∈ U)
    (he : jetAt ψ p.point = p) (h : JetStep D c p q) : jetAt ψ q.point = q := by
  obtain ⟨a,s,g,_,_,hp',hq',hg',h1,h2⟩ := h
  have ho := hg.1.inter hg'.1
  have hx : p.point ∈ U ∩ Metric.ball a s := ⟨hp,hp'⟩
  have hd := (hv.inter (convex_ball a s)).isConnected ⟨_,hx⟩
  exact (jet_unique hd (metric_restrict hc ho (Set.inter_subset_left.trans hs))
    (restrict_dev hg ho Set.inter_subset_left) (restrict_dev hg' ho Set.inter_subset_right)
    hx (he.trans h1.symm) ⟨hq,hq'⟩).trans h2

theorem Patch.advance (U : Patch D c) (hp : Valid D c p) (hx : p.point ∈ U.dom)
    (hy : y ∈ U.dom) : ∃ q, JetStep D c p q ∧ q.point = y := by
  obtain ⟨g,hg,he⟩ := U.fit hp hx
  exact ⟨jetAt g y, he ▸ U.step hg hx hy, rfl⟩

theorem chain_symm (h : Continues D c p q) : Continues D c q p := by
  unfold Continues at *
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact (Relation.ReflTransGen.single (step_symm h)).trans ih

theorem chain_valid (h : Continues D c p q) (hp : Valid D c p) : Valid D c q := by
  rcases Relation.ReflTransGen.cases_tail h with e | ⟨w,_,hw⟩
  · exact e ▸ hp
  · exact step_valid hw

theorem chain_global (hc : IsMetricOn D c) (hg : IsDevelopmentOn D c ψ)
    (h : Continues D c p q) (he : jetAt ψ p.point = p) : jetAt ψ q.point = q := by
  unfold Continues at h
  induction h with
  | refl => exact he
  | @tail u v _ h ih =>
    have h' := h
    obtain ⟨a,s,_,_,hs,hu,hv,_⟩ := h
    exact step_follow hc hs (convex_ball a s) (restrict_dev hg Metric.isOpen_ball hs)
      hu hv ih h'

theorem global_chain_data (hc : IsMetricOn D c) (hg : IsDevelopmentOn D c ψ)
    (h : Continues D c p q) :
    p = q ∨ ∃ φ, IsDevelopmentOn D c φ ∧ jetAt φ p.point = p ∧ jetAt φ q.point = q := by
  rcases Relation.ReflTransGen.cases_tail h with e | ⟨u,_,hu⟩
  · exact Or.inl e.symm
  obtain ⟨g,hg',he⟩ := fit_jet hg (step_valid hu)
  exact Or.inr ⟨g,hg',chain_global hc hg' (chain_symm h) he,he⟩

theorem continue_to_point (hd : IsConnected D) (hc : IsMetricOn D c)
    (hf : IsFlatOn D c) (hx : x ∈ D) (b : V)
    (hA : 0 < jacobian A) (hgram : rightCauchyGreen A = c x) :
    ∀ y ∈ D, ∃ q : PlacementJet, Continues D c ⟨x, b, A⟩ q ∧ q.point = y := by
  let P := fun z w => ∀ p : PlacementJet, Valid D c p → p.point = z →
    ∃ q, Continues D c p q ∧ q.point = w
  have localP (U : Patch D c) {z w : V} (hz : z ∈ U.dom) (hw : w ∈ U.dom) : P z w := by
    rintro p hp rfl
    obtain ⟨q,hq,e⟩ := U.advance hp hz hw
    exact ⟨q, Relation.ReflTransGen.single hq,e⟩
  have near (z : V) (hz : z ∈ D) : ∀ᶠ w in 𝓝[D] z, P z w ∧ P w z := by
    obtain ⟨U,hU⟩ := patch_at hc hf hz
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.isOpen_ball.mem_nhds hU)] with w hw
    exact ⟨localP U hU hw,localP U hw hU⟩
  have trans : ∀ z w u, z ∈ D → w ∈ D → u ∈ D → P z w → P w u → P z u := by
    intro z w u _ _ _ h1 h2 p hp ep
    obtain ⟨q,hq,eq⟩ := h1 p hp ep
    obtain ⟨l,hl,el⟩ := h2 q (chain_valid hq hp) eq
    exact ⟨l,Relation.ReflTransGen.trans hq hl,el⟩
  intro y hy
  exact hd.isPreconnected.induction₂' P near trans hx hy ⟨x,b,A⟩ ⟨hx,hA,hgram⟩ rfl

end LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Spatial.Reconstruction
