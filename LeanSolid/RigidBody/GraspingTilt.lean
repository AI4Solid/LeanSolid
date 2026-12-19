module

public import LeanSolid.RigidBody.GraspingCore
import Mathlib.Tactic.Linarith

/-! A nearest-point construction for isolated insphere contacts.
The center moves, without any inverse for a curvature operator. -/
@[expose] public section
noncomputable section
namespace LeanSolid.RigidBody.Grasping

open LeanSolid.Math Filter Set Metric
open scoped RealInnerProductSpace Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {K : Set E} {A : E → E → Prop} {b c p z : E} {δ : ℝ}

/-- Closed exterior restricted to a compact neighborhood. -/
def exteriorCap (K : Set E) (b : E) (δ : ℝ) := closedBall b δ ∩ (interior K)ᶜ

theorem cap_normal (hc : IsClosed K) (h : ∀ x ∈ frontier K, HasLocalContactModel K A x)
    (hz : z ∈ interior K) (hp : p ∈ exteriorCap K b δ) (hi : p ∈ ball b δ)
    (hm : ∀ x ∈ exteriorCap K b δ, dist z p ≤ dist z x) :
    p ∈ frontier K ∧ ∃ a : ℝ, 0 < a ∧ A p (a • (z - p)) := by
  let B := K ∪ (ball b δ)ᶜ
  have hr : 0 < dist z p := dist_pos.mpr (fun he => hp.2 (he ▸ hz))
  have hs : closedBall z (dist z p) ⊆ B := by
    rw [← closure_ball z hr.ne']
    apply closure_minimal _ (hc.union isOpen_ball.isClosed_compl)
    intro x hx
    by_cases he : x ∈ ball b δ
    · left
      by_contra hn
      exact (hm x ⟨ball_subset_closedBall he,fun h' => hn (interior_subset h')⟩).not_gt
        (by rw [dist_comm]; exact hx)
    · exact Or.inr he
  have hf : p ∈ frontier K :=
    ⟨subset_closure ((hs (mem_closedBall'.mpr le_rfl)).resolve_right (not_not.mpr hi)),hp.2⟩
  have hl : 𝓝[B] p ≤ 𝓝[K] p := by
    apply nhdsWithin_le_of_mem
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (isOpen_ball.mem_nhds hi)] with x hx hx'
    exact Or.resolve_right hx (not_not.mpr hx')
  refine ⟨hf,exists_admissible_radial_ray_of_ball_local_models B A z p _ hr
    (dist_eq_norm z p).symm hs ?_⟩
  rcases h p hf with ⟨n,f,d,ha,hn,hd,hf',hg⟩ |
    ⟨n,m,f,g,u,v,hn,hm',ho,hu,hv,hd,he,hg,ha⟩
  · exact Or.inl ⟨n,f,d,ha,hn,hd,hf',hg.filter_mono hl⟩
  · exact Or.inr ⟨n,m,f,g,u,v,hn,hm',ho,hu,hv,hd,he,hg.filter_mono hl,ha⟩

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Stability of a unique nearest point, even when perturbed minimizers
are nonunique and chosen discontinuously. -/
theorem nearest_limit {S : Set E} (hs : IsCompact S)
    (hu : ∀ x ∈ S, x ≠ b → dist c b < dist c x)
    {ι : Type*} {l : Filter ι} {u q : ι → E}
    (ht : Tendsto u l (𝓝 c)) (hq : ∀ i, q i ∈ S)
    (hm : ∀ i, dist (u i) (q i) ≤ dist (u i) b) :
    Tendsto q l (𝓝 b) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let T := S ∩ (ball b ε)ᶜ
  by_cases hT : T.Nonempty
  · obtain ⟨x,hx,hmx⟩ := (hs.inter_right isOpen_ball.isClosed_compl).exists_isMinOn
      hT (continuous_const.dist continuous_id).continuousOn (f := dist c)
    have hlt := hu x hx.1 (fun h => hx.2 (h.symm ▸ mem_ball_self he))
    filter_upwards [Metric.tendsto_nhds.mp ht ((dist c x - dist c b)/2)
      (by linarith)] with i hi
    by_contra hn
    have hh : dist c x ≤ dist c (q i) := hmx (show q i ∈ T from ⟨hq i,hn⟩)
    linarith [hm i,dist_triangle c (u i) (q i),dist_triangle (u i) c b,dist_comm c (u i)]
  · exact Eventually.of_forall fun i => by
      by_contra hn
      exact hT ⟨q i,hq i,hn⟩

/-- Isolated point of the frontier on an inscribed sphere. -/
def IsolatedTouch (K : Set E) (c b : E) : Prop :=
  b ∈ frontier K ∧ 0 < dist c b ∧ closedBall c (dist c b) ⊆ K ∧
    ∀ᶠ x in 𝓝 b, x ∈ frontier K → dist c x = dist c b → x = b

theorem IsolatedTouch.tilt (hb : IsolatedTouch K c b)
    (hc : IsClosed K) (h : ∀ x ∈ frontier K, HasLocalContactModel K A x) (v : E) :
    ∃ q : ℝ → E, Tendsto q (𝓝 0) (𝓝 b) ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), q t ∈ frontier K ∧
        ∃ a : ℝ, 0 < a ∧ A (q t) (a • (c + t • v - q t)) := by
  obtain ⟨hb,hr,hs,hi⟩ := hb
  obtain ⟨δ,hd,hδ⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hi
  let S := exteriorCap K b δ
  have hm : b ∈ S := ⟨mem_closedBall_self hd.le,hb.2⟩
  have hk : IsCompact S := (isCompact_closedBall b δ).inter_right isOpen_interior.isClosed_compl
  have hu (x) (hx : x ∈ S) (hne : x ≠ b) : dist c b < dist c x := by
    by_contra! hl
    have hxK := hs (mem_closedBall'.mpr hl)
    have he : dist c x = dist c b := hl.antisymm (by
      by_contra! he
      exact hx.2 (interior_maximal (ball_subset_closedBall.trans hs)
        isOpen_ball (mem_ball'.mpr he)))
    exact hne (hδ hx.1 ⟨subset_closure hxK,hx.2⟩ he)
  let u := fun t : ℝ => c + t • v
  have ht : Tendsto u (𝓝 0) (𝓝 c) := by
    simpa [u] using (show Continuous u by unfold u; fun_prop).tendsto 0
  choose q hq hmin using fun t => hk.exists_isMinOn ⟨b,hm⟩
    (f := dist (u t)) (continuous_const.dist continuous_id).continuousOn
  have hq' := nearest_limit hk hu ht hq (fun t => hmin t hm)
  refine ⟨q,hq',?_⟩
  filter_upwards [hq'.eventually (ball_mem_nhds b hd),
    ht.eventually (ball_mem_nhds c hr)] with t hx hz
  exact cap_normal hc h (interior_maximal (ball_subset_closedBall.trans hs)
    isOpen_ball hz) (hq t) hx (fun _ hy => hmin t hy)

end LeanSolid.RigidBody.Grasping
