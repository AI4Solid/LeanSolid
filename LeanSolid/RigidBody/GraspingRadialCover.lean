module

public import LeanSolid.RigidBody.GraspingRadialFlat
public import LeanSolid.RigidBody.GraspingPatch
public import LeanSolid.RigidBody.GraspingAnchor

/-! Direction selection at an isolated ball contact under a two-flat cover. -/
@[expose] public section
noncomputable section
namespace LeanSolid.RigidBody.Grasping

open LeanSolid.Math Filter Set Module Submodule
open scoped Topology

local notation "V" => Vector 3
local notation "W" => SpatialWrench
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "e" => EuclideanSpace.equiv (Fin 3) ℝ

variable {K : Set E} {A : E → E → Prop} {b c : E} {P Q : Submodule ℝ W}

def momentPairs (P : Submodule ℝ W) (o : V) : Set (W × V) :=
  (P : Set W) ×ˢ (LinearMap.range ((aboutPoint o).comp P.subtype) : Set V)

theorem momentPairs_closed (P : Submodule ℝ W) (o : V) :
    IsClosed (momentPairs P o) :=
  P.isClosed_of_finiteDimensional.prod (Submodule.isClosed_of_finiteDimensional _)

theorem IsolatedTouch.moment_cover (hb : IsolatedTouch K c b)
    (hc : IsClosed K) (h : ∀ x ∈ frontier K, HasLocalContactModel K A x)
    (ht : ∀ w ∈ contactRays K A, w ∈ P ∨ w ∈ Q)
    (m : V) (hm : e (c-b) ⬝ᵥ m = 0) :
    (spatialFinger 0 (e b) (e (c-b)),m) ∈ momentPairs P (e c) ∪ momentPairs Q (e c) := by
  obtain ⟨q,n,M,hq,hn,hM,he,ha⟩ := hb.moment hc h m
    (by rw [← neg_sub c b,map_neg,neg_dotProduct,hm,neg_zero])
  let F := fun z : E × E => spatialFinger 0 (e z.1) (e z.2)
  have hf : Continuous F := by
    change Continuous (fun z : E × E => (e z.2,continuousCrossProduct (e z.1-0) (e z.2)))
    fun_prop
  have hl := (((hf.tendsto (b,c-b)).comp (hq.prodMk_nhds hn)).prodMk_nhds hM).mono_left
    (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))
  apply ((momentPairs_closed P (e c)).union (momentPairs_closed Q (e c))).mem_of_tendsto hl
  filter_upwards [Eventually.filter_mono nhdsWithin_le_nhds ha,self_mem_nhdsWithin] with t ht' hne
  have aux (T : Submodule ℝ W) (hx : F (q t,n t) ∈ T) :
      (F (q t,n t),M t) ∈ momentPairs T (e c) := by
    refine ⟨hx,?_⟩
    change M t ∈ LinearMap.range ((aboutPoint (e c)).comp T.subtype)
    apply (Submodule.smul_mem_iff _ (show t ≠ 0 from hne)).mp
    refine ⟨⟨_,hx⟩,?_⟩
    rw [← he]
    change aboutPoint (e c) (F (q t,n t)) = _
    simp [F,aboutPoint_apply,spatialFinger,torque,map_sub]
  exact (ht (F (q t,n t)) ⟨q t,n t,ht'.1,ht'.2,rfl⟩).imp (aux P) (aux Q)

theorem pencil_split_mem (T : Submodule ℝ W) {z : W}
    (hz : z ∈ facePencil (e (c-b)))
    (hm : (spatialFinger 0 (e b) (e (c-b)),z.2) ∈ momentPairs T (e c)) :
    z ∈ radialSplit T (e c) := by
  let B := (aboutPoint (e c)).comp T.subtype
  let u : T := ⟨_,hm.1⟩
  have hk : u ∈ LinearMap.ker B := by
    change aboutPoint (e c) (spatialFinger 0 (e b) (e (c-b))) = 0
    simp only [aboutPoint_apply,spatialFinger,torque,sub_zero]
    rw [← LinearMap.sub_apply,← map_sub,← map_sub,← neg_sub c b,map_neg,map_neg,
      LinearMap.neg_apply,cross_self,neg_zero]
  have hl : ℝ ∙ (e (c-b)) ≤ (LinearMap.ker B).map ((LinearMap.fst ℝ V V).comp T.subtype) :=
    (span_singleton_le_iff_mem _ _).mpr ⟨u,hk,rfl⟩
  exact ⟨hl hz.1,hm.2⟩

theorem IsolatedTouch.pencil_cover (hb : IsolatedTouch K c b)
    (hc : IsClosed K) (h : ∀ x ∈ frontier K, HasLocalContactModel K A x)
    (ht : ∀ w ∈ contactRays K A, w ∈ P ∨ w ∈ Q) :
    facePencil (e (c-b)) ≤ radialSplit P (e c) ∨
    facePencil (e (c-b)) ≤ radialSplit Q (e c) := by
  have hu (z : W) (hz : z ∈ facePencil (e (c-b))) :
      z ∈ radialSplit P (e c) ∨ z ∈ radialSplit Q (e c) :=
    (hb.moment_cover hc h ht z.2 hz.2).imp (pencil_split_mem P hz) (pencil_split_mem Q hz)
  by_contra! hn
  obtain ⟨x,hx,hx'⟩ := Set.not_subset.mp hn.1
  obtain ⟨y,hy,hy'⟩ := Set.not_subset.mp hn.2
  rcases hu _ (Submodule.add_mem _ hx hy) with hp|hq
  · exact hx' ((radialSplit P (e c)).add_mem_iff_left ((hu y hy).resolve_right hy') |>.mp hp)
  · exact hy' ((radialSplit Q (e c)).add_mem_iff_right ((hu x hx).resolve_left hx') |>.mp hq)

theorem pencil_directions_plane {R : Submodule ℝ W} (hr : finrank ℝ R ≤ 5) :
    ∃ U : Submodule ℝ V, finrank ℝ U ≤ 2 ∧
      ∀ n : V, n ≠ 0 → facePencil n ≤ R → n ∈ U := by
  classical
  by_cases hh : ∃ n : V, n ≠ 0 ∧ facePencil n ≤ R
  · obtain ⟨n,hn,hl⟩ := hh
    by_cases hm : ∃ m : V, m ≠ 0 ∧ facePencil m ≤ R ∧ facePencil n ≠ facePencil m
    · obtain ⟨m,hne,hml,hd⟩ := hm
      have eq := Submodule.eq_of_le_of_finrank_le (sup_le hl hml)
        (by rw [facePencil_join hn hne hd]; exact hr)
      refine ⟨ℝ ∙ n ⊔ ℝ ∙ m,?_,?_⟩
      · have ha := Submodule.finrank_sup_add_finrank_inf_eq (ℝ ∙ n) (ℝ ∙ m)
        rw [finrank_span_singleton hn,finrank_span_singleton hne] at ha
        omega
      intro v _ hv
      have hv' : (v,0) ∈ R := hv ⟨mem_span_singleton_self _,zero_mem _⟩
      rw [← eq,facePencil,facePencil,prod_sup_prod] at hv'
      exact hv'.1
    refine ⟨ℝ ∙ n,by rw [finrank_span_singleton hn]; decide,?_⟩
    intro v hv hv'
    have eq : facePencil n = facePencil v := by_contra fun he => hm ⟨v,hv,hv',he⟩
    have hmem : (v,0) ∈ facePencil n := by
      rw [eq]
      exact ⟨mem_span_singleton_self _,zero_mem _⟩
    exact hmem.1
  exact ⟨⊥,by simp,fun n hn hl => (hh ⟨n,hn,hl⟩).elim⟩

theorem isolated_two_planes (hc : IsClosed K)
    (h : ∀ x ∈ frontier K, HasLocalContactModel K A x)
    (hp : finrank ℝ P ≤ 5) (hq : finrank ℝ Q ≤ 5)
    (ht : ∀ w ∈ contactRays K A, w ∈ P ∨ w ∈ Q) (c : E) :
    ∃ U D : Submodule ℝ V, finrank ℝ U ≤ 2 ∧ finrank ℝ D ≤ 2 ∧
      ∀ b, IsolatedTouch K c b → e (c-b) ∈ U ∨ e (c-b) ∈ D := by
  obtain ⟨U,hu,hu'⟩ := pencil_directions_plane ((radialSplit_rank P (e c)).trans hp)
  obtain ⟨D,hd,hd'⟩ := pencil_directions_plane ((radialSplit_rank Q (e c)).trans hq)
  refine ⟨U,D,hu,hd,?_⟩
  intro b hb
  have hn : e (c-b) ≠ 0 := by
    rw [map_ne_zero_iff _ (e).injective,sub_ne_zero]
    exact dist_pos.mp hb.2.1
  exact (hb.pencil_cover hc h ht).imp (hu' _ hn) (hd' _ hn)

theorem SevenAvailable.realize {S : Set W} (ha : SevenAvailable S)
    (hs : S ⊆ contactRays K A) :
    ∃ p n : Fin 7 → E, (∀ j, p j ∈ frontier K ∧ A (p j) (n j)) ∧
      IsFormClosure (fun j => spatialFinger 0 (e (p j)) (e (n j))) := by
  obtain ⟨w,hw,hclose⟩ := ha
  have hh (j : Fin 7) : ∃ p n : E, p ∈ frontier K ∧ (∃ a : ℝ, 0 < a ∧ A p (a • n)) ∧
      w j = spatialFinger 0 (e p) (e n) := hs (hw j)
  choose p n hfront hn he using hh
  choose a hpos had using hn
  refine ⟨p,fun j => a j • n j,fun j => ⟨hfront j,had j⟩,?_⟩
  intro x
  obtain ⟨u,hu,heq⟩ := hclose x
  refine ⟨fun j => u j / a j,fun j => div_pos (hu j) (hpos j),?_⟩
  rw [Fintype.linearCombination_apply] at heq ⊢
  rw [← heq]
  apply Finset.sum_congr rfl
  intro j _
  rw [he,map_smul,show spatialFinger 0 (e (p j)) (a j • e (n j)) =
    a j • spatialFinger 0 (e (p j)) (e (n j)) by
      simp [spatialFinger,torque,map_smul],smul_smul,div_mul_cancel₀ _ (hpos j).ne']

theorem seven_of_isolated_off_two_planes {S : Set W} (hc : IsClosed K)
    (h : ∀ x ∈ frontier K, HasLocalContactModel K A x)
    (hs : S ⊆ contactRays K A) (hd : contactRays K A ⊆ closure S)
    (hr : RegularContacts S) (hp : IsPositiveSpanning (fun x : S => x.val))
    (ho : ∀ U D : Submodule ℝ V, finrank ℝ U ≤ 2 → finrank ℝ D ≤ 2 →
      ∃ b, IsolatedTouch K c b ∧ e (c-b) ∉ U ∧ e (c-b) ∉ D) :
    ∃ p n : Fin 7 → E, (∀ j, p j ∈ frontier K ∧ A (p j) (n j)) ∧
      IsFormClosure (fun j => spatialFinger 0 (e (p j)) (e (n j))) := by
  have ha : SevenAvailable S := by
    by_contra hn
    obtain ⟨P,Q,hP,hQ,_,hu,_⟩ := hr.spans.fixed_cover
      (by simp [SpatialWrench,LeanSolid.Math.Vector,finrank_prod]) hp hn
    have hl : closure S ⊆ (P : Set W) ∪ (Q : Set W) :=
      closure_minimal (fun x hx => hu x hx)
        (P.isClosed_of_finiteDimensional.union Q.isClosed_of_finiteDimensional)
    obtain ⟨U,D,hu',hd',he⟩ := isolated_two_planes hc h hP.le hQ.le
      (fun _ hw => hl (hd hw)) c
    obtain ⟨b,hb,h₁,h₂⟩ := ho U D hu' hd'
    exact (he b hb).elim h₁ h₂
  exact ha.realize hs

end LeanSolid.RigidBody.Grasping
