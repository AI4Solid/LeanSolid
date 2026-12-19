module

public import LeanSolid.RigidBody.GraspingChoose
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Local spans outside an anchor hyperplane contain the common diameter. -/
@[expose] public section
noncomputable section
namespace LeanSolid.RigidBody.Grasping

open LeanSolid.Math Filter Set Module Submodule
open scoped Topology

local notation "V" => Vector 3
local notation "W" => SpatialWrench



variable {ι : Type*} {S : Set W} {P : Submodule ℝ W} {t : Finset ι}
  {w : ι → W} {x q r : W}




variable [Fintype ι]


theorem pair_rank_two {a b : W} (ha : a ≠ 0) (hb : b ∉ ℝ ∙ a) :
    finrank ℝ (ℝ ∙ a ⊔ ℝ ∙ b : Submodule ℝ W) = 2 := by
  have bn : b ≠ 0 := by rintro rfl; exact hb (zero_mem _)
  have hh := finrank_sup_add_finrank_inf_eq (ℝ ∙ a) (ℝ ∙ b)
  have lt : ℝ ∙ a < (ℝ ∙ a ⊔ ℝ ∙ b : Submodule ℝ W) :=
    lt_of_le_not_ge le_sup_left (fun e => hb (e (mem_sup_right (mem_span_singleton_self b))))
  have ll := Submodule.finrank_lt_finrank_of_lt lt
  rw [finrank_span_singleton ha,finrank_span_singleton bn] at hh
  rw [finrank_span_singleton ha] at ll
  omega

theorem LocalSpans.outside_germ (hd : finrank ℝ W = 6) (h : LocalSpans S (contactGerm S))
    (hc : IsPositiveSpanning (fun y : S => y.val)) (hp : finrank ℝ P = 5) (hx : x ≠ 0)
    (plane : ∀ a ∈ TestCone S P, ∀ b ∈ TestCone S P,
      finrank ℝ (ℝ ∙ a ⊔ ℝ ∙ b : Submodule ℝ W) = 2 → x ∈ ℝ ∙ a ⊔ ℝ ∙ b)
    {y : W} (hy : y ∈ S) (out : y ∉ P) :
    x ∈ contactGerm S y ∧ finrank ℝ (contactGerm S y) = 3 := by
  obtain ⟨a,ha,ax⟩ := testCone_not_line hd hp hc h.rank x hx
  have an : a ≠ 0 := by rintro rfl; exact ax (zero_mem _)
  have xa : x ∉ ℝ ∙ a := by
    intro he
    have eq := Submodule.eq_of_le_of_finrank_le ((span_singleton_le_iff_mem _ _).mpr he)
      (by rw [finrank_span_singleton hx,finrank_span_singleton an])
    exact ax (eq.symm ▸ mem_span_singleton_self a)
  let A := (ℝ ∙ a ⊔ ℝ ∙ x : Submodule ℝ W)
  have all (b) (hb : b ∈ TestCone S P) : b ∈ A := by
    by_contra bad
    have ba : b ∉ ℝ ∙ a := fun he => bad (mem_sup_left he)
    exact reverse_avoid xa bad (plane _ ha _ hb (pair_rank_two an ba))
  obtain ⟨f,hf,ef,fy⟩ : ∃ f : W →L[ℝ] ℝ, f ≠ 0 ∧ (∀ z, z ∈ P ↔ f z = 0) ∧ 0 < f y := by
    obtain ⟨f,hf,ef⟩ := hyperplane_functional hd P hp
    rcases lt_or_gt_of_ne (mt (ef _).mpr out) with neg|pos
    · exact ⟨-f,neg_ne_zero.mpr hf,fun z => by simp [ef],neg_pos.mpr neg⟩
    exact ⟨f,hf,ef,pos⟩
  obtain ⟨z,hz,fz⟩ : ∃ z ∈ S, f z < 0 := by
    by_contra! bad
    exact (not_positiveSpanning_iff_separator (fun y : S => y.val)).mpr
      ⟨-f,neg_ne_zero.mpr hf,fun i => neg_nonpos.mpr (bad _ i.property)⟩ hc
  let B := (A ⊔ ℝ ∙ z : Submodule ℝ W)
  have le : contactGerm S y ≤ B := by
    apply contactGerm_le
    filter_upwards [(f.continuous.tendsto y).eventually (lt_mem_nhds fy)] with v hv sv
    have hm := all _ (opposite_sum_mem_testCone ef sv hz hv fz)
    have hl : A ≤ B := le_sup_left
    have hu := B.smul_mem (f v) (mem_sup_right (mem_span_singleton_self z) : z ∈ B)
    exact (Submodule.smul_mem_iff _ (neg_ne_zero.mpr fz.ne)).mp
      ((B.add_mem_iff_left hu).mp (neg_mem_iff.mp (hl hm)))
  have zn : z ≠ 0 := by intro e; rw [e,map_zero] at fz; exact fz.false
  have hh := finrank_sup_add_finrank_inf_eq A (ℝ ∙ z)
  rw [show finrank ℝ A = 2 from pair_rank_two an xa,finrank_span_singleton zn] at hh
  have hi := h.rank y hy
  have eq : contactGerm S y = B := Submodule.eq_of_le_of_finrank_le le (by unfold B; omega)
  rw [eq] at hi ⊢
  exact ⟨mem_sup_left (mem_sup_right (mem_span_singleton_self x)),by unfold B at *; omega⟩

theorem LocalSpans.diameter_dichotomy (hd : finrank ℝ W = 6)
    (h : LocalSpans S (contactGerm S)) (hc : IsPositiveSpanning (fun y : S => y.val))
    (hn : ¬ SevenAvailable S) (hx : x ≠ 0) (xs : x ∈ S) (ns : -x ∈ S)
    (mx : RayAccess S x) (mn : RayAccess S (-x)) {y : W} (hy : y ∈ S) :
    (y ∈ contactGerm S x ∧ finrank ℝ (contactGerm S x) = 4) ∨
    (x ∈ contactGerm S y ∧ finrank ℝ (contactGerm S y) = 3) := by
  classical
  have cx := mx.changes hx
  have cn := mn.changes (neg_ne_zero.mpr hx)
  obtain ⟨T,rt,all⟩ := h.both_confined hd hc hn
  obtain ⟨ex,en⟩ := all x hx xs ns cx cn
  obtain ⟨a,ha⟩ := exists_finite_formClosure _ hc
  obtain ⟨u,hu,hg,hs⟩ := exists_stable_grasp (S := S) (fun i => i.val.property) ha
  obtain ⟨s,d,t,hsp,hdf,hts,htd,hp,hq,he,ht,hl⟩ :=
    h.anchors hd hu hs hg (no_small_closure hd hn hu)
  have hr : finrank ℝ (wrenchFlat u s ⊓ wrenchFlat u d : Submodule ℝ W) = 4 := by rwa [he]
  have card := le_antisymm (shared_card hsp hts htd hp hr) (ht.ge.trans (rank_le_card u t))
  have eq : T = wrenchFlat u t := by
    apply Submodule.eq_of_le_of_finrank_le _ (by rw [ht,rt])
    by_contra bad
    obtain ⟨k,hk,neg⟩ := h.anchor_separator hd hc hn hu hs hsp hdf hts htd hp hq he ht
      _ ⟨xs,by rwa [ex]⟩ hx cx
    have nk := neg _ ⟨ns,by rwa [en]⟩
    rw [map_neg,neg_nonpos] at nk
    exact hk.not_ge nk
  have cover := h.cover_of_circuits hd hn hu hs hsp hdf hts htd card.ge hp hq hr
  have left (s d : Finset _) (cs : CircuitSupport u s) (ts : t ⊆ s)
      (ps : finrank ℝ (wrenchFlat u s) = 5) (pd : finrank ℝ (wrenchFlat u d) = 5)
      (ed : wrenchFlat u s ⊓ wrenchFlat u d = wrenchFlat u t)
      (cov : ∀ v ∈ S, v ∈ wrenchFlat u s ∨ v ∈ wrenchFlat u d)
      (out : y ∉ wrenchFlat u s) : x ∈ contactGerm S y ∧ finrank ℝ (contactGerm S y) = 3 := by
    apply h.outside_germ hd hc ps hx _ hy out
    intro q cq r cr dim
    have mem (v) (cv : v ∈ TestCone S (wrenchFlat u s)) : v ∈ wrenchFlat u t :=
      ed ▸ testCone_shared hd ps pd cov cv
    exact h.opposite_in_plane hd hu hs hn cs ts card ps ht hl dim
      (sup_le ((span_singleton_le_iff_mem _ _).mpr (mem q cq))
        ((span_singleton_le_iff_mem _ _).mpr (mem r cr)))
      xs (ex.trans eq) mx mn ns (en.trans eq) cq cr
  by_cases a : y ∈ wrenchFlat u s
  · by_cases b : y ∈ wrenchFlat u d
    · left
      rw [ex,rt,eq,← he]
      exact ⟨⟨a,b⟩,rfl⟩
    exact Or.inr (left d s hdf htd hq hp (by rwa [inf_comm]) (fun v hv => (cover v hv).symm) b)
  exact Or.inr (left s d hsp hts hp hq he cover a)

local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "e" => EuclideanSpace.equiv (Fin 3) ℝ

variable {K : Set E} {A : E → E → Prop} {c : E}

/-- One isolated endpoint, an admissible opposite load and one further isolated
contact off the diameter suffice under the symmetric-rate hypotheses. -/
theorem seven_of_dense_diameter (hc : IsClosed K)
    (h : ∀ x ∈ frontier K, HasLocalContactModel K A x)
    (rates : DenseRates (contactRays K A))
    (hp : IsPositiveSpanning (fun x : contactRays K A => x.val))
    {b d : E} (hb : IsolatedTouch K c b) (hd : IsolatedTouch K c d)
    (mx : RayAccess (contactRays K A) (ballRay c b))
    (mn : RayAccess (contactRays K A) (-ballRay c b))
    (opp : -ballRay c b ∈ contactRays K A) (off : e (c-d) ∉ ℝ ∙ e (c-b)) :
    ∃ q n : Fin 7 → E, (∀ j, q j ∈ frontier K ∧ A (q j) (n j)) ∧
      IsFormClosure (fun j => spatialFinger 0 (e (q j)) (e (n j))) := by
  apply SevenAvailable.realize (S := contactRays K A) _ (Subset.refl _)
  by_contra hn
  have nz (p) (ht : IsolatedTouch K c p) : e (c-p) ≠ 0 := by
    rw [map_ne_zero_iff _ (e).injective,sub_ne_zero]
    exact dist_pos.mp ht.2.1
  have dim : finrank ℝ W = 6 := by simp [SpatialWrench,LeanSolid.Math.Vector,finrank_prod]
  have bx : ballRay c b ≠ 0 := fun eq => nz _ hb (congrArg Prod.fst eq)
  rcases rates.spans.diameter_dichotomy dim hp hn bx (hb.ray h) opp mx mn (hd.ray h) with ⟨mem,rank⟩|⟨mem,rank⟩
  · have conf := locallyConfined_of_germ_le (b:=b) (c:=c) (K:=K) (A:=A) le_rfl
    change ballRay c d ∈ contactGerm (contactRays K A) (ballRay c b) at mem
    rw [ballRay_center c d] at mem
    exact off (rates.radial_unique (nz _ hb) rank.le (hb.pencil_le_split hc h conf) mem)
  have conf := locallyConfined_of_germ_le (b:=d) (c:=c) (K:=K) (A:=A) le_rfl
  change ballRay c b ∈ contactGerm (contactRays K A) (ballRay c d) at mem
  rw [ballRay_center c b] at mem
  have le := rates.radial_unique (nz _ hd) (rank.le.trans (by decide))
    (hd.pencil_le_split hc h conf) mem
  have eq := Submodule.eq_of_le_of_finrank_le ((span_singleton_le_iff_mem _ _).mpr le)
    (by rw [finrank_span_singleton (nz _ hb),finrank_span_singleton (nz _ hd)])
  exact off (eq.symm ▸ mem_span_singleton_self _)


theorem seven_of_isolated_diameter (hc : IsClosed K)
    (h : ∀ x ∈ frontier K, HasLocalContactModel K A x)
    (hs : ∀ x ∈ contactRays K A, SymmetricRay (contactRays K A) x)
    (hp : IsPositiveSpanning (fun x : contactRays K A => x.val))
    {b d : E} (hb : IsolatedTouch K c b) (hd : IsolatedTouch K c d)
    (opp : -ballRay c b ∈ contactRays K A) (off : e (c-d) ∉ ℝ ∙ e (c-b)) :
    ∃ q n : Fin 7 → E, (∀ j, q j ∈ frontier K ∧ A (q j) (n j)) ∧
      IsFormClosure (fun j => spatialFinger 0 (e (q j)) (e (n j))) :=
  seven_of_dense_diameter hc h (denseRates_of_all hs) hp hb hd
    (Or.inl (hs _ (hb.ray h))) (Or.inl (hs _ opp)) opp off

end LeanSolid.RigidBody.Grasping
