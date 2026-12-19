module

public import LeanSolid.RigidBody.GraspingTriad
import Mathlib.Analysis.Normed.Group.Quotient

/-! Boundary values of the separating inequalities on the shared flat. -/
@[expose] public section
noncomputable section
namespace LeanSolid.RigidBody.Grasping

open LeanSolid.Math Filter Set Module Submodule
open scoped Topology

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [FiniteDimensional ℝ W] {ι : Type*} [Fintype ι] {w : ι → W} {S : Set W}
  {P : Submodule ℝ W}

def OppositeTest (S : Set W) (P : Submodule ℝ W) (k : W →L[ℝ] ℝ) : Prop :=
  ∀ f : W →L[ℝ] ℝ, (∀ x, x ∈ P ↔ f x = 0) →
    ∀ x ∈ S, ∀ y ∈ S, 0 < f x → f y < 0 → k ((-f y) • x + f x • y) ≤ 0

theorem OppositeTest.limit {k : W →L[ℝ] ℝ} (h : OppositeTest S P k)
    (hd : finrank ℝ W = 6) (hp : finrank ℝ P = 5)
    (hc : IsPositiveSpanning (fun x : S => x.val))
    {x : W} (hx : x ∈ P) (he : ¬ contactGerm S x ≤ P) : k x ≤ 0 := by
  obtain ⟨f,hf,ef⟩ := hyperplane_functional hd P hp
  obtain ⟨a,ha⟩ := ratio_support hc f k hf (h f ef)
  by_contra! hh
  have ht : a * f x < k x := by rwa [(ef _).mp hx,mul_zero]
  apply he
  apply contactGerm_le
  filter_upwards [((continuous_const.mul f.continuous).continuousAt.eventually_lt
    k.continuous.continuousAt ht)] with y hy hys
  exact (ef y).mpr (by_contra fun hne => hy.not_ge (ha y hys hne))

def TestCone (S : Set W) (P : Submodule ℝ W) : Set W :=
  {x | ∀ k : W →L[ℝ] ℝ, OppositeTest S P k → 0 ≤ k x}

theorem neg_mem_testCone_of_escape (hd : finrank ℝ W = 6) (hp : finrank ℝ P = 5)
    (hc : IsPositiveSpanning (fun x : S => x.val))
    {x : W} (hx : x ∈ P) (he : ¬ contactGerm S (-x) ≤ P) : x ∈ TestCone S P := by
  intro k hk
  have hh := hk.limit hd hp hc (neg_mem hx) he
  rwa [map_neg,neg_nonpos] at hh

omit [FiniteDimensional ℝ W] in
theorem opposite_sum_mem_testCone {f : W →L[ℝ] ℝ} (hf : ∀ x, x ∈ P ↔ f x = 0)
    {x y : W} (hx : x ∈ S) (hy : y ∈ S) (ha : 0 < f x) (hb : f y < 0) :
    -((-f y) • x + f x • y) ∈ TestCone S P := by
  intro k hk
  rw [map_neg,neg_nonneg]
  exact hk f hf x hx y hy ha hb

theorem testCone_not_line (hd : finrank ℝ W = 6) (hp : finrank ℝ P = 5)
    (hc : IsPositiveSpanning (fun x : S => x.val))
    (hr : ∀ x ∈ S, 3 ≤ finrank ℝ (contactGerm S x))
    (z : W) (hz : z ≠ 0) :
    ∃ q ∈ TestCone S P, q ∉ ℝ ∙ z := by
  classical
  obtain ⟨f,hf,ef⟩ := hyperplane_functional hd P hp
  have pos (k : W →L[ℝ] ℝ) (hk : k ≠ 0) : ∃ x ∈ S, 0 < k x := by
    by_contra! hh
    exact (not_positiveSpanning_iff_separator (fun x : S => x.val)).mpr
      ⟨k,hk,fun i => hh _ i.property⟩ hc
  obtain ⟨x,hx,hpx⟩ := pos f hf
  obtain ⟨y,hy,hny⟩ := pos (-f) (neg_ne_zero.mpr hf)
  have hneg : f y < 0 := neg_pos.mp hny
  have yn : y ≠ 0 := by intro he; rw [he,map_zero] at hneg; exact hneg.false
  by_contra! hh
  let T := (ℝ ∙ z ⊔ ℝ ∙ y : Submodule ℝ W)
  have ht : contactGerm S x ≤ T := by
    apply contactGerm_le
    filter_upwards [(f.continuous.tendsto x).eventually (lt_mem_nhds hpx)] with v hv hs
    have hm := hh _ (opposite_sum_mem_testCone ef hs hy hv hneg)
    have hl : ℝ ∙ z ≤ T := le_sup_left
    have hu := T.smul_mem (f v) (mem_sup_right (mem_span_singleton_self y) : y ∈ T)
    exact (Submodule.smul_mem_iff _ (neg_ne_zero.mpr hneg.ne)).mp
      ((T.add_mem_iff_left hu).mp (neg_mem_iff.mp (hl hm)))
  have hle := (hr x hx).trans (Submodule.finrank_mono ht)
  have ha := Submodule.finrank_sup_add_finrank_inf_eq (ℝ ∙ z) (ℝ ∙ y)
  rw [finrank_span_singleton hz,finrank_span_singleton yn] at ha
  unfold T at hle
  omega

theorem testCone_mem (hd : finrank ℝ W = 6) (hp : finrank ℝ P = 5)
    {x : W} (hx : x ∈ TestCone S P) : x ∈ P := by
  obtain ⟨f,_,hf⟩ := hyperplane_functional hd P hp
  have hk (k : W →L[ℝ] ℝ) (h : ∀ y ∈ P, k y = 0) : OppositeTest S P k := by
    intro g hg y _ z _ _ _
    exact (h _ ((hg _).mpr (by rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]; ring))).le
  exact (hf _).mpr (le_antisymm
    (neg_nonneg.mp (hx (-f) (hk _ (fun y hy => by change -f y = 0; rw [(hf _).mp hy,neg_zero]))))
    (hx f (hk _ (fun y => (hf _).mp))))

theorem testCone_shared {Q : Submodule ℝ W} (hd : finrank ℝ W = 6) (hp : finrank ℝ P = 5)
    (hq : finrank ℝ (Q) = 5)
    (h : ∀ x ∈ S, x ∈ P ∨ x ∈ Q) {x : W} (hx : x ∈ TestCone S P) :
    x ∈ P ⊓ Q := by
  obtain ⟨f,_,hf⟩ := hyperplane_functional hd _ hq
  have hk (k : W →L[ℝ] ℝ) (hl : ∀ y ∈ Q, k y = 0) : OppositeTest S P k := by
    intro g hg y hy z hz ha hb
    exact (hl _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ ((h _ hy).resolve_left (mt (hg _).mp ha.ne')))
      (Submodule.smul_mem _ _ ((h _ hz).resolve_left (mt (hg _).mp hb.ne))))).le
  exact ⟨testCone_mem hd hp hx,(hf _).mpr (le_antisymm
    (neg_nonneg.mp (hx (-f) (hk _ (fun y hy => by change -f y = 0; rw [(hf _).mp hy,neg_zero]))))
    (hx f (hk _ (fun y => (hf _).mp))))⟩

omit [FiniteDimensional ℝ W] in
theorem stable_projection {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (π : W →L[ℝ] Y) (hw₀ : ∀ i, w i ∈ S)
    {O : Set (ι → W)} (ho : IsOpen O) (hc : w ∈ O) :
    ∃ u : ι → W, (∀ i, u i ∈ S) ∧ u ∈ O ∧ StableSpans S u ∧
      ∀ (i : ι) (s : Set ι), i ∉ s → LinearIndepOn ℝ (π ∘ u) s →
        π (u i) ∈ span ℝ ((π ∘ u) '' s) →
          ∀ᶠ x in 𝓝 (u i), x ∈ S → π x ∈ span ℝ ((π ∘ u) '' s) := by
  classical
  let good := {u : ι → W | (∀ i, u i ∈ S) ∧ u ∈ O}
  let bases := fun u : ι → W => {s : Set ι | LinearIndepOn ℝ (π ∘ u) s}
  have hfin : (bases '' good).Finite := Set.toFinite _
  obtain ⟨w,⟨hw,hclose⟩,hmax⟩ := hfin.exists_maximalFor' bases good ⟨w,hw₀,hc⟩
  have he (w : ι → W) : ∀ᶠ u in 𝓝 w, bases w ⊆ bases u := by
    have h (s : Set ι) : ∀ᶠ u in 𝓝 w, s ∈ bases w → s ∈ bases u := by
      by_cases hs : s ∈ bases w
      · have ht : Continuous (fun u : ι → W => fun i : s => π (u i.val)) :=
          continuous_pi fun i => π.continuous.comp (continuous_apply _)
        have hl : LinearIndependent ℝ (fun i : s => π (w i.val)) := hs
        filter_upwards [(ht.tendsto w).eventually hl.eventually] with u hu
        exact fun _ => hu
      · exact Eventually.of_forall fun _ h => (hs h).elim
    exact (eventually_all.mpr h).mono fun _ h _ => h _
  obtain ⟨O',ho',hop,hm⟩ := mem_nhds_iff.mp ((he w).and (ho.mem_nhds hclose))
  obtain ⟨v,hv,hv',hst⟩ := exists_stable_in_open hw hop hm
  obtain ⟨hle,hvo⟩ := ho' hv'
  have hmax' (u) (hu : u ∈ good) (hl : bases v ⊆ bases u) : bases u ⊆ bases v :=
    (hmax hu (hle.trans hl)).trans hle
  refine ⟨v,hv,hvo,hst,?_⟩
  intro i s hi hs hm
  let U := fun x => Function.update v i x
  have hu : Continuous U := by
    apply continuous_pi
    intro j
    by_cases hj : j = i
    · subst j; simp [U]; exact continuous_id
    · simp [U,Function.update_of_ne hj]; exact continuous_const
  have ht : Tendsto U (𝓝 (v i)) (𝓝 v) := by simpa [U] using hu.tendsto (v i)
  filter_upwards [ht.eventually (he v),ht.eventually (ho.mem_nhds hvo)]
    with x hx hg
  intro ha
  have hgood : U x ∈ good := by
    refine ⟨fun j => ?_,hg⟩
    by_cases hj : j = i
    · simpa [U,hj] using ha
    · simpa [U,Function.update_of_ne hj] using hv j
  have eq : (π ∘ U x) '' s = (π ∘ v) '' s :=
    Set.EqOn.image_eq fun j hj => congrArg π (Function.update_of_ne (ne_of_mem_of_not_mem hj hi) _ _)
  by_contra hn
  have hli : insert i s ∈ bases (U x) := by
    apply (linearIndepOn_insert hi).mpr
    refine ⟨hx hs,?_⟩
    rw [eq]
    simpa [U,Function.comp_def] using hn
  exact ((linearIndepOn_insert hi).mp (hmax' _ hgood hx hli)).2 hm


theorem stable_mod_plane (hw : ∀ i, w i ∈ S) {O : Set (ι → W)}
    (ho : IsOpen O) (hc : w ∈ O) (A : Submodule ℝ W) (hr : finrank ℝ A = 2) :
    ∃ u : ι → W, (∀ i, u i ∈ S) ∧ u ∈ O ∧ StableSpans S u ∧
      ∀ i j, i ≠ j → 4 ≤ finrank ℝ (contactGerm S (u i)) →
        4 ≤ finrank ℝ (contactGerm S (u j)) → u i ∉ A ⊔ ℝ ∙ u j := by
  let : IsClosed (A : Set W) := A.isClosed_of_finiteDimensional
  let π := A.mkQ.toContinuousLinearMap
  obtain ⟨u,hu,hm,hs,h⟩ := stable_projection (Y := W ⧸ A) π hw ho hc
  refine ⟨u,hu,hm,hs,?_⟩
  intro i j hij hi hj
  have ker (x : W) : π x = 0 ↔ x ∈ A := Submodule.Quotient.mk_eq_zero A
  have hn : π (u j) ≠ 0 := by
    intro he
    have le : contactGerm S (u j) ≤ A := by
      apply contactGerm_le
      filter_upwards [h j ∅ (by simp) (linearIndepOn_empty _ _) (by simpa using he)] with x hx hxs
      exact (ker x).mp (by simpa using hx hxs)
    have := Submodule.finrank_mono le
    omega
  have eq (x : W) : x ∈ A ⊔ ℝ ∙ u j ↔ π x ∈ ℝ ∙ π (u j) := by
    constructor
    · intro hx
      obtain ⟨v,hv,y,hy,rfl⟩ := Submodule.mem_sup.mp hx
      obtain ⟨a,rfl⟩ := mem_span_singleton.mp hy
      rw [map_add,(ker _).mpr hv,zero_add,map_smul]
      exact Submodule.smul_mem _ _ (mem_span_singleton_self _)
    intro he
    obtain ⟨a,ha⟩ := mem_span_singleton.mp he
    exact Submodule.mem_sup.mpr ⟨x-a • u j,(ker _).mp (by rw [map_sub,map_smul,ha,sub_self]),
      _,Submodule.smul_mem _ a (mem_span_singleton_self _),sub_add_cancel _ _⟩
  intro hm'
  have le : contactGerm S (u i) ≤ A ⊔ ℝ ∙ u j := by
    apply contactGerm_le
    filter_upwards [h i {j} (by simpa using hij) (by rw [linearIndepOn_singleton_iff]; exact hn)
      (by simpa using (eq _).mp hm')] with x hx hxs
    exact (eq _).mpr (by simpa using hx hxs)
  have hle := hi.trans (Submodule.finrank_mono le)
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq A (ℝ ∙ u j)
  have hne : u j ≠ 0 := fun he => hn (by rw [he,map_zero])
  rw [hr,finrank_span_singleton hne] at hdim
  omega

end LeanSolid.RigidBody.Grasping
