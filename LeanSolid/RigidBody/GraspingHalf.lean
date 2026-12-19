module

public import LeanSolid.RigidBody.GraspingTwoDiameters
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear

/-! A supporting half-space for all loads outside the shared four-space. -/
@[expose] public section
noncomputable section
namespace LeanSolid.RigidBody.Grasping

open LeanSolid.Math Filter Set Module Submodule
open scoped Topology

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [FiniteDimensional ℝ W] {ι : Type*} [Fintype ι] {w : ι → W} {S : Set W}
  {L : W → Submodule ℝ W}

theorem hyperplane_functional (hd : finrank ℝ W = 6)
    (P : Submodule ℝ W) (hp : finrank ℝ P = 5) :
    ∃ f : W →L[ℝ] ℝ, f ≠ 0 ∧ ∀ x, x ∈ P ↔ f x = 0 := by
  obtain ⟨f,hf,hker⟩ := P.exists_dual_map_eq_bot_of_lt_top
    (lt_top_of_finrank_lt_finrank (by omega)) inferInstance
  have hle : P ≤ LinearMap.ker f := by
    intro y hy
    rw [LinearMap.mem_ker,← Submodule.mem_bot ℝ,← hker]
    exact ⟨y,hy,rfl⟩
  have hlt : LinearMap.ker f < ⊤ := lt_top_iff_ne_top.mpr
    (fun he => hf (LinearMap.ker_eq_top.mp he))
  have hr := Submodule.finrank_lt_finrank_of_lt hlt
  rw [finrank_top,hd] at hr
  have eq := Submodule.eq_of_le_of_finrank_le hle (by omega)
  exact ⟨f.toContinuousLinearMap,fun he => hf (LinearMap.ext fun x => DFunLike.congr_fun he x),
    fun x => by rw [eq,LinearMap.mem_ker]; rfl⟩

theorem ratio_support (hc : IsPositiveSpanning (fun x : S => x.val))
    (f g : W →L[ℝ] ℝ) (hf : f ≠ 0)
    (h : ∀ x ∈ S, ∀ y ∈ S, 0 < f x → f y < 0 → g ((-f y) • x + f x • y) ≤ 0) :
    ∃ r : ℝ, ∀ x ∈ S, f x ≠ 0 → g x ≤ r * f x := by
  have pos (k : W →L[ℝ] ℝ) (hk : k ≠ 0) : ∃ x ∈ S, 0 < k x := by
    by_contra! hh
    exact (not_positiveSpanning_iff_separator (fun x : S => x.val)).mpr ⟨k,hk,fun i => hh i i.property⟩ hc
  obtain ⟨x,hx,hpx⟩ := pos f hf
  obtain ⟨y,hy,hny⟩ := pos (-f) (neg_ne_zero.mpr hf)
  change 0 < -f y at hny
  let A := {r : ℝ | ∃ z ∈ S, 0 < f z ∧ g z / f z = r}
  have ha : A.Nonempty := ⟨_,x,hx,hpx,rfl⟩
  have ub (u : W) (hu : u ∈ S) (hn : f u < 0) : g u / f u ∈ upperBounds A := by
    rintro _ ⟨z,hz,hp,rfl⟩
    have hh := h z hz u hu hp hn
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at hh
    rw [le_div_iff_of_neg hn,div_mul_eq_mul_div,le_div_iff₀ hp]
    nlinarith
  have hb : BddAbove A := ⟨_,ub y hy (neg_pos.mp hny)⟩
  refine ⟨sSup A,fun z hz he => ?_⟩
  rcases lt_or_gt_of_ne he with hneg|hpos
  · exact (le_div_iff_of_neg hneg).mp (csSup_le ha (ub z hz hneg))
  exact (div_le_iff₀ hpos).mp (le_csSup hb (show g z / f z ∈ A from ⟨z,hz,hpos,rfl⟩))

theorem LocalSpans.adjust (hd : finrank ℝ W = 6) (h : LocalSpans S L)
    (hw : ∀ i, w i ∈ S) (hs : StableSpans S w) (hn : ¬ SevenAvailable S)
    (hc : IsPositiveSpanning (fun x : S => x.val))
    {s d t : Finset ι} (hsp : CircuitSupport w s) (hdf : CircuitSupport w d)
    (hts : t ⊆ s) (htd : t ⊆ d) (ht4 : 4 ≤ t.card)
    (hp : finrank ℝ (wrenchFlat w s) = 5) (hq : finrank ℝ (wrenchFlat w d) = 5)
    (hr : finrank ℝ (wrenchFlat w s ⊓ wrenchFlat w d : Submodule ℝ W) = 4)
    (g : W →L[ℝ] ℝ) (hg : ∀ i ∈ t, 0 < g (w i)) :
    ∃ k : W →L[ℝ] ℝ, (∀ x ∈ wrenchFlat w s ⊓ wrenchFlat w d, k x = g x) ∧
      ∀ x ∈ S, x ∉ wrenchFlat w s ⊓ wrenchFlat w d → k x ≤ 0 := by
  obtain ⟨f,hf,ef⟩ := hyperplane_functional hd _ hp
  obtain ⟨l,hl,el⟩ := hyperplane_functional hd _ hq
  have hr' : finrank ℝ (wrenchFlat w d ⊓ wrenchFlat w s : Submodule ℝ W) = 4 := by rwa [inf_comm]
  obtain ⟨a,ha⟩ := ratio_support hc f g hf (fun _ hx _ hy =>
    h.residual_sign hd hw hs hn hsp hdf hts htd ht4 hp hr f g ef
      (fun i hi hm => hg i (hsp.shared_only hts ht4 hp (wrenchFlat_mono w htd) hr hi hm)) hx hy)
  obtain ⟨b,hb⟩ := ratio_support hc l g hl (fun _ hx _ hy =>
    h.residual_sign hd hw hs hn hdf hsp htd hts ht4 hq hr' l g el
      (fun i hi hm => hg i (hdf.shared_only htd ht4 hq (wrenchFlat_mono w hts) hr' hi hm)) hx hy)
  refine ⟨g - a • f - b • l,?_,?_⟩
  · intro x hx
    change g x - a * f x - b * l x = g x
    rw [(ef x).mp hx.1,(el x).mp hx.2]
    ring
  intro x hx he
  change g x - a * f x - b * l x ≤ 0
  rcases h.cover_of_circuits hd hn hw hs hsp hdf hts htd ht4 hp hq hr x hx with h₁|h₂
  · rw [(ef x).mp h₁,mul_zero,sub_zero]
    exact sub_nonpos.mpr (hb x hx fun e => he ⟨h₁,(el x).mpr e⟩)
  rw [(el x).mp h₂,mul_zero,sub_zero]
  exact sub_nonpos.mpr (ha x hx fun e => he ⟨(ef x).mpr e,h₂⟩)

def Escapes (S : Set W) (T : Submodule ℝ W) : Set W :=
  {x ∈ S | ¬ contactGerm S x ≤ T}

def ChangesRay (S : Set W) (x : W) : Prop :=
  ∃ (z : ℝ → W) (v : W), HasDerivAt z v 0 ∧ z 0 = x ∧
    (∀ᶠ u in 𝓝 (0 : ℝ), z u ∈ S) ∧ v ∉ ℝ ∙ x

theorem motion_strict {P Q : Submodule ℝ W} (hp : IsClosed (P : Set W))
    (cover : ∀ x ∈ S, x ∈ P ∨ x ∈ Q) (f : W →L[ℝ] ℝ)
    (hf : ∀ x, x ∈ P ↔ f x = 0)
    {x : W} (hx : x ∈ S) (he : x ∉ P) (hm : ChangesRay S x)
    (g : W →L[ℝ] ℝ)
    (hs : ∀ᶠ l in 𝓝 g, ∃ k : W →L[ℝ] ℝ,
      (∀ y ∈ P ⊓ Q, k y = l y) ∧ ∀ y ∈ Escapes S (P ⊓ Q), k y ≤ 0) :
    ∃ k : W →L[ℝ] ℝ, k x < 0 ∧ ∀ y ∈ Escapes S (P ⊓ Q), k y ≤ 0 := by
  by_contra! hn
  obtain ⟨z,v,hz,h0,hm,hv⟩ := hm
  let R : W →L[ℝ] W := f x • ContinuousLinearMap.id ℝ W - f.smulRight x
  have hf' : f x ≠ 0 := mt (hf x).mpr he
  have hq := (cover x hx).resolve_left he
  have ht : Tendsto z (𝓝 0) (𝓝 x) := h0 ▸ hz.continuousAt.tendsto
  have hu : ∀ᶠ t in 𝓝 (0 : ℝ), z t ∉ P := ht.eventually (hp.isOpen_compl.mem_nhds he)
  have hesc (y : W) (hy : y ∈ S) (hey : y ∉ P) : y ∈ Escapes S (P ⊓ Q) :=
    ⟨hy,fun h => hey (h (mem_contactGerm S y hy)).1⟩
  let D := f x • R
  have hd : D v = 0 := by
    apply zero_velocity_of_open_max (D.hasFDerivAt.comp_hasDerivAt 0 hz) g
    filter_upwards [hs] with l hl
    obtain ⟨k,hk,hle⟩ := hl
    have hkx : k x = 0 := by
      refine le_antisymm (hle _ (hesc x hx he)) (le_of_not_gt fun hlt => ?_)
      obtain ⟨y,hy,hy'⟩ := hn k hlt
      exact hy'.not_ge (hle y hy)
    filter_upwards [hm,hu] with t ht' ht''
    have hi : D (z t) ∈ P ⊓ Q := by
      change f x • (f x • z t - f (z t) • x) ∈ P ⊓ Q
      apply Submodule.smul_mem
      constructor
      · apply (hf _).mpr
        rw [map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
        ring
      exact Q.sub_mem (Q.smul_mem _ ((cover _ ht').resolve_left ht'')) (Q.smul_mem _ hq)
    change l (D (z t)) ≤ l (D (z 0))
    rw [← hk _ hi,h0]
    change k (f x • (f x • z t - f (z t) • x)) ≤ l (f x • (f x • x - f x • x))
    simp only [sub_self,smul_zero,map_zero,map_smul,map_sub,hkx,mul_zero,sub_zero,smul_eq_mul]
    rw [← mul_assoc]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_self_nonneg _) (hle _ (hesc _ ht' ht''))
  change f x • (f x • v - f v • x) = 0 at hd
  apply hv
  apply (Submodule.smul_mem_iff _ hf').mp
  rw [sub_eq_zero.mp ((smul_eq_zero.mp hd).resolve_left hf')]
  exact Submodule.smul_mem _ _ (mem_span_singleton_self _)

theorem LocalSpans.anchor_separator (hd : finrank ℝ W = 6) (h : LocalSpans S L)
    (hc : IsPositiveSpanning (fun x : S => x.val)) (hn : ¬ SevenAvailable S)
    {u : ι → W} (hu : ∀ i, u i ∈ S) (hs : StableSpans S u)
    {s d t : Finset ι} (hsp : CircuitSupport u s) (hdf : CircuitSupport u d)
    (hts : t ⊆ s) (htd : t ⊆ d)
    (hp : finrank ℝ (wrenchFlat u s) = 5) (hq : finrank ℝ (wrenchFlat u d) = 5)
    (he : wrenchFlat u s ⊓ wrenchFlat u d = wrenchFlat u t)
    (ht : finrank ℝ (wrenchFlat u t) = 4) :
    ∀ x ∈ Escapes S (wrenchFlat u t), x ≠ 0 → ChangesRay S x →
      ∃ k : W →L[ℝ] ℝ, k x < 0 ∧ ∀ y ∈ Escapes S (wrenchFlat u t), k y ≤ 0 := by
  classical
  have hr : finrank ℝ (wrenchFlat u s ⊓ wrenchFlat u d : Submodule ℝ W) = 4 := by rwa [he]
  have ht4 := ht.ge.trans (rank_le_card u t)
  have hr' : finrank ℝ (wrenchFlat u d ⊓ wrenchFlat u s : Submodule ℝ W) = 4 := by rwa [inf_comm]
  obtain ⟨i,hi,hi'⟩ : ∃ i ∈ s, i ∉ t := by
    by_contra! hh
    have eq := Finset.Subset.antisymm (show s ⊆ t from fun _ hi => hh _ hi) hts
    rw [eq,ht] at hp
    contradiction
  obtain ⟨g,hg'⟩ := hsp.positive_except hi

  let P := wrenchFlat u s
  let Q := wrenchFlat u d
  have hg0 (j : t) : 0 < g (u j.val) :=
    hg' _ (hts j.property) (ne_of_mem_of_not_mem j.property hi')
  have adjust (l : W →L[ℝ] ℝ) (hp' : ∀ j ∈ t, 0 < l (u j)) :
      ∃ k : W →L[ℝ] ℝ, (∀ y ∈ P ⊓ Q, k y = l y) ∧
        ∀ y ∈ Escapes S (P ⊓ Q), k y ≤ 0 := by
    obtain ⟨k,ek,hk⟩ := h.adjust hd hu hs hn hc hsp hdf hts htd ht4 hp hq hr l hp'
    refine ⟨k,ek,?_⟩
    rintro y ⟨hy,hy'⟩
    by_cases hi : y ∈ P ⊓ Q
    · rw [ek y hi]
      apply le_of_not_gt
      intro hpos
      exact hy' (le_inf
        (h.positive_germ hd hu hs hn hc hsp hdf hts htd ht4 hp hr l hp' hi.1 hpos)
        (h.positive_germ hd hu hs hn hc hdf hsp htd hts ht4 hq hr' l hp' hi.2 hpos))
    exact hk _ hy hi
  have near : ∀ᶠ l in 𝓝 g, ∃ k : W →L[ℝ] ℝ, (∀ y ∈ P ⊓ Q, k y = l y) ∧
      ∀ y ∈ Escapes S (P ⊓ Q), k y ≤ 0 := by
    have hpos : ∀ᶠ l : W →L[ℝ] ℝ in 𝓝 g, ∀ j : t, 0 < l (u j.val) := by
      apply eventually_all.mpr
      intro j
      have hc' : Continuous (fun l : W →L[ℝ] ℝ => l (u j.val)) := by fun_prop
      exact (hc'.tendsto g).eventually (lt_mem_nhds (hg0 j))
    exact hpos.mono fun l hl => adjust l fun j hj => hl ⟨j,hj⟩
  have cover := h.cover_of_circuits hd hn hu hs hsp hdf hts htd ht4 hp hq hr
  rw [← he]
  change ∀ x ∈ Escapes S (P ⊓ Q), _
  intro x hx hx' hm
  by_cases hP : x ∈ P
  · by_cases hQ : x ∈ Q
    · obtain ⟨l,hpos,hl⟩ := separate_from_zero_near (w := u) hx' t g
        (fun j hj => hg0 ⟨j,hj⟩)
      obtain ⟨k,ek,hk⟩ := adjust l hpos
      exact ⟨k,lt_of_le_of_ne (hk x hx) (by rw [ek x ⟨hP,hQ⟩]; exact hl),hk⟩
    obtain ⟨f,_,hf⟩ := hyperplane_functional hd Q hq
    rw [inf_comm] at near hx ⊢
    exact motion_strict Q.isClosed_of_finiteDimensional
      (fun y hy => (cover y hy).symm) f hf hx.1 hQ hm g near
  obtain ⟨f,_,hf⟩ := hyperplane_functional hd P hp
  exact motion_strict P.isClosed_of_finiteDimensional cover f hf hx.1 hP hm g near

theorem LocalSpans.escape_separator (hd : finrank ℝ W = 6) (h : LocalSpans S L)
    (hc : IsPositiveSpanning (fun x : S => x.val)) (hn : ¬ SevenAvailable S) :
    ∃ T : Submodule ℝ W, finrank ℝ T = 4 ∧
      ∀ x ∈ Escapes S T, x ≠ 0 → ChangesRay S x →
        ∃ k : W →L[ℝ] ℝ, k x < 0 ∧ ∀ y ∈ Escapes S T, k y ≤ 0 := by
  classical
  obtain ⟨a,ha⟩ := exists_finite_formClosure _ hc
  obtain ⟨u,hu,hg,hs⟩ := exists_stable_grasp (S := S) (fun i => i.val.property) ha
  obtain ⟨s,d,t,hsp,hdf,hts,htd,hp,hq,he,ht,hl⟩ :=
    h.anchors hd hu hs hg (no_small_closure hd hn hu)
  exact ⟨_,ht,h.anchor_separator hd hc hn hu hs hsp hdf hts htd hp hq he ht⟩

theorem LocalSpans.balance_confined (hd : finrank ℝ W = 6) (h : LocalSpans S L)
    (hc : IsPositiveSpanning (fun x : S => x.val)) (hn : ¬ SevenAvailable S) :
    ∃ T : Submodule ℝ W, finrank ℝ T = 4 ∧
      ∀ (n : ℕ) (z : Fin n → W) (b : Fin n → ℝ), (∀ i, z i ∈ S) →
        (∀ i, 0 ≤ b i) → ∑ i, b i • z i = 0 →
        (∃ i, 0 < b i ∧ z i ≠ 0 ∧ ChangesRay S (z i)) →
        ∃ j, 0 < b j ∧ contactGerm S (z j) ≤ T := by
  obtain ⟨T,hr,sep⟩ := h.escape_separator hd hc hn
  refine ⟨T,hr,?_⟩
  rintro n z b hz hb he ⟨i,hi,hi',hm⟩
  by_contra! hne
  have esc (j) (hj : 0 < b j) : z j ∈ Escapes S T := ⟨hz j,hne j hj⟩
  obtain ⟨k,hk,hl⟩ := sep _ (esc i hi) hi' hm
  have hh := congrArg k he
  simp only [map_sum,map_smul,smul_eq_mul,map_zero] at hh
  apply (Finset.sum_neg' _ ⟨i,Finset.mem_univ i,mul_neg_of_pos_of_neg hi hk⟩).ne hh
  intro j _
  rcases (hb j).eq_or_lt with hzero|hpos
  · rw [← hzero,zero_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (hb j) (hl _ (esc j hpos))

local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "e" => EuclideanSpace.equiv (Fin 3) ℝ

/-- At least one loaded point must lie on a common diameter, simultaneously
for every finite balance containing a moving loaded contact. -/
theorem common_balance_diameter {K : Set E} {A : E → E → Prop} (c : E)
    (hc : IsClosed K) (h : ∀ x ∈ frontier K, HasLocalContactModel K A x)
    (hr : RegularContacts (contactRays K A))
    (hp : IsPositiveSpanning (fun x : contactRays K A => x.val))
    (hn : ¬ SevenAvailable (contactRays K A)) (r : ℝ) :
    ∃ a : E, ∀ (n : ℕ) (p : Fin n → E) (b : Fin n → ℝ),
      (∀ i, IsolatedTouch K c (p i)) → (∀ i, dist c (p i) = r) →
      (∀ i, 0 ≤ b i) → ∑ i, b i • (c - p i) = 0 →
      (∃ i, 0 < b i ∧ RayMotion (contactRays K A) (ballRay c (p i))) →
      ∃ j, 0 < b j ∧ (p j = a ∨ p j = c + (c - a)) := by
  obtain ⟨T,ht,hs⟩ := hr.spans.balance_confined
    (by simp [SpatialWrench,LeanSolid.Math.Vector,finrank_prod]) hp hn
  obtain ⟨a,ha⟩ := at_most_two_radial_germs (c := c) hc h ht.le r
  refine ⟨a,?_⟩
  rintro n p b hm he hb hz ⟨i,hi,hmo⟩
  have hh : ∑ j, b j • ballRay c (p j) = 0 := by
    simp_rw [ballRay_center]
    apply Prod.ext
    · simp only [Prod.fst_sum,Prod.smul_fst,Prod.fst_zero,← map_smul,← map_sum,hz,map_zero]
    · simp only [Prod.snd_sum,Prod.smul_snd,Prod.snd_zero,← map_smul,← map_sum,hz,map_zero]
  have hi' : ballRay c (p i) ≠ 0 := by
    intro hi0
    have hzero : e (c-p i) = 0 := congrArg Prod.fst hi0
    rw [map_eq_zero_iff _ (e).injective,sub_eq_zero] at hzero
    exact dist_pos.mp (hm i).2.1 hzero
  obtain ⟨j,hj,hj'⟩ := hs n (fun j => ballRay c (p j)) b
    (fun j => (hm j).ray h) hb hh ⟨i,hi,hi',hmo⟩
  exact ⟨j,hj,ha ⟨hm j,he j,hj'⟩⟩

/-- Balance certificates can be chosen after the candidate diameter is known.
The certificates need not have disjoint supports. -/
theorem seven_of_balances_avoiding_diameters {K : Set E} {A : E → E → Prop} (c : E)
    (hc : IsClosed K) (h : ∀ x ∈ frontier K, HasLocalContactModel K A x)
    (hr : RegularContacts (contactRays K A))
    (hp : IsPositiveSpanning (fun x : contactRays K A => x.val)) (r : ℝ)
    (avoid : ∀ a : E, ∃ (n : ℕ) (p : Fin n → E) (b : Fin n → ℝ),
      (∀ i, IsolatedTouch K c (p i)) ∧ (∀ i, dist c (p i) = r) ∧
      (∀ i, 0 ≤ b i) ∧ ∑ i, b i • (c - p i) = 0 ∧
      (∃ i, 0 < b i ∧ RayMotion (contactRays K A) (ballRay c (p i))) ∧
      ∀ j, 0 < b j → p j ≠ a ∧ p j ≠ c + (c - a)) :
    ∃ p n : Fin 7 → E, (∀ j, p j ∈ frontier K ∧ A (p j) (n j)) ∧
      IsFormClosure (fun j => spatialFinger 0 (e (p j)) (e (n j))) := by
  apply SevenAvailable.realize (S := contactRays K A) _ (Subset.refl _)
  by_contra hn
  obtain ⟨a,ha⟩ := common_balance_diameter c hc h hr hp hn r
  obtain ⟨n,p,b,hm,he,hb,hz,hmob,havoid⟩ := avoid a
  obtain ⟨j,hj,hor⟩ := ha n p b hm he hb hz hmob
  exact hor.elim (havoid j hj).1 (havoid j hj).2


end LeanSolid.RigidBody.Grasping
