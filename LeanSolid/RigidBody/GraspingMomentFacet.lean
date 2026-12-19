module

public import LeanSolid.RigidBody.GraspingMomentPath
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Triangle balances using moments alone. -/
@[expose] public section
noncomputable section
namespace LeanSolid.RigidBody.Grasping

open LeanSolid.Math Filter Set Module Submodule
open scoped Topology

local notation "V" => Vector 3
local notation "W" => SpatialWrench



variable {ι : Type*} [Fintype ι] {w : ι → W} {S : Set W} {o : V}

theorem LocalSpans.moment_facet (hd : finrank ℝ W = 6) (h : LocalSpans S (contactGerm S))
    (hw : ∀ i, w i ∈ S) (hs : StableSpans S w) (hn : ¬ SevenAvailable S)
    (hc : IsPositiveSpanning (fun x : S => x.val))
    {s d t : Finset ι} (hsp : CircuitSupport w s) (hdf : CircuitSupport w d)
    (hts : t ⊆ s) (htd : t ⊆ d)
    (hp : finrank ℝ (wrenchFlat w s) = 5) (hq : finrank ℝ (wrenchFlat w d) = 5)
    (heq : wrenchFlat w s ⊓ wrenchFlat w d = wrenchFlat w t)
    (ht : finrank ℝ (wrenchFlat w t) = 4)
    {z : W} (hz : z ∈ S) (he : contactGerm S z = wrenchFlat w t)
    (g : W →L[ℝ] ℝ) (hg : ∀ j ∈ t, 0 < g (w j)) (hgz : 0 < g z)
    {x y : W} (hy : y ∈ S) (hx : x ∉ wrenchFlat w s)
    (bal : x + y + z = 0)
    (mx : MomentPatch S x o) (my : MomentPatch S y o) (mz : MomentPatch S z o) : False := by
  have dim := facePlane_rank mx.normal
  obtain ⟨v,hv,nv⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show facePlane x.1 ≠ ⊥ by intro bad; rw [bad,finrank_bot] at dim; omega)
  obtain ⟨p,h0,ct,hm,der⟩ := mx.reach _ hv
  obtain ⟨l,hl,test⟩ := h.facet hd hw hs hn hc hsp hdf hts htd hp hq heq ht hz he g hg hgz
  obtain ⟨u,_,hu⟩ := hyperplane_functional hd _ hp
  obtain ⟨f,hf,hpos⟩ : ∃ f : W →L[ℝ] ℝ, (∀ a, a ∈ wrenchFlat w s ↔ f a = 0) ∧ 0 < f x := by
    rcases lt_or_gt_of_ne (mt (hu _).mpr hx) with hneg|hpos
    · exact ⟨-u,fun a => (hu a).trans neg_eq_zero.symm,neg_pos.mpr hneg⟩
    exact ⟨u,hu,hpos⟩
  have fz : f z = 0 := (hf z).mp (wrenchFlat_mono w hts (he ▸ mem_contactGerm S _ hz))
  have fy : f x = -f y := by
    have hb := congrArg f bal
    rw [map_add,map_add,fz,add_zero,map_zero] at hb
    exact eq_neg_of_add_eq_zero_left hb
  have hneg := neg_pos.mp (fy ▸ hpos : 0 < -f y)
  let R : W →L[ℝ] W := (-f y) • ContinuousLinearMap.id ℝ W + f.smulRight y
  let D : W →L[ℝ] W := (ContinuousLinearMap.id ℝ W - l.smulRight z).comp R
  have eq : R x = (-f y) • (-z) := by
    change (-f y) • x + f x • y = _
    rw [fy,← smul_add,eq_neg_of_add_eq_zero_left bal]
  have hzero : D x = 0 := by
    change R x - l (R x) • z = 0
    rw [eq,map_smul,map_neg,hl,smul_eq_mul,mul_neg_one,neg_neg,smul_neg,neg_smul,neg_neg,
      sub_self]
  have cover := h.cover_of_circuits hd hn hw hs hsp hdf hts htd
    (ht.ge.trans (rank_le_card w t)) hp hq (by rwa [heq])
  have hf0 : Tendsto (fun a => f (p a)) (𝓝 0) (𝓝 (f x)) := by
    rw [← h0]
    exact (f.continuous.tendsto _).comp ct.tendsto
  obtain ⟨L,_,right,rem⟩ := mz.section_map hz (by rwa [he])
  let J := ContinuousLinearMap.id ℝ W - l.smulRight z
  let H := (-f y) • J.comp L
  have dh : HasDerivAt (D ∘ p) (H v) 0 := by
    apply (H.hasFDerivAt.comp_hasDerivAt 0 der).congr_of_eventuallyEq
    filter_upwards [hm,hf0.eventually (lt_mem_nhds hpos)] with a ha pa
    have mem : R (p a) ∈ contactGerm S z := by
      rw [he,← heq]
      change (-f y) • p a + f (p a) • y ∈ _
      constructor
      · apply (hf _).mpr
        rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]; ring
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ ((cover _ ha).resolve_left (mt (hf _).mp pa.ne')))
        (Submodule.smul_mem _ _ ((cover _ hy).resolve_left (mt (hf _).mp hneg.ne)))
    obtain ⟨r,hr⟩ := mem_span_singleton.mp (rem _ mem)
    have jz : J z = 0 := by change z - l z • z = 0; rw [hl,one_smul,sub_self]
    have hh := congrArg J hr
    rw [map_smul,jz,smul_zero,map_sub] at hh
    have er : aboutPoint o (R (p a)) = (-f y) • aboutPoint o (p a) := by
      change aboutPoint o ((-f y) • p a + f (p a) • y) = _
      rw [map_add,map_smul,map_smul,my.radial,smul_zero,add_zero]
    rw [er,map_smul,map_smul] at hh
    exact sub_eq_zero.mp hh.symm
  have hdv : H v = 0 := by
    apply zero_velocity_of_open_max dh g
    have hk : ∀ᶠ k : W →L[ℝ] ℝ in 𝓝 g, ∀ i : t, 0 < k (w i.val) := by
      apply eventually_all.mpr
      intro i
      have hcont : Continuous (fun k : W →L[ℝ] ℝ => k (w i.val)) := by fun_prop
      exact (hcont.tendsto g).eventually (lt_mem_nhds (hg _ i.property))
    filter_upwards [hk] with k hk'
    filter_upwards [hm,hf0.eventually (lt_mem_nhds hpos)] with a ha hf'
    change k (D (p a)) ≤ k (D (p 0))
    rw [h0,hzero,map_zero]
    exact test f k hf (fun j hj => hk' ⟨j,hj⟩) _ ha _ hy hf' hneg
  have hh := congrArg (aboutPoint o) hdv
  change aboutPoint o ((-f y) • (L v - l (L v) • z)) = aboutPoint o 0 at hh
  rw [map_smul,map_sub,map_smul,mz.radial,smul_zero,sub_zero,right,map_zero] at hh
  exact nv ((smul_eq_zero.mp hh).resolve_left (neg_ne_zero.mpr hneg.ne))

theorem LocalSpans.moment_triangle (hd : finrank ℝ W = 6) (h : LocalSpans S (contactGerm S))
    (hw : ∀ i, w i ∈ S) (hs : StableSpans S w) (hn : ¬ SevenAvailable S)
    (hc : IsPositiveSpanning (fun x : S => x.val))
    {s d t : Finset ι} (hsp : CircuitSupport w s) (hdf : CircuitSupport w d)
    (hts : t ⊆ s) (htd : t ⊆ d)
    (hp : finrank ℝ (wrenchFlat w s) = 5) (hq : finrank ℝ (wrenchFlat w d) = 5)
    (heq : wrenchFlat w s ⊓ wrenchFlat w d = wrenchFlat w t)
    (ht : finrank ℝ (wrenchFlat w t) = 4)
    {x y z : W} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
    (xn : x ≠ 0) (yn : y ≠ 0) (zn : z ≠ 0)
    (bal : x + y + z = 0)
    (mx : MomentPatch S x o) (my : MomentPatch S y o) (mz : MomentPatch S z o)
    (move : ChangesRay S x) : x ∈ wrenchFlat w s := by
  classical
  by_contra hxs
  have hxt : x ∉ wrenchFlat w t := fun h => hxs (wrenchFlat_mono w hts h)
  obtain ⟨k,hk,hk'⟩ := h.anchor_separator hd hc hn hw hs hsp hdf hts htd hp hq heq ht
    x ⟨hx,fun le => hxt (le (mem_contactGerm S x hx))⟩ xn move
  obtain ⟨i,hi,hi'⟩ : ∃ i ∈ s, i ∉ t := by
    by_contra! hh
    have eq := Finset.Subset.antisymm (show s ⊆ t from fun _ hi => hh _ hi) hts
    rw [eq,ht] at hp
    contradiction
  obtain ⟨g,hg⟩ := hsp.positive_except hi
  have hr : finrank ℝ (wrenchFlat w s ⊓ wrenchFlat w d : Submodule ℝ W) = 4 := by rwa [heq]
  have aux (a b : W) (ha : a ∈ S) (hb : b ∈ S) (bn : b ≠ 0)
      (ba : MomentPatch S a o) (bb : MomentPatch S b o) (eq : x + a + b = 0) : k b ≤ 0 := by
    by_contra! hpos
    have hl : contactGerm S b ≤ wrenchFlat w t := by
      by_contra he
      exact hpos.not_ge (hk' b ⟨hb,he⟩)
    have he : contactGerm S b = wrenchFlat w t := by
      by_contra hne
      obtain ⟨j,hj⟩ := Finset.card_pos.mp (show 0 < t.card by
        have := rank_le_card w t; omega)
      have ht' : contactGerm S (w j) = wrenchFlat w t := by
        exact (h.small hw (fun l hlt => by
          rw [← heq]
          exact le_inf (hsp.localSpans h hw hs l (hts hlt)) (hdf.localSpans h hw hs l (htd hlt)))
          (by rw [ht]; decide) j hj).symm
      have hh := h.join _ hb _ (hw j) (by rwa [ht'])
      rw [ht',sup_eq_right.mpr hl,ht] at hh
      omega
    have hb' := hl (mem_contactGerm S b hb)
    have ha' : a ∉ wrenchFlat w s := by
      intro hh
      apply hxs
      rw [show x = -(a+b) from eq_neg_of_add_eq_zero_left (by rwa [← add_assoc])]
      exact neg_mem (Submodule.add_mem _ hh (wrenchFlat_mono w hts hb'))
    obtain ⟨l,hl',hlb⟩ := separate_from_zero_near (w := w) bn t g
      (fun j hj => hg j (hts hj) (ne_of_mem_of_not_mem hj hi'))
    obtain ⟨m,em,hm'⟩ := h.adjust hd hw hs hn hc hsp hdf hts htd
      (ht.ge.trans (rank_le_card w t)) hp hq hr l hl'
    rw [heq] at em hm'
    have mb := congrArg m eq
    rw [map_add,map_add,map_zero,em _ hb'] at mb
    have ma := hm' a ha (fun hh => ha' (wrenchFlat_mono w hts hh))
    have mx' := hm' x hx hxt
    have lb : 0 < l b := lt_of_le_of_ne (by linarith) (Ne.symm hlb)
    exact h.moment_facet hd hw hs hn hc hsp hdf hts htd hp hq heq ht hb he l hl' lb
      ha hxs eq mx ba bb
  have h₁ := aux y z hy hz zn my mz bal
  have h₂ := aux z y hz hy yn mz my (by rwa [add_right_comm])
  have hh := congrArg k bal
  rw [map_add,map_add,map_zero] at hh
  linarith

local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "e" => EuclideanSpace.equiv (Fin 3) ℝ

variable {K : Set E} {A : E → E → Prop} {c : E}

theorem seven_of_moving_triangle (hc : IsClosed K)
    (h : ∀ x ∈ frontier K, HasLocalContactModel K A x)
    (rates : DenseRates (contactRays K A))
    (hp : IsPositiveSpanning (fun x : contactRays K A => x.val))
    (p : Fin 3 → E) (b : Fin 3 → ℝ) (hi : ∀ i, IsolatedTouch K c (p i))
    (hs : ∀ i, ChangesRay (contactRays K A) (ballRay c (p i)))
    (hb : ∀ i, 0 < b i) (he : ∑ i, b i • (c-p i) = 0)
    (hd : ∀ j, ∃ i, e (c-p i) ∉ ℝ ∙ e (c-p j)) :
    ∃ q n : Fin 7 → E, (∀ j, q j ∈ frontier K ∧ A (q j) (n j)) ∧
      IsFormClosure (fun j => spatialFinger 0 (e (q j)) (e (n j))) := by
  apply SevenAvailable.realize (S := contactRays K A) _ (Subset.refl _)
  by_contra hn
  classical
  have dim : finrank ℝ W = 6 := by simp [SpatialWrench,LeanSolid.Math.Vector,finrank_prod]
  obtain ⟨a,ha⟩ := exists_finite_formClosure _ hp
  obtain ⟨u,hu,hg,st⟩ := exists_stable_grasp (S := contactRays K A) (fun i => i.val.property) ha
  obtain ⟨s,d,t,hsp,hdf,hts,htd,ps,pd,eqt,ht,hl⟩ :=
    rates.spans.anchors dim hu st hg (no_small_closure dim hn hu)
  let T := wrenchFlat u t
  have sep := rates.spans.anchor_separator dim hp hn hu st hsp hdf hts htd ps pd eqt ht
  obtain ⟨l,lt⟩ := Finset.card_pos.mp (show 0 < t.card by have := rank_le_card u t; omega)
  have eq := hl l lt
  let w := fun i => b i • ballRay c (p i)
  have hw (i) : w i ∈ contactRays K A := contactRays_smul ((hi i).ray h) (hb i)
  have hn' (i) : e (c-p i) ≠ 0 := by
    rw [map_ne_zero_iff _ (e).injective,sub_ne_zero]
    exact dist_pos.mp (hi i).2.1
  have nz (i) : w i ≠ 0 := smul_ne_zero (hb i).ne'
    (fun hh => hn' i (congrArg Prod.fst hh))
  have bal : ∑ i, w i = 0 := by
    unfold w
    simp_rw [ballRay_center]
    apply Prod.ext
    · simp only [Prod.fst_sum,Prod.smul_fst,Prod.fst_zero,← map_smul,← map_sum,he,map_zero]
    · simp only [Prod.snd_sum,Prod.smul_snd,Prod.snd_zero,← map_smul,← map_sum,he,map_zero]
  have motion (i) := ((hi i).moment_patch hc h rates).scale (hb i)
  have all (i) : w i ∈ T := by
    have hh (j k) (bal' : w i + w j + w k = 0) : w i ∈ T := by
      unfold T
      rw [← eqt]
      exact ⟨rates.spans.moment_triangle dim hu st hn hp hsp hdf hts htd ps pd eqt ht
        (hw i) (hw j) (hw k) (nz i) (nz j) (nz k) bal' (motion i) (motion j) (motion k)
        ((hs i).scale (hb i)),
        rates.spans.moment_triangle dim hu st hn hp hdf hsp htd hts pd ps (by rwa [inf_comm]) ht
        (hw i) (hw j) (hw k) (nz i) (nz j) (nz k) bal' (motion i) (motion j) (motion k)
        ((hs i).scale (hb i))⟩
    rw [Fin.sum_univ_three] at bal
    fin_cases i
    · exact hh 1 2 bal
    · exact hh 0 2 (by change w 1 + w 0 + w 2 = 0; rwa [add_comm (w 1)])
    · exact hh 0 1 (by change w 2 + w 0 + w 1 = 0; rw [add_assoc,add_comm]; exact bal)
  obtain ⟨j,hj⟩ : ∃ j, contactGerm (contactRays K A) (w j) ≤ T := by
    by_contra! hh
    obtain ⟨k,hk,hk'⟩ := sep _ ⟨hw 0,hh 0⟩ (nz 0) ((hs 0).scale (hb 0))
    have eq := congrArg k bal
    rw [map_sum,map_zero] at eq
    exact (Finset.sum_neg' (fun i _ => hk' _ ⟨hw i,hh i⟩) ⟨0,Finset.mem_univ _,hk⟩).ne eq
  have hh := locallyConfined_of_germ_le (germ_unscale (hb j) hj)
  obtain ⟨i,hi'⟩ := hd j
  have hmem : ballRay c (p i) ∈ T := (Submodule.smul_mem_iff T (hb i).ne').mp (all i)
  rw [ballRay_center] at hmem
  unfold T at hmem hh
  rw [← eq] at hmem ht hh
  exact hi' (rates.radial_unique (hn' j) ht.le ((hi j).pencil_le_split hc h hh) hmem)



end LeanSolid.RigidBody.Grasping
