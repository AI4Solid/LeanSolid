module

public import LeanSolid.RigidBody.GraspingExchange

/-! Supporting tests through an inserted ray. -/
@[expose] public section
noncomputable section
namespace LeanSolid.RigidBody.Grasping

open LeanSolid.Math Filter Set Module Submodule
open scoped Topology

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [FiniteDimensional ℝ W] {ι : Type*} [Fintype ι] {w : ι → W} {S : Set W}

theorem annihilator_one {P : Submodule ℝ W} {x : W} (hx : x ∉ P) :
    ∃ f : W →L[ℝ] ℝ, f x = 1 ∧ ∀ y ∈ P, f y = 0 := by
  obtain ⟨l,hl,he⟩ := P.exists_dual_map_eq_bot_of_notMem hx inferInstance
  refine ⟨(l x)⁻¹ • l.toContinuousLinearMap,inv_mul_cancel₀ hl,?_⟩
  intro y hy
  have hz : l y = 0 := by
    rw [← Submodule.mem_bot ℝ,← he]
    exact ⟨y,hy,rfl⟩
  change (l x)⁻¹ * l y = 0
  rw [hz,mul_zero]

omit [Fintype ι] in
theorem shared_sum_nonneg (hw : ∀ i, w i ∈ S)
    (hc : IsPositiveSpanning (fun x : S => x.val))
    {d t : Finset ι} (htd : t ⊆ d) {b : ι → ℝ}
    (hb : ∀ i ∈ d, 0 < b i) (hz : ∑ i ∈ d, b i • w i = 0)
    (f k : W →L[ℝ] ℝ) (hf : f ≠ 0) (ht : ∀ i ∈ d, f (w i) = 0 ↔ i ∈ t)
    (hh : ∀ x ∈ S, ∀ y ∈ S, 0 < f x → f y < 0 → k ((-f y) • x + f x • y) ≤ 0) :
    0 ≤ k (∑ i ∈ t, b i • w i) := by
  classical
  obtain ⟨a,ha⟩ := ratio_support hc f k hf hh
  let l := k - a • f
  have hl : ∑ i ∈ d, l (b i • w i) = 0 := by rw [← map_sum,hz,map_zero]
  rw [← Finset.sum_sdiff htd] at hl
  have hn : ∑ i ∈ d \ t, l (b i • w i) ≤ 0 := by
    apply Finset.sum_nonpos
    intro i hi
    obtain ⟨hd,hn⟩ := Finset.mem_sdiff.mp hi
    rw [map_smul,smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (hb i hd).le
      (sub_nonpos.mpr (ha _ (hw i) (mt (ht i hd).mp hn)))
  rw [map_sum]
  have eq : ∑ i ∈ t, k (b i • w i) = ∑ i ∈ t, l (b i • w i) := by
    apply Finset.sum_congr rfl
    intro i hi
    change _ = k (b i • w i) - a * f (b i • w i)
    rw [map_smul f,(ht i (htd hi)).mpr hi,smul_zero,mul_zero,sub_zero]
  rw [eq]
  linarith

theorem LocalSpans.facet (hd : finrank ℝ W = 6) (h : LocalSpans S (contactGerm S))
    (hw : ∀ i, w i ∈ S) (hs : StableSpans S w) (hn : ¬ SevenAvailable S)
    (hc : IsPositiveSpanning (fun x : S => x.val))
    {s d t : Finset ι} (hsp : CircuitSupport w s) (hdf : CircuitSupport w d)
    (hts : t ⊆ s) (htd : t ⊆ d)
    (hp : finrank ℝ (wrenchFlat w s) = 5) (hq : finrank ℝ (wrenchFlat w d) = 5)
    (heq : wrenchFlat w s ⊓ wrenchFlat w d = wrenchFlat w t)
    (ht : finrank ℝ (wrenchFlat w t) = 4)
    {z : W} (hz : z ∈ S) (he : contactGerm S z = wrenchFlat w t)
    (g : W →L[ℝ] ℝ) (hg : ∀ j ∈ t, 0 < g (w j)) (hgz : 0 < g z) :
    ∃ l : W →L[ℝ] ℝ, l z = 1 ∧ ∀ (f k : W →L[ℝ] ℝ),
      (∀ x, x ∈ wrenchFlat w s ↔ f x = 0) → (∀ i ∈ t, 0 < k (w i)) →
      ∀ x ∈ S, ∀ y ∈ S, 0 < f x → f y < 0 →
        let u := (-f y) • x + f x • y
        k (u - l u • z) ≤ 0 := by
  classical
  have hr : finrank ℝ (wrenchFlat w s ⊓ wrenchFlat w d : Submodule ℝ W) = 4 := by rwa [heq]
  have ht4 := ht.ge.trans (rank_le_card w t)
  obtain ⟨j,hj,test⟩ := h.insert_sign hd hw hs hn hsp hdf hts htd ht4 hp hr hz
    (he.trans heq.symm) g hg hgz
  let R := wrenchFlat w (t.erase j)
  have hj' : w j ∉ R := by
    intro hjr
    have hle : wrenchFlat w t ≤ R := by
      apply span_le.mpr
      rintro _ ⟨i,hi,rfl⟩
      by_cases hij : i = j
      · rwa [hij]
      exact in_wrenchFlat w (Finset.mem_erase.mpr ⟨hij,hi⟩)
    have h₁ := (Submodule.finrank_mono hle).trans (rank_le_card w (t.erase j))
    rw [Finset.card_erase_of_mem hj] at h₁
    have h₂ : t.card ≤ 4 := by
      obtain ⟨i,hi,hi'⟩ : ∃ i ∈ s, w i ∉ wrenchFlat w d := by
        by_contra! hh
        have le : wrenchFlat w s ≤ wrenchFlat w d :=
          span_le.mpr (by rintro _ ⟨i,hi,rfl⟩; exact hh _ hi)
        rw [inf_eq_left.mpr le,hp] at hr
        contradiction
      obtain ⟨hs',b,hb,hb'⟩ := hsp
      have hi0 : i ∉ t := fun h => hi' (in_wrenchFlat w (htd h))
      have hs'' : t ⊆ s.erase i := fun k hk =>
        Finset.mem_erase.mpr ⟨ne_of_mem_of_not_mem hk hi0,hts hk⟩
      have hlt : t ⊂ s.erase i := by
        refine ⟨hs'',fun le => hi' ?_⟩
        apply (Submodule.smul_mem_iff _ (hb i hi).ne').mp
        apply neg_mem_iff.mp
        rw [← eq_neg_of_add_eq_zero_left ((Finset.sum_erase_add _ _ hi).trans hb')]
        exact (Submodule.sum_mem _ fun k hk =>
          Submodule.smul_mem _ _ (in_wrenchFlat w (htd (le hk))))
      have hcard := Finset.card_lt_card hlt
      rw [Finset.card_erase_of_mem hi] at hcard
      omega
    omega
  have hz' : z ∉ R := by
    intro hzR
    obtain ⟨m,hm,hm0⟩ := annihilator_one hj'
    obtain ⟨f,hf,ef⟩ := hyperplane_functional hd _ hp
    have htd' : ∀ i ∈ d, f (w i) = 0 ↔ i ∈ t := by
      intro i hi
      rw [← ef]
      exact ⟨fun hh => hdf.shared_only htd ht4 hq (wrenchFlat_mono w hts)
        (by rwa [inf_comm]) hi hh,fun hi => in_wrenchFlat w (hts hi)⟩
    obtain ⟨_,b,hb,hb'⟩ := hdf
    let v := ∑ i ∈ t, b i • w i
    have hv : m v = b j := by
      unfold v
      rw [map_sum,Finset.sum_eq_single_of_mem j hj]
      · rw [map_smul,hm,smul_eq_mul,mul_one]
      intro i hi hij
      rw [map_smul,hm0 _ (in_wrenchFlat w (Finset.mem_erase.mpr ⟨hij,hi⟩)),smul_zero]
    let a := (g v + 1) / b j
    let k := g - a • m
    have hk (y) (hy : y ∈ R) : k y = g y := by
      change g y - a * m y = g y
      rw [hm0 y hy,mul_zero,sub_zero]
    have htest := test f k ef (by rwa [hk z hzR]) (fun i hi hij => by
      rw [hk _ (in_wrenchFlat w (Finset.mem_erase.mpr ⟨hij,hi⟩))]
      exact hg i hi)
    have hh := shared_sum_nonneg hw hc htd hb hb' f k hf htd' htest
    change 0 ≤ g v - (g v + 1) / b j * m v at hh
    rw [hv,div_mul_cancel₀ _ (hb j (htd hj)).ne'] at hh
    linarith
  obtain ⟨l,hl,hl0⟩ := annihilator_one hz'
  refine ⟨l,hl,?_⟩
  intro f k ef hk x hx y hy ha hb u
  by_contra! bad
  have hu : 0 < k u - k z * l u := by
    rw [map_sub,map_smul,smul_eq_mul,mul_comm] at bad
    exact bad
  have hc' : Continuous (fun a : ℝ => k u - (k z - a) * l u) := by fun_prop
  have he' := (hc'.tendsto 0).eventually (lt_mem_nhds (show 0 < k u - (k z - 0) * l u by simpa using hu))
  obtain ⟨a,ha',ha0⟩ := ((he'.filter_mono (nhdsWithin_le_nhds (s := Ioi 0))).and
    self_mem_nhdsWithin).exists
  have hh := test f (k - (k z - a) • l) ef (by
    change 0 < k z - (k z - a) * l z
    rw [hl,mul_one,sub_sub_cancel]
    exact ha0) (fun i hi hij => by
      change 0 < k (w i) - (k z - a) * l (w i)
      rw [hl0 _ (in_wrenchFlat w (Finset.mem_erase.mpr ⟨hij,hi⟩)),mul_zero,sub_zero]
      exact hk i hi) x hx y hy ha hb
  exact ha'.not_ge hh

theorem LocalSpans.triangle_deriv (hd : finrank ℝ W = 6) (h : LocalSpans S (contactGerm S))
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
    (bal : x + y + z = 0) {p : ℝ → W} {v : W} (h0 : p 0 = x)
    (hv : HasDerivAt p v 0) (hm : ∀ᶠ u in 𝓝 (0 : ℝ), p u ∈ S)
    {Y : Type*} [AddCommGroup Y] [Module ℝ Y] (B : W →ₗ[ℝ] Y)
    (by' : B y = 0) (bz : B z = 0) : B v = 0 := by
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
  have hdv : D v = 0 := by
    apply zero_velocity_of_open_max (D.hasFDerivAt.comp_hasDerivAt 0 hv) g
    have hk : ∀ᶠ k : W →L[ℝ] ℝ in 𝓝 g, ∀ i : t, 0 < k (w i.val) := by
      apply eventually_all.mpr
      intro i
      have hcont : Continuous (fun k : W →L[ℝ] ℝ => k (w i.val)) := by fun_prop
      exact (hcont.tendsto g).eventually (lt_mem_nhds (hg _ i.property))
    filter_upwards [hk] with k hk'
    have hf0 : Tendsto (fun a => f (p a)) (𝓝 0) (𝓝 (f x)) := by
      rw [← h0]
      exact (f.continuous.tendsto _).comp hv.continuousAt.tendsto
    filter_upwards [hm,hf0.eventually (lt_mem_nhds hpos)] with a ha hf'
    change k (D (p a)) ≤ k (D (p 0))
    rw [h0,hzero,map_zero]
    exact test f k hf (fun j hj => hk' ⟨j,hj⟩) _ ha _ hy hf' hneg
  have hh := congrArg B hdv
  change B ((-f y) • v + f v • y - l (R v) • z) = B 0 at hh
  rw [map_sub,map_add,map_smul,map_smul,map_smul,by',bz,smul_zero,smul_zero,
    add_zero,sub_zero,map_zero] at hh
  exact (smul_eq_zero.mp hh).resolve_left (neg_ne_zero.mpr hneg.ne)

end LeanSolid.RigidBody.Grasping
