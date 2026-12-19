module

public import LeanSolid.RigidBody.GraspingKlein
public import LeanSolid.RigidBody.GraspingMomentTilt

/-! Restrictions on isolated ball contacts confined to a common flat. -/
@[expose] public section
noncomputable section
namespace LeanSolid.RigidBody.Grasping

open LeanSolid.Math Filter Set Module Submodule
open scoped Topology

local notation "V" => Vector 3
local notation "W" => SpatialWrench
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "e" => EuclideanSpace.equiv (Fin 3) ℝ

variable {K : Set E} {A : E → E → Prop} {b c d : E} {T : Submodule ℝ W}

/-- The first factor records forces on lines through the ball center.
The second records all moments about that center. -/
def radialSplit (T : Submodule ℝ W) (o : V) : Submodule ℝ W :=
  let B := (aboutPoint o).comp T.subtype
  ((LinearMap.ker B).map ((LinearMap.fst ℝ V V).comp T.subtype)).prod (LinearMap.range B)

theorem radialSplit_rank (T : Submodule ℝ W) (o : V) :
    finrank ℝ (radialSplit T o) ≤ finrank ℝ T := by
  let B := (aboutPoint o).comp T.subtype
  unfold radialSplit
  rw [product_rank]
  exact (add_le_add_left (Submodule.finrank_map_le _ _) _).trans
    (by rw [add_comm]; exact B.finrank_range_add_finrank_ker.le)

def LocallyConfined (K : Set E) (A : E → E → Prop) (b c : E) (T : Submodule ℝ W) : Prop :=
  ∀ᶠ z : E × E in 𝓝 (b,c-b), z.1 ∈ frontier K →
    (∃ a : ℝ, 0 < a ∧ A z.1 (a • z.2)) → spatialFinger 0 (e z.1) (e z.2) ∈ T

theorem IsolatedTouch.pencil_le_split (hb : IsolatedTouch K c b)
    (hc : IsClosed K) (h : ∀ x ∈ frontier K, HasLocalContactModel K A x)
    (ht : LocallyConfined K A b c T) :
    facePencil (e (c-b)) ≤ radialSplit T (e c) := by
  let B := (aboutPoint (e c)).comp T.subtype
  have reach : ∀ m : V, e (c-b) ⬝ᵥ m = 0 →
      spatialFinger 0 (e b) (e (c-b)) ∈ T ∧ m ∈ LinearMap.range B := by
    intro m hm
    obtain ⟨q,n,M,hq,hn,hM,he,ha⟩ := hb.moment hc h m
      (by rw [← neg_sub c b,map_neg,neg_dotProduct,hm,neg_zero])
    have hh : ∀ᶠ t in 𝓝 (0 : ℝ), spatialFinger 0 (e (q t)) (e (n t)) ∈ T := by
      filter_upwards [(hq.prodMk_nhds hn).eventually ht,ha] with t ht' ht''
      exact ht' ht''.1 ht''.2
    constructor
    · have hF : Continuous (fun z : E × E => spatialFinger 0 (e z.1) (e z.2)) := by
        change Continuous (fun z : E × E => (e z.2,continuousCrossProduct (e z.1-0) (e z.2)))
        fun_prop
      exact T.isClosed_of_finiteDimensional.mem_of_tendsto
        ((hF.tendsto (b,c-b)).comp (hq.prodMk_nhds hn)) hh
    apply (LinearMap.range B).isClosed_of_finiteDimensional.mem_of_tendsto
      (hM.mono_left (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ)))
    filter_upwards [Eventually.filter_mono nhdsWithin_le_nhds hh,self_mem_nhdsWithin] with t ht' hne
    apply (Submodule.smul_mem_iff _ (show t ≠ 0 from hne)).mp
    refine ⟨⟨_,ht'⟩,?_⟩
    rw [← he]
    change aboutPoint (e c) (spatialFinger 0 (e (q t)) (e (n t))) = _
    simp [aboutPoint_apply,spatialFinger,torque,map_sub]
  intro z hz
  refine ⟨?_,(reach z.2 hz.2).2⟩
  have hu := (reach z.2 hz.2).1
  let u : T := ⟨_,hu⟩
  have hk : u ∈ LinearMap.ker B := by
    change aboutPoint (e c) (spatialFinger 0 (e b) (e (c-b))) = 0
    simp only [aboutPoint_apply,spatialFinger,torque,sub_zero]
    rw [← LinearMap.sub_apply,← map_sub,← map_sub,← neg_sub c b,map_neg,map_neg,
      LinearMap.neg_apply,cross_self,neg_zero]
  have hl : ℝ ∙ (e (c-b)) ≤ (LinearMap.ker B).map ((LinearMap.fst ℝ V V).comp T.subtype) :=
    (span_singleton_le_iff_mem _ _).mpr ⟨u,hk,rfl⟩
  exact hl hz.1

theorem confined_parallel (hb : IsolatedTouch K c b) (hd : IsolatedTouch K c d)
    (hc : IsClosed K) (h : ∀ x ∈ frontier K, HasLocalContactModel K A x)
    (ht : LocallyConfined K A b c T) (hu : LocallyConfined K A d c T)
    (hr : finrank ℝ T ≤ 4) : e (c-d) ∈ ℝ ∙ e (c-b) := by
  have hn : e (c-b) ≠ 0 := by
    rw [map_ne_zero_iff _ (e).injective,sub_ne_zero]
    exact dist_pos.mp hb.2.1
  have hm : e (c-d) ≠ 0 := by
    rw [map_ne_zero_iff _ (e).injective,sub_ne_zero]
    exact dist_pos.mp hd.2.1
  have he : facePencil (e (c-b)) = facePencil (e (c-d)) := by
    by_contra hne
    have hl := Submodule.finrank_mono (sup_le (hb.pencil_le_split hc h ht)
      (hd.pencil_le_split hc h hu))
    rw [facePencil_join hn hm hne] at hl
    exact (show ¬ (5 : ℕ) ≤ 4 by decide) (hl.trans ((radialSplit_rank _ _).trans hr))
  have hx : (e (c-d),0) ∈ facePencil (e (c-b)) := by
    rw [he]
    exact ⟨mem_span_singleton_self _,zero_mem _⟩
  exact hx.1

theorem confined_antipodes (hb : IsolatedTouch K c b) (hd : IsolatedTouch K c d)
    (hc : IsClosed K) (h : ∀ x ∈ frontier K, HasLocalContactModel K A x)
    (ht : LocallyConfined K A b c T) (hu : LocallyConfined K A d c T)
    (hr : finrank ℝ T ≤ 4) (he : dist c b = dist c d) (hne : b ≠ d) :
    c-d = -(c-b) := by
  obtain ⟨a,ha⟩ := mem_span_singleton.mp (confined_parallel hb hd hc h ht hu hr)
  rw [← map_smul] at ha
  have eq := (e).injective ha
  have hh := congrArg norm eq
  rw [norm_smul,Real.norm_eq_abs,← dist_eq_norm,← dist_eq_norm,← he] at hh
  have h1 : |a| = 1 := mul_right_cancel₀ hb.2.1.ne' (hh.trans (one_mul _).symm)
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp h1 with h1|h1
  · rw [h1,one_smul] at eq
    exact (hne (sub_right_injective eq)).elim
  rw [← eq,h1,neg_one_smul]

theorem three_confined_rank {a : E} (ha : IsolatedTouch K c a)
    (hb : IsolatedTouch K c b) (hd : IsolatedTouch K c d)
    (hc : IsClosed K) (h : ∀ x ∈ frontier K, HasLocalContactModel K A x)
    (hs : LocallyConfined K A a c T) (ht : LocallyConfined K A b c T)
    (hu : LocallyConfined K A d c T) (he : dist c a = dist c b) (hf : dist c a = dist c d)
    (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) : 5 ≤ finrank ℝ T := by
  by_contra! hn
  have h₁ := confined_antipodes ha hb hc h hs ht (by omega) he hab
  have h₂ := confined_antipodes ha hd hc h hs hu (by omega) hf had
  exact hbd (sub_right_injective (h₁.trans h₂.symm))

/-- Positive ray representatives include contact directions before normalization. -/
def contactRays (K : Set E) (A : E → E → Prop) : Set W :=
  {w | ∃ p n : E, p ∈ frontier K ∧ (∃ a : ℝ, 0 < a ∧ A p (a • n)) ∧
    w = spatialFinger 0 (e p) (e n)}

theorem locallyConfined_of_germ_le
    (hl : contactGerm (contactRays K A) (spatialFinger 0 (e b) (e (c-b))) ≤ T) :
    LocallyConfined K A b c T := by
  let F := fun z : E × E => spatialFinger 0 (e z.1) (e z.2)
  have hf : Continuous F := by
    change Continuous (fun z : E × E => (e z.2,continuousCrossProduct (e z.1-0) (e z.2)))
    fun_prop
  filter_upwards [(hf.tendsto (b,c-b)).eventually
    (eventually_contactGerm (contactRays K A) _)] with z hz hk hn
  exact hl (hz ⟨z.1,z.2,hk,hn,rfl⟩)

theorem at_most_two_radial_germs (hc : IsClosed K)
    (h : ∀ x ∈ frontier K, HasLocalContactModel K A x) (hr : finrank ℝ T ≤ 4)
    (r : ℝ) :
    ∃ b : E, {d | IsolatedTouch K c d ∧ dist c d = r ∧
      contactGerm (contactRays K A) (spatialFinger 0 (e d) (e (c-d))) ≤ T} ⊆ {b,c + (c-b)} := by
  let D := {d | IsolatedTouch K c d ∧ dist c d = r ∧
      contactGerm (contactRays K A) (spatialFinger 0 (e d) (e (c-d))) ≤ T}
  by_cases hn : D.Nonempty
  · obtain ⟨b,hb,eb,lb⟩ := hn
    refine ⟨b,?_⟩
    rintro d ⟨hd,ed,ld⟩
    by_cases he : b = d
    · exact Or.inl he.symm
    have hh := confined_antipodes hb hd hc h (locallyConfined_of_germ_le lb)
      (locallyConfined_of_germ_le ld) hr (eb.trans ed.symm) he
    right
    change d = c + (c-b)
    have eq : c-d = c-(c+(c-b)) := by rw [hh]; abel
    exact sub_right_injective eq
  exact ⟨c,fun d hd => (hn ⟨d,hd⟩).elim⟩

end LeanSolid.RigidBody.Grasping
