module

public import LeanSolid.RigidBody.GraspingCollapse
public import LeanSolid.RigidBody.GraspingMomentFacet
public import LeanSolid.RigidBody.GraspingSphereSeven
public import LeanSolid.RigidBody.GraspingInscribedBall
import Mathlib.Analysis.LocallyConvex.Separation

/-! From the paper's open hemisphere condition to a small balanced support. -/
@[expose] public section
noncomputable section
namespace LeanSolid.RigidBody.Grasping

open LeanSolid.Math Filter Set Module Submodule
open scoped Topology RealInnerProductSpace
local notation "V" => Vector 3
local notation "W" => SpatialWrench
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "e" => EuclideanSpace.equiv (Fin 3) ℝ

theorem weak_contact_balance {ι : Type*} [Finite ι] (p : ι → E) (c : E)
    (weak : ¬ ∃ d : E, ∀ i, ⟪d,p i - c⟫ < 0) :
    ∃ (J : Type) (_ : Fintype J) (j : J → ι) (s : Finset J) (a : J → ℝ),
      s.Nonempty ∧ (∀ i ∈ s, 0 < a i) ∧ ∑ i ∈ s, a i • e (c - p (j i)) = 0 := by
  classical
  let D := Set.range fun i => c - p i
  have mem : (0 : E) ∈ convexHull ℝ D := by
    by_contra bad
    obtain ⟨f,b,hb,hf⟩ := geometric_hahn_banach_point_closed
      (convex_convexHull ℝ _) (isCompact_convexHull_of_isCompact D
        (Set.finite_range _).isCompact).isClosed bad
    apply weak
    refine ⟨(InnerProductSpace.toDual ℝ E).symm f,fun i => ?_⟩
    rw [InnerProductSpace.toDual_symm_apply,← neg_sub c,map_neg,neg_neg_iff_pos]
    rw [map_zero] at hb
    exact hb.trans (hf _ (subset_convexHull ℝ D (Set.mem_range_self i)))
  obtain ⟨J,ft,a,z,nn,one,hz,bal⟩ := mem_convexHull_iff_exists_fintype.mp mem
  choose j hj using (show ∀ k, ∃ i, c - p i = z k from hz)
  let s := Finset.univ.filter (fun k => 0 < a k)
  have pos (i) (hi : i ∉ s) : a i = 0 := by
    simp [s] at hi
    exact le_antisymm hi (nn i)
  refine ⟨J,ft,j,s,a,?_,fun _ hi => (Finset.mem_filter.mp hi).2,?_⟩
  · by_contra bad
    have eq (i) : a i = 0 := pos _ (fun hi => bad ⟨_,hi⟩)
    simp [eq] at one
  rw [Finset.sum_subset (Finset.subset_univ s) (fun i _ hi => by rw [pos i hi,zero_smul])]
  simp_rw [hj,← map_smul]
  rw [← map_sum,bal,map_zero]

theorem balanced_support {ι : Type*} (w : ι → V) {s : Finset ι} {b : ι → ℝ}
    (hs : s.Nonempty) (hb : ∀ i ∈ s, 0 < b i) (he : ∑ i ∈ s, b i • w i = 0) :
    IsPositiveSpanning w ∨
      ∃ i : ι, ∃ t : Finset ι, t.card ≤ 2 ∧ LinearIndependent ℝ (fun j : t => w j.val) ∧
        ∃ a : ι → ℝ, (∀ j ∈ t, 0 < a j) ∧ ∑ j ∈ t, a j • w j = -w i := by
  classical
  by_cases top : wrenchFlat w s = ⊤
  · exact Or.inl (isPositiveSpanning_of_formClosure_subfamily w s
      (closure_of_full_balance w s b hb he top))
  obtain ⟨i,hi⟩ := hs
  obtain ⟨t,ts,ind,a,pa,bal⟩ := balance_on_span w s b hb he (neg_mem (in_wrenchFlat w hi))
  refine Or.inr ⟨i,t,?_,ind,a,pa,bal⟩
  have lt := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr top)
  have le := Submodule.finrank_mono (wrenchFlat_mono w ts)
  rw [wrenchFlat_rank ind] at le
  rw [finrank_top,show finrank ℝ V = 3 by simp [LeanSolid.Math.Vector]] at lt
  omega

theorem centered_closure {p n : Fin 7 → E} {c : E}
    (hf : IsFormClosure (fun j => spatialFinger (e c) (e (p j)) (e (n j)))) :
    IsFormClosure (fun j => spatialFinger 0 (e (p j)) (e (n j))) := by
  let H := (LinearMap.fst ℝ V V).prod ((LinearMap.snd ℝ V V) +
    (crossProduct (e c)).comp (LinearMap.fst ℝ V V))
  have eq (i) : H (spatialFinger (e c) (e (p i)) (e (n i))) =
      spatialFinger 0 (e (p i)) (e (n i)) := by
    change (e (n i),crossProduct (e (p i) - e c) (e (n i)) + crossProduct (e c) (e (n i))) =
      (_,crossProduct (e (p i) - 0) (e (n i)))
    rw [map_sub,LinearMap.sub_apply,sub_add_cancel,sub_zero]
  rintro ⟨f,m⟩
  obtain ⟨a,pa,bal⟩ := hf (f,m - crossProduct (e c) f)
  refine ⟨a,pa,?_⟩
  have he := congrArg H bal
  rw [Fintype.linearCombination_apply,map_sum,map_neg] at he
  simp_rw [map_smul,eq] at he
  have inv : H (f,m - crossProduct (e c) f) = (f,m) :=
    Prod.ext rfl (sub_add_cancel _ _)
  rw [inv] at he
  rwa [Fintype.linearCombination_apply]

variable {K : Set E} {A : E → E → Prop} {c : E}

theorem seven_of_balanced_moving {ι : Type*}
    (hc : IsClosed K) (h : ∀ x ∈ frontier K, HasLocalContactModel K A x)
    (rates : DenseRates (contactRays K A))
    (hp : IsPositiveSpanning (fun x : contactRays K A => x.val))
    (p : ι → E) (hi : ∀ i, IsolatedTouch K c (p i))
    (motion : ∀ i, ChangesRay (contactRays K A) (ballRay c (p i)))
    (off : ∀ i, ∃ d, IsolatedTouch K c d ∧ e (c-d) ∉ ℝ ∙ e (c-p i))
    {s : Finset ι} {b : ι → ℝ} (sn : s.Nonempty) (pb : ∀ i ∈ s, 0 < b i)
    (bal : ∑ i ∈ s, b i • e (c-p i) = 0) :
    ∃ q n : Fin 7 → E, (∀ j, q j ∈ frontier K ∧ A (q j) (n j)) ∧
      IsFormClosure (fun j => spatialFinger 0 (e (q j)) (e (n j))) := by
  classical
  let w := fun i => e (c-p i)
  have nz (i) : w i ≠ 0 := by
    unfold w
    rw [map_ne_zero_iff _ (e).injective,sub_ne_zero]
    exact dist_pos.mp (hi i).2.1
  rcases balanced_support w sn pb bal with span|⟨i,t,le,ind,a,pa,eq⟩
  · obtain ⟨j,m,hm,hg⟩ := seven_transverse span nz
    obtain ⟨q,n,legal,cl⟩ := realize_tilts hc h (p ∘ j) (fun i => hi _) m (by
      intro i
      rw [Function.comp_apply,← neg_sub c,map_neg,neg_dotProduct,show e (c-p (j i)) ⬝ᵥ m i = 0
        from hm i,neg_zero]) hg
    exact ⟨q,n,legal,centered_closure cl⟩
  have ne : t.card ≠ 0 := by
    intro z
    rw [Finset.card_eq_zero.mp z,Finset.sum_empty] at eq
    exact nz i (neg_eq_zero.mp eq.symm)
  rcases (show t.card = 1 ∨ t.card = 2 by omega) with one|two
  · obtain ⟨j,rfl⟩ := Finset.card_eq_one.mp one
    rw [Finset.sum_singleton] at eq
    have ray := contactRays_smul ((hi j).ray h) (pa _ (Finset.mem_singleton_self _))
    have ej : a j • ballRay c (p j) = -ballRay c (p i) := by
      rw [ballRay_center,ballRay_center]
      change (a j • w j,a j • crossProduct (e c) (w j)) = (-w i,-crossProduct (e c) (w i))
      rw [← map_smul (crossProduct (e c)),eq,map_neg]
    rw [ej] at ray
    obtain ⟨d,hd,od⟩ := off i
    have mn := (motion j).scale (pa _ (Finset.mem_singleton_self _))
    have pm := ((hi j).moment_patch hc h rates).scale (pa _ (Finset.mem_singleton_self _))
    rw [ej] at mn pm
    exact seven_of_dense_diameter hc h rates hp (hi i) hd
      (Or.inr ⟨motion i,_,(hi i).moment_patch hc h rates⟩) (Or.inr ⟨mn,_,pm⟩) ray od
  have dim := (wrenchFlat_rank ind).trans two
  obtain ⟨j,k,jk,rfl⟩ := Finset.card_eq_two.mp two
  rw [Finset.sum_insert (by simpa using jk),Finset.sum_singleton] at eq
  let u : Fin 3 → ι := ![j,k,i]
  apply seven_of_moving_triangle hc h rates hp (p ∘ u) ![a j,a k,1] (fun l => hi (u l))
    (fun l => motion (u l))
  · intro l
    fin_cases l
    · exact pa j (by simp)
    · exact pa k (by simp)
    exact one_pos
  · apply (e).injective
    rw [map_sum,map_zero,Fin.sum_univ_three,map_smul,map_smul,map_smul]
    change a j • w j + a k • w k + (1 : ℝ) • w i = 0
    rw [eq,one_smul,neg_add_cancel]
  intro l
  by_contra! bad
  have sub : wrenchFlat w {j,k} ≤ ℝ ∙ w (u l) := by
    apply span_le.mpr
    rintro _ ⟨z,hz,rfl⟩
    change z ∈ ({j,k} : Finset ι) at hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl
    · exact bad 0
    exact bad 1
  have hh := Submodule.finrank_mono sub
  rw [dim,finrank_span_singleton (nz _)] at hh
  omega

theorem IsolatedTouch.changes_of_symmetric {p : E} (hi : IsolatedTouch K c p)
    (motion : SymmetricRay (contactRays K A) (ballRay c p)) :
    ChangesRay (contactRays K A) (ballRay c p) := by
  apply motion.smooth.changes
  intro hz
  have eq : e (c-p) = 0 := congrArg Prod.fst hz
  rw [map_eq_zero_iff _ (e).injective,sub_eq_zero] at eq
  exact (dist_pos.mp hi.2.1) eq

theorem seven_of_balanced_dense {ι : Type*}
    (hc : IsClosed K) (h : ∀ x ∈ frontier K, HasLocalContactModel K A x)
    (rates : DenseRates (contactRays K A))
    (hp : IsPositiveSpanning (fun x : contactRays K A => x.val))
    (p : ι → E) (hi : ∀ i, IsolatedTouch K c (p i))
    (motion : ∀ i, SymmetricRay (contactRays K A) (ballRay c (p i)))
    (off : ∀ i, ∃ d, IsolatedTouch K c d ∧ e (c-d) ∉ ℝ ∙ e (c-p i))
    {s : Finset ι} {b : ι → ℝ} (sn : s.Nonempty) (pb : ∀ i ∈ s, 0 < b i)
    (bal : ∑ i ∈ s, b i • e (c-p i) = 0) :
    ∃ q n : Fin 7 → E, (∀ j, q j ∈ frontier K ∧ A (q j) (n j)) ∧
      IsFormClosure (fun j => spatialFinger 0 (e (q j)) (e (n j))) :=
  seven_of_balanced_moving hc h rates hp p hi
    (fun i => (hi i).changes_of_symmetric (motion i)) off sn pb bal

theorem seven_of_balanced_isolated {ι : Type*}
    (hc : IsClosed K) (h : ∀ x ∈ frontier K, HasLocalContactModel K A x)
    (hs : ∀ x ∈ contactRays K A, SymmetricRay (contactRays K A) x)
    (hp : IsPositiveSpanning (fun x : contactRays K A => x.val))
    (p : ι → E) (hi : ∀ i, IsolatedTouch K c (p i))
    (off : ∀ i, ∃ d, IsolatedTouch K c d ∧ e (c-d) ∉ ℝ ∙ e (c-p i))
    {s : Finset ι} {b : ι → ℝ} (sn : s.Nonempty) (pb : ∀ i ∈ s, 0 < b i)
    (bal : ∑ i ∈ s, b i • e (c-p i) = 0) :
    ∃ q n : Fin 7 → E, (∀ j, q j ∈ frontier K ∧ A (q j) (n j)) ∧
      IsFormClosure (fun j => spatialFinger 0 (e (q j)) (e (n j))) :=
  seven_of_balanced_dense hc h (denseRates_of_all hs) hp p hi (fun i => hs _ ((hi i).ray h))
    off sn pb bal

theorem off_radius_of_distinct (p : Fin 4 → E) (inj : Function.Injective p) (i : Fin 4)
    (same : ∀ j, dist c (p j) = dist c (p i)) (pos : 0 < dist c (p i)) :
    ∃ j, e (c-p j) ∉ ℝ ∙ e (c-p i) := by
  by_contra! all
  have side (j) (ne : j ≠ i) : c - p j = -(c - p i) := by
    obtain ⟨a,ha⟩ := mem_span_singleton.mp (all j)
    have eq : a • (c - p i) = c - p j := (e).injective (by rwa [map_smul])
    have mag := congrArg norm eq
    rw [norm_smul,← dist_eq_norm,← dist_eq_norm,same j,Real.norm_eq_abs] at mag
    have one : |a| = 1 := mul_right_cancel₀ pos.ne' (by rw [one_mul]; exact mag)
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp one with h|h
    · rw [h,one_smul] at eq
      exact (ne (inj (sub_right_inj.mp eq.symm))).elim
    rw [← eq,h,neg_one_smul]
  obtain ⟨j,k,hj,hk,ne⟩ := Finset.one_lt_card_iff.mp
    (show 1 < ((Finset.univ : Finset (Fin 4)).erase i).card by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin]; decide)
  exact ne (inj (sub_right_inj.mp ((side j (Finset.mem_erase.mp hj).1).trans
    (side k (Finset.mem_erase.mp hk).1).symm)))

/-- The open-hemisphere hypothesis allows zero balancing weights. The full legal
family is assumed positively spanning and admits symmetric normal rates. -/
theorem seven_of_four_moving (hc : IsClosed K)
    (h : ∀ x ∈ frontier K, HasLocalContactModel K A x)
    (rates : DenseRates (contactRays K A))
    (hp : IsPositiveSpanning (fun x : contactRays K A => x.val))
    (p : Fin 4 → E) (inj : Function.Injective p)
    (hi : ∀ i, IsolatedTouch K c (p i)) (same : ∀ i j, dist c (p i) = dist c (p j))
    (motion : ∀ i, ChangesRay (contactRays K A) (ballRay c (p i)))
    (weak : ¬ ∃ d : E, ∀ i, ⟪d,p i - c⟫ < 0) :
    ∃ q n : Fin 7 → E, (∀ j, q j ∈ frontier K ∧ A (q j) (n j)) ∧
      IsFormClosure (fun j => spatialFinger 0 (e (q j)) (e (n j))) := by
  obtain ⟨J,ft,j,s,a,sn,pa,bal⟩ := weak_contact_balance p c weak
  apply seven_of_balanced_moving hc h rates hp (p ∘ j) (fun i => hi (j i)) (fun i => motion (j i)) _ sn pa bal
  intro i
  obtain ⟨k,hk⟩ := off_radius_of_distinct p inj (j i) (fun l => same l _) (hi (j i)).2.1
  exact ⟨_,hi k,hk⟩


theorem seven_of_four_dense (hc : IsClosed K)
    (h : ∀ x ∈ frontier K, HasLocalContactModel K A x)
    (rates : DenseRates (contactRays K A))
    (hp : IsPositiveSpanning (fun x : contactRays K A => x.val))
    (p : Fin 4 → E) (inj : Function.Injective p)
    (hi : ∀ i, IsolatedTouch K c (p i)) (same : ∀ i j, dist c (p i) = dist c (p j))
    (motion : ∀ i, SymmetricRay (contactRays K A) (ballRay c (p i)))
    (weak : ¬ ∃ d : E, ∀ i, ⟪d,p i - c⟫ < 0) :
    ∃ q n : Fin 7 → E, (∀ j, q j ∈ frontier K ∧ A (q j) (n j)) ∧
      IsFormClosure (fun j => spatialFinger 0 (e (q j)) (e (n j))) :=
  seven_of_four_moving hc h rates hp p inj hi same
    (fun i => (hi i).changes_of_symmetric (motion i)) weak

theorem seven_of_four_weak (hc : IsClosed K)
    (h : ∀ x ∈ frontier K, HasLocalContactModel K A x)
    (hs : ∀ x ∈ contactRays K A, SymmetricRay (contactRays K A) x)
    (hp : IsPositiveSpanning (fun x : contactRays K A => x.val))
    (p : Fin 4 → E) (inj : Function.Injective p)
    (hi : ∀ i, IsolatedTouch K c (p i)) (same : ∀ i j, dist c (p i) = dist c (p j))
    (weak : ¬ ∃ d : E, ∀ i, ⟪d,p i - c⟫ < 0) :
    ∃ q n : Fin 7 → E, (∀ j, q j ∈ frontier K ∧ A (q j) (n j)) ∧
      IsFormClosure (fun j => spatialFinger 0 (e (q j)) (e (n j))) :=
  seven_of_four_dense hc h (denseRates_of_all hs) hp p inj hi same
    (fun i => hs _ ((hi i).ray h)) weak


end LeanSolid.RigidBody.Grasping
