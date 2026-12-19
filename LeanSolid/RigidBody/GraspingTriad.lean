module

public import LeanSolid.RigidBody.GraspingDense

/-! Seven legal contacts from an isolated balanced triangle of radii. -/
@[expose] public section
noncomputable section
namespace LeanSolid.RigidBody.Grasping

open LeanSolid.Math Filter Set Module Submodule
open scoped Topology

local notation "V" => Vector 3
local notation "W" => SpatialWrench
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "e" => EuclideanSpace.equiv (Fin 3) ℝ

variable {K : Set E} {A : E → E → Prop} {c : E}

theorem SymmetricRay.smooth {S : Set W} {x : W} (hx : SymmetricRay S x) :
    SmoothRay S x := by
  obtain ⟨p,n,hn,rfl,D,_,hh⟩ := hx
  refine ⟨p,n,hn,rfl,?_⟩
  intro v hv
  obtain ⟨a,b,ha,hb,da,db,hm⟩ := hh v hv
  exact ⟨a,b,D v,ha,hb,da,db,hm⟩

theorem contactRays_smul {x : W} (hx : x ∈ contactRays K A) {a : ℝ} (ha : 0 < a) :
    a • x ∈ contactRays K A := by
  obtain ⟨p,n,hp,⟨b,hb,hn⟩,rfl⟩ := hx
  refine ⟨p,a • n,hp,⟨b/a,div_pos hb ha,?_⟩,?_⟩
  · rwa [smul_smul,div_mul_cancel₀ _ ha.ne']
  simp [spatialFinger,torque,map_smul]

theorem germ_unscale {x : W} {T : Submodule ℝ W} {a : ℝ} (ha : 0 < a)
    (hl : contactGerm (contactRays K A) (a • x) ≤ T) :
    contactGerm (contactRays K A) x ≤ T := by
  apply contactGerm_le
  have hc : Continuous (fun y : W => a • y) := by fun_prop
  filter_upwards [(hc.tendsto x).eventually (eventually_contactGerm (contactRays K A) _)]
    with y hy hs
  exact (Submodule.smul_mem_iff _ ha.ne').mp (hl (hy (contactRays_smul hs ha)))

theorem SymmetricRay.scale {x : W} (h : SymmetricRay (contactRays K A) x)
    {r : ℝ} (hr : 0 < r) : SymmetricRay (contactRays K A) (r • x) := by
  obtain ⟨p,n,hn,rfl,D,sym,motion⟩ := h
  refine ⟨p,r • n,smul_ne_zero hr.ne' hn,?_,fun v => r • D v,?_,?_⟩
  · rw [map_smul]; rfl
  · intro u v hu hv
    rw [smul_dotProduct] at hu hv
    rw [smul_dotProduct,smul_dotProduct,sym _ _ ((mul_eq_zero.mp hu).resolve_left hr.ne')
      ((mul_eq_zero.mp hv).resolve_left hr.ne')]
  intro v hv
  rw [smul_dotProduct] at hv
  obtain ⟨a,b,ha,hb,da,db,hm⟩ := motion v ((mul_eq_zero.mp hv).resolve_left hr.ne')
  refine ⟨a,fun t => r • b t,ha,by simp [hb],da,(r • ContinuousLinearMap.id ℝ V).hasFDerivAt.comp_hasDerivAt 0 db,?_⟩
  filter_upwards [hm] with t ht
  rw [map_smul]
  exact contactRays_smul ht hr

theorem seven_of_dense_triangle (hc : IsClosed K)
    (h : ∀ x ∈ frontier K, HasLocalContactModel K A x)
    (rates : DenseRates (contactRays K A))
    (hp : IsPositiveSpanning (fun x : contactRays K A => x.val))
    (p : Fin 3 → E) (b : Fin 3 → ℝ) (hi : ∀ i, IsolatedTouch K c (p i))
    (hs : ∀ i, SymmetricRay (contactRays K A) (ballRay c (p i)))
    (hb : ∀ i, 0 < b i) (he : ∑ i, b i • (c-p i) = 0)
    (hd : ∀ j, ∃ i, e (c-p i) ∉ ℝ ∙ e (c-p j)) :
    ∃ q n : Fin 7 → E, (∀ j, q j ∈ frontier K ∧ A (q j) (n j)) ∧
      IsFormClosure (fun j => spatialFinger 0 (e (q j)) (e (n j))) := by
  apply SevenAvailable.realize (S := contactRays K A) _ (Subset.refl _)
  by_contra hn
  obtain ⟨T,ht,⟨u,_,eq⟩,sep,tri⟩ := rates.spans.smooth_triples hp hn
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
  have all (i) : w i ∈ T := by
    have hh (j k) (eq : w i + w j + w k = 0) :=
      tri _ _ _ (hw i) (hw j) (hw k) (nz i) (nz j) (nz k) eq ((hs i).scale (hb i)).smooth
    rw [Fin.sum_univ_three] at bal
    fin_cases i
    · exact hh 1 2 bal
    · exact hh 0 2 (by change w 1 + w 0 + w 2 = 0; rwa [add_comm (w 1)])
    · exact hh 0 1 (by change w 2 + w 0 + w 1 = 0; rw [add_assoc,add_comm]; exact bal)
  obtain ⟨j,hj⟩ : ∃ j, contactGerm (contactRays K A) (w j) ≤ T := by
    by_contra! hh
    obtain ⟨k,hk,hk'⟩ := sep _ ⟨hw 0,hh 0⟩ (nz 0) (((hs 0).scale (hb 0)).smooth.changes (nz 0))
    have eq := congrArg k bal
    rw [map_sum,map_zero] at eq
    exact (Finset.sum_neg' (fun i _ => hk' _ ⟨hw i,hh i⟩) ⟨0,Finset.mem_univ _,hk⟩).ne eq
  have hh := locallyConfined_of_germ_le (germ_unscale (hb j) hj)
  obtain ⟨i,hi'⟩ := hd j
  have hmem : ballRay c (p i) ∈ T := (Submodule.smul_mem_iff T (hb i).ne').mp (all i)
  rw [ballRay_center] at hmem
  rw [← eq] at hmem ht hh
  exact hi' (rates.radial_unique (hn' j) ht.le ((hi j).pencil_le_split hc h hh) hmem)


theorem seven_of_isolated_triangle (hc : IsClosed K)
    (h : ∀ x ∈ frontier K, HasLocalContactModel K A x)
    (hs : ∀ x ∈ contactRays K A, SymmetricRay (contactRays K A) x)
    (hp : IsPositiveSpanning (fun x : contactRays K A => x.val))
    (p : Fin 3 → E) (b : Fin 3 → ℝ) (hi : ∀ i, IsolatedTouch K c (p i))
    (hb : ∀ i, 0 < b i) (he : ∑ i, b i • (c-p i) = 0)
    (hd : ∀ j, ∃ i, e (c-p i) ∉ ℝ ∙ e (c-p j)) :
    ∃ q n : Fin 7 → E, (∀ j, q j ∈ frontier K ∧ A (q j) (n j)) ∧
      IsFormClosure (fun j => spatialFinger 0 (e (q j)) (e (n j))) :=
  seven_of_dense_triangle hc h (denseRates_of_all hs) hp p b hi
    (fun i => hs _ ((hi i).ray h)) hb he hd

end LeanSolid.RigidBody.Grasping
