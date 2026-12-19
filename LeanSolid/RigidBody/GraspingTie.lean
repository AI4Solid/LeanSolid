module

public import LeanSolid.RigidBody.GraspingBoth
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Two independent infinitesimal motions force a tie between replacement indices. -/
@[expose] public section
noncomputable section
namespace LeanSolid.RigidBody.Grasping

open LeanSolid.Math Filter Set Module Submodule
open scoped Topology

variable {ι : Type*} [Fintype ι]

theorem positive_max_tie (D : Submodule ℝ (ι → ℝ))
    (start : ∃ v ∈ D, ∃ j, 0 < v j)
    (move : ∀ i, ∃ w ∈ D, w i = 0 ∧ ∃ k, 0 < w k) :
    ∃ x ∈ D, ∃ i j, i ≠ j ∧ 0 < x i ∧ x i = x j ∧ ∀ k, x k ≤ x i := by
  classical
  obtain ⟨v,hv,l,hl⟩ := start
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ v ⟨l,Finset.mem_univ l⟩
  have hpos := hl.trans_le (hi l (Finset.mem_univ _))
  obtain ⟨w,hw,hwi,k,hk⟩ := move i
  let s := Finset.univ.filter (fun j => 0 < w j)
  let a := fun j => (v i - v j) / w j
  obtain ⟨j,hj,hmin⟩ := Finset.exists_min_image s a
    ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩⟩
  have hp := (Finset.mem_filter.mp hj).2
  have ha : 0 ≤ a j := div_nonneg (sub_nonneg.mpr (hi _ (Finset.mem_univ _))) hp.le
  have hij : i ≠ j := by rintro rfl; exact hp.ne' hwi
  refine ⟨v + a j • w,D.add_mem hv (D.smul_mem _ hw),i,j,hij,?_,?_,?_⟩
  · simpa [hwi] using hpos
  · change v i + a j * w i = v j + a j * w j
    rw [hwi,mul_zero,add_zero,show a j * w j = v i - v j from div_mul_cancel₀ _ hp.ne']
    ring
  intro m
  change v m + a j * w m ≤ v i + a j * w i
  rw [hwi,mul_zero,add_zero]
  rcases le_or_gt (w m) 0 with hm|hm
  · exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ha hm)).trans
      (hi _ (Finset.mem_univ _))
  have hb : a j * w m ≤ v i - v m := (le_div_iff₀ hm).mp
    (hmin m (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hm⟩))
  linarith

theorem tie_of_rank (D : Submodule ℝ (ι → ℝ)) (hd : 2 ≤ finrank ℝ D) :
    ∃ x ∈ D, ∃ i j, i ≠ j ∧ 0 < x i ∧ x i = x j ∧ ∀ k, x k ≤ x i := by
  classical
  have pos (B : Submodule ℝ (ι → ℝ)) (hb : 0 < finrank ℝ B) :
      ∃ w ∈ B, ∃ k, 0 < w k := by
    obtain ⟨w,hw,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (show B ≠ ⊥ by intro e; rw [e,finrank_bot] at hb; omega)
    obtain ⟨k,hk⟩ := Function.ne_iff.mp hn
    change w k ≠ 0 at hk
    rcases hk.lt_or_gt with h|h
    · exact ⟨-w,B.neg_mem hw,k,neg_pos.mpr h⟩
    exact ⟨w,hw,k,h⟩
  apply positive_max_tie D (pos D (by omega))
  intro i
  let f := (LinearMap.proj i : (ι → ℝ) →ₗ[ℝ] ℝ).comp D.subtype
  have hh := f.finrank_range_add_finrank_ker
  have hr := Submodule.finrank_le (LinearMap.range f)
  rw [finrank_self] at hr
  let B := (LinearMap.ker f).map D.subtype
  have he : finrank ℝ B = finrank ℝ (LinearMap.ker f) :=
    ((LinearMap.ker f).equivMapOfInjective D.subtype D.subtype_injective).finrank_eq.symm
  obtain ⟨w,⟨v,hv,rfl⟩,k,hk⟩ := pos B (by omega)
  exact ⟨v.val,v.property,hv,k,hk⟩

/-- A common maximizing index for two complementary weight systems forces a repeated
weight as soon as the normalized velocities have two independent directions. -/
theorem common_pivot_tie (D : Submodule ℝ (ι → ℝ)) (hd : 2 ≤ finrank ℝ D)
    (a : ι → ℝ)
    (pivot : ∀ x ∈ D, (∃ i, 0 < x i) → ∃ j, ∀ i,
      x i * a j ≤ x j * a i ∧ x i * (1 - a j) ≤ x j * (1 - a i)) :
    ∃ i j, i ≠ j ∧ a i = a j := by
  obtain ⟨x,hx,i,j,ne,hi,eq,hmax⟩ := tie_of_rank D hd
  obtain ⟨k,hk⟩ := pivot x hx ⟨i,hi⟩
  obtain ⟨u,v⟩ := hk i
  have ek : x k = x i := le_antisymm (hmax k) (by linarith)
  have he (l : ι) (hl : x l = x i) : a k = a l := by
    obtain ⟨r,s⟩ := hk l
    rw [hl,ek] at r s
    exact mul_left_cancel₀ hi.ne' (show x i * a k = x i * a l by linarith)
  exact ⟨i,j,ne,(he i rfl).symm.trans (he j eq.symm)⟩

def JointMaximum (a x : ι → ℝ) : Prop :=
  ∃ j, ∀ i, x i * a j ≤ x j * a i ∧ x i * (1 - a j) ≤ x j * (1 - a i)

theorem jointMaximum_closed (a : ι → ℝ) :
    IsClosed {x | JointMaximum a x} := by
  simp only [JointMaximum,ofPred_exists,ofPred_forall]
  apply isClosed_iUnion_of_finite
  intro j
  apply isClosed_iInter
  intro i
  rw [ofPred_and]
  exact (isClosed_le (by fun_prop) (by fun_prop)).inter (isClosed_le (by fun_prop) (by fun_prop))

theorem jointMaximum_velocity {a v : ι → ℝ} {p : ℝ → ι → ℝ}
    (hp : HasDerivAt p v 0) (hz : p 0 = 0)
    (hm : ∀ᶠ t in 𝓝[>] (0 : ℝ), (∃ i, 0 < p t i) → JointMaximum a (p t))
    (hv : ∃ i, 0 < v i) : JointMaximum a v := by
  obtain ⟨l,hl⟩ := hv
  have ht : Tendsto (slope p 0) (𝓝[>] (0 : ℝ)) (𝓝 v) :=
    (hasDerivAt_iff_tendsto_slope.mp hp).mono_left (nhdsWithin_mono _ (fun _ ht => ne_of_gt ht))
  have pos := ((continuous_apply l).tendsto v |>.comp ht).eventually (lt_mem_nhds hl)
  apply (jointMaximum_closed a).mem_of_tendsto ht
  filter_upwards [hm,pos,self_mem_nhdsWithin] with t h he hpos
  change 0 < t at hpos
  change 0 < slope p 0 t l at he
  rw [slope_def_module,sub_zero,hz,sub_zero,Pi.smul_apply,smul_eq_mul] at he
  obtain ⟨j,hj⟩ := h ⟨l,pos_of_mul_pos_right he (inv_pos.mpr hpos).le⟩
  refine ⟨j,fun i => ?_⟩
  rw [slope_def_module,sub_zero,hz,sub_zero,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
  simp only [mul_assoc]
  exact ⟨mul_le_mul_of_nonneg_left (hj i).1 (inv_pos.mpr hpos).le,
    mul_le_mul_of_nonneg_left (hj i).2 (inv_pos.mpr hpos).le⟩

theorem jointMaximum_rank_bound (D : Submodule ℝ (ι → ℝ)) {a : ι → ℝ}
    (ha : Function.Injective a)
    (motion : ∀ v ∈ D, ∃ p : ℝ → ι → ℝ, HasDerivAt p v 0 ∧ p 0 = 0 ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ), (∃ i, 0 < p t i) → JointMaximum a (p t)) :
    finrank ℝ D ≤ 1 := by
  by_contra! h
  obtain ⟨i,j,ne,eq⟩ := common_pivot_tie D h a (by
    intro v hv
    obtain ⟨p,hp,hz,hm⟩ := motion v hv
    exact jointMaximum_velocity hp hz hm)
  exact ne (ha eq)

end LeanSolid.RigidBody.Grasping
