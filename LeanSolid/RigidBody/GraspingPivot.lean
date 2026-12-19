module

public import LeanSolid.RigidBody.GraspingFrame
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear

/-! A fixed pivot near a ray exposed by opposite-load tests. -/
@[expose] public section
noncomputable section
namespace LeanSolid.RigidBody.Grasping

open LeanSolid.Math Filter Set Module Submodule
open scoped Topology

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {ι : Type*} {w : ι → W} {t : Finset ι} {S : Set W} {P : Submodule ℝ W}

theorem test_nonnegative {x : W} (hx : x ∈ TestCone S P)
    (g k : W →L[ℝ] ℝ) (ht : ∀ a : ℝ, 0 < a → OppositeTest S P (k + a • g)) :
    0 ≤ k x := by
  have hh : Continuous (fun a : ℝ => k x + a * g x) := by fun_prop
  have he := (hh.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have hl := ge_of_tendsto he (show ∀ᶠ a : ℝ in 𝓝[>] 0, 0 ≤ k x + a * g x from
    (eventually_mem_set.mpr self_mem_nhdsWithin).mono fun a ha => hx _ (ht a ha))
  simpa using hl

def PivotTest (S : Set W) (P : Submodule ℝ W) (w : ι → W)
    (t : Finset ι) (j : t) (u : W) : Prop :=
  ∀ k : W →L[ℝ] ℝ, 0 < k u → (∀ i : t, i ≠ j → 0 < k (w i.val)) → OppositeTest S P k

theorem PivotTest.bound {j : t} {u x : W} (hp : PivotTest S P w t j u)
    (hx : x ∈ TestCone S P) (g : W →L[ℝ] ℝ)
    (hg : ∀ i : t, 0 < g (w i.val)) (hu : 0 < g u)
    (F : W →L[ℝ] ℝ) (hf : ∀ i : t, i ≠ j → F (w i.val) = 0)
    (k : W →L[ℝ] ℝ) (hk : ∀ i : t, 0 ≤ k (w i.val)) (hpos : 0 ≤ F u) :
    k u * F x ≤ F u * k x := by
  let l := F u • k - k u • F
  apply sub_nonneg.mp
  change 0 ≤ l x
  apply test_nonnegative hx g l
  intro a ha
  apply hp
  · change 0 < F u * k u - k u * F u + a * g u
    rw [mul_comm (F u),sub_self,zero_add]
    exact mul_pos ha hu
  intro i hi
  change 0 < F u * k (w i.val) - k u * F (w i.val) + a * g (w i.val)
  rw [hf i hi,mul_zero,sub_zero]
  exact add_pos_of_nonneg_of_pos (mul_nonneg hpos (hk i)) (mul_pos ha (hg i))

theorem PivotTest.positive {j : t} {u x : W} (hp : PivotTest S P w t j u)
    (hx : x ∈ TestCone S P) (g : W →L[ℝ] ℝ)
    (hg : ∀ i : t, 0 < g (w i.val)) (hu : 0 < g u)
    (F : W →L[ℝ] ℝ) (hf : ∀ i : t, i ≠ j → F (w i.val) = 0)
    (hpos : 0 < F x) : 0 < F u := by
  by_contra! hn
  have hh : 0 ≤ (-F) x := by
    apply test_nonnegative hx g
    intro a ha
    apply hp
    · change 0 < -F u + a * g u
      exact add_pos_of_nonneg_of_pos (neg_nonneg.mpr hn) (mul_pos ha hu)
    intro i hi
    change 0 < -F (w i.val) + a * g (w i.val)
    rw [hf i hi,neg_zero,zero_add]
    exact mul_pos ha (hg i)
  exact hpos.not_ge (neg_nonneg.mp hh)

variable {F : t → W →L[ℝ] ℝ} {z q : W}

theorem fixed_pivot {j : t} (hz : z ∈ TestCone S P) (hq : q ∈ TestCone S P)
    (h₀ : ∀ i j : t, i ≠ j → F i (w j.val) = 0)
    (hF : ∀ i j : t, 0 ≤ F i (w j.val))
    (hpos : ∀ j, 0 < F j z ∨ 0 < F j q)
    (hd : ∀ i j : t, i ≠ j → F i z ≠ 0 → F i z * F j q ≠ F j z * F i q)
    (g : W →L[ℝ] ℝ) (hg : ∀ i : t, 0 < g (w i.val)) (hg' : 0 < g z)
    (hp : PivotTest S P w t j z) :
    0 < F j z ∧ ∀ᶠ u in 𝓝 z, ∀ i : t, PivotTest S P w t i u → i = j := by
  have hj : 0 < F j z := by
    rcases hpos j with h|h
    · exact h
    exact hp.positive hq g hg hg' _ (fun i hi => h₀ _ i hi.symm) h
  refine ⟨hj,eventually_all.mpr ?_⟩
  intro i
  by_cases he : i = j
  · exact Eventually.of_forall fun _ _ => he
  have hle := hp.bound hq g hg hg' _ (fun k hk => h₀ _ k hk.symm) _ (hF i) hj.le
  have hlt : F i z * F j q < F j z * F i q :=
    lt_of_le_of_ne hle (Ne.symm (hd j i (Ne.symm he) hj.ne'))
  have ho : ∀ᶠ u in 𝓝 z, F i u * F j q < F j u * F i q :=
    ((F i).continuous.mul continuous_const).continuousAt.eventually_lt
      ((F j).continuous.mul continuous_const).continuousAt hlt
  filter_upwards [ho,(g.continuous.tendsto z).eventually (lt_mem_nhds hg')] with u hu hgu
  intro hi
  have hpi : 0 < F i u := by
    rcases hpos i with h|h
    · exact hi.positive hz g hg hgu _ (fun k hk => h₀ _ k hk.symm) h
    exact hi.positive hq g hg hgu _ (fun k hk => h₀ _ k hk.symm) h
  exact (hu.not_ge (hi.bound hq g hg hgu _ (fun k hk => h₀ _ k hk.symm) _ (hF j) hpi.le)).elim

theorem fixed_pivot_no_motion {j : t} (hz : z ∈ TestCone S P)
    (h₀ : ∀ i : t, i ≠ j → F j (w i.val) = 0)
    (g : W →L[ℝ] ℝ) (hg : ∀ i : t, 0 < g (w i.val)) (hg' : 0 < g z)
    (hj : 0 < F j z)
    (hp : ∀ᶠ u in 𝓝 z, u ∈ S → PivotTest S P w t j u) : ¬ ChangesRay S z := by
  rintro ⟨p,v,hv,hz',hm,hn⟩
  let D : W →L[ℝ] W := F j z • ContinuousLinearMap.id ℝ W - (F j).smulRight z
  have ht : Tendsto p (𝓝 0) (𝓝 z) := hz' ▸ hv.continuousAt.tendsto
  have eq : D v = 0 := by
    apply zero_velocity_of_open_max (D.hasFDerivAt.comp_hasDerivAt 0 hv) g
    have ho : ∀ᶠ k : W →L[ℝ] ℝ in 𝓝 g, ∀ i : t, 0 < k (w i.val) := by
      apply eventually_all.mpr
      intro i
      have hc : Continuous (fun k : W →L[ℝ] ℝ => k (w i.val)) := by fun_prop
      exact (hc.tendsto g).eventually (lt_mem_nhds (hg i))
    filter_upwards [ho] with k hk
    filter_upwards [ht.eventually hp,hm,ht.eventually ((g.continuous.tendsto z).eventually
      (lt_mem_nhds hg'))] with a ha hm' ha'
    have htest := ha hm'
    have hpos := htest.positive hz g hg ha' _ h₀ hj
    have hh := htest.bound hz g hg ha' _ h₀ k (fun i => (hk i).le) hpos.le
    change k (F j z • p a - F j (p a) • z) ≤ k (D (p 0))
    rw [hz',show D z = 0 from sub_self _,map_zero,map_sub,map_smul,map_smul,
      smul_eq_mul,smul_eq_mul,sub_nonpos,mul_comm (F j z)]
    exact hh
  apply hn
  apply (Submodule.smul_mem_iff _ hj.ne').mp
  change F j z • v - F j v • z = 0 at eq
  rw [sub_eq_zero.mp eq]
  exact Submodule.smul_mem _ _ (mem_span_singleton_self _)

end LeanSolid.RigidBody.Grasping
