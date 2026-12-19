module

public import LeanSolid.RigidBody.GraspingVelocity
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! A second exchange near the opposite contact forces two equal ratios. -/
@[expose] public section
noncomputable section
namespace LeanSolid.RigidBody.Grasping

open LeanSolid.Math Filter Set Module Submodule
open scoped Topology

local notation "V" => Vector 3
local notation "W" => SpatialWrench



variable {ι : Type*} {S : Set W} {P : Submodule ℝ W} {t : Finset ι}
  {w : ι → W} {x q r : W}

theorem joint_of_pivot {F : t → W →L[ℝ] ℝ} {j i : t}
    (hq : q ∈ TestCone S P) (hr : r ∈ TestCone S P)
    (hs : ∀ l, 0 < F l q + F l r)
    (hf : ∀ l k : t, l ≠ k → F l (w k.val) = 0)
    (hn : ∀ l k : t, 0 ≤ F l (w k.val))
    (hx : F i x < 0) (hp : PivotTest S P w t j x)
    (g : W →L[ℝ] ℝ) (hg : ∀ k : t, 0 < g (w k.val)) (gx : 0 < g x) :
    JointMaximum (fun l : {l : t // l ≠ i} => F l.val q / (F l.val q + F l.val r))
      (fun l => F l.val x / (F l.val q + F l.val r)) := by
  have pos : 0 < F j x := by
    apply hp.positive (x:=q+r) _ g hg gx _ (fun k e => hf j k e.symm)
    · rw [map_add]; exact hs j
    intro k hk
    rw [map_add]
    exact add_nonneg (hq k hk) (hr k hk)
  have ne : j ≠ i := fun e => hx.not_ge (e ▸ pos.le)
  refine ⟨⟨j,ne⟩,?_⟩
  intro l
  have bound (z) (hz : z ∈ TestCone S P) :=
    hp.bound hz g hg gx (F j) (fun k e => hf j k e.symm) (F l.val) (hn _) pos.le
  have eq (a : t) : 1 - F a q / (F a q + F a r) = F a r / (F a q + F a r) := by
    rw [one_sub_div (hs a).ne',add_sub_cancel_left]
  dsimp only
  rw [eq j,eq l.val]
  constructor
  · rw [div_mul_div_comm,div_mul_div_comm,mul_comm (F j q + F j r)]
    exact div_le_div_of_nonneg_right (bound _ hq) (mul_pos (hs _) (hs _)).le
  rw [div_mul_div_comm,div_mul_div_comm,mul_comm (F j q + F j r)]
  exact div_le_div_of_nonneg_right (bound _ hr) (mul_pos (hs _) (hs _)).le

theorem equal_ratio_of_opposite {F : t → W →L[ℝ] ℝ} (i : t)
    (hx : x = w i.val) (hm : RayAccess S (-x)) (rank : finrank ℝ (contactGerm S (-x)) = 4) (hneg : -x ∈ S)
    (hq : q ∈ TestCone S P) (hr : r ∈ TestCone S P)
    (hs : ∀ l, 0 < F l q + F l r)
    (hf : ∀ l k : t, l ≠ k → F l (w k.val) = 0)
    (hu : ∀ l : t, F l (w l.val) = 1)
    (rep : ∀ y ∈ contactGerm S (-x), ∑ l : t, F l y • w l.val = y)
    (pivot : ∀ᶠ y in 𝓝 (-x), y ∈ S → ∀ g : W →L[ℝ] ℝ,
      0 < g y → (∀ k : t, 0 < g (w k.val)) → ∃ j : t, PivotTest S P w t j y) :
    ∃ l k : t, l ≠ i ∧ k ≠ i ∧ l ≠ k ∧ F l q * F k r = F k q * F l r := by
  classical
  by_contra! bad
  let J := {l : t // l ≠ i}
  let a : J → ℝ := fun l => F l.val q / (F l.val q + F l.val r)
  let L : W →L[ℝ] (J → ℝ) := ContinuousLinearMap.pi fun l : J =>
    (F l.val q + F l.val r)⁻¹ • F l.val
  have ev (v : W) (l : J) : L v l = F l.val v / (F l.val q + F l.val r) := by
    change (F l.val q + F l.val r)⁻¹ * F l.val v = _
    rw [div_eq_inv_mul]
  have inj : Function.Injective a := by
    intro l k eq
    apply Subtype.ext
    by_contra ne
    have he := (div_eq_div_iff (hs l.val).ne' (hs k.val).ne').mp eq
    exact bad _ _ l.property k.property ne (by linarith)
  have zero : L (-x) = 0 := by
    ext l
    rw [ev,hx,map_neg,hf _ _ l.property,neg_zero,zero_div]
    rfl
  have ker (v) (hv : v ∈ contactGerm S (-x)) (h : L v = 0) : v ∈ ℝ ∙ (-x) := by
    have eq : v = F i v • w i.val := by
      refine (rep v hv).symm.trans (Finset.sum_eq_single i ?_ ?_)
      · intro l _ ne
        have hl := congrFun h (⟨l,ne⟩ : J)
        rw [ev] at hl
        have hzero : F l v = 0 := (div_eq_zero_iff.mp hl).resolve_right (hs l).ne'
        rw [hzero,zero_smul]
      simp
    rw [eq,hx]
    exact Submodule.smul_mem _ _ (neg_mem_iff.mp (mem_span_singleton_self _))
  apply hm.no_joint_maximum rank hneg L zero ker inj
  have hi : F i (-x) < 0 := by rw [hx,map_neg,hu]; norm_num
  filter_upwards [pivot,((F i).continuous.tendsto (-x)).eventually (gt_mem_nhds hi)]
    with y hy yi sy pos
  obtain ⟨l,hl⟩ := pos
  rw [ev] at hl
  have hp : 0 < F l.val y := by simpa using (lt_div_iff₀ (hs l.val)).mp hl
  have nn (j k : t) : 0 ≤ F j (w k.val) := by
    by_cases e : j = k
    · rw [e,hu]; norm_num
    rw [hf _ _ e]
  let g := ∑ j : t, F j
  have hg (k : t) : 0 < g (w k.val) := by
    simp only [g,sum_apply]
    exact Finset.sum_pos' (fun j _ => nn j k)
      ⟨k,Finset.mem_univ _,by rw [hu]; norm_num⟩
  have ct : Continuous (fun b : ℝ => F l.val y + b * g y) := by fun_prop
  have near := (ct.tendsto 0).eventually (lt_mem_nhds (by simpa using hp))
  obtain ⟨b,hb,bp⟩ := ((near.filter_mono (nhdsWithin_le_nhds (s:=Ioi 0))).and
    self_mem_nhdsWithin).exists
  have good (k : t) : 0 < (F l.val + b • g) (w k.val) :=
    add_pos_of_nonneg_of_pos (nn _ _) (mul_pos bp (hg k))
  obtain ⟨j,hj⟩ := hy sy _ hb good
  rw [show L y = fun k : J => F k.val y / (F k.val q + F k.val r) from funext (ev y)]
  exact joint_of_pivot hq hr hs hf nn yi hj _ good hb

theorem unique_first_pivot {F : t → W →L[ℝ] ℝ} {i j : t}
    (hq : q ∈ TestCone S P) (hr : r ∈ TestCone S P)
    (hs : ∀ l, 0 < F l q + F l r)
    (hf : ∀ l k : t, l ≠ k → F l (w k.val) = 0)
    (hn : ∀ l k : t, 0 ≤ F l (w k.val))
    (hd : ∀ l k : t, l ≠ k → F l q * F k r ≠ F k q * F l r)
    (g : W →L[ℝ] ℝ) (hg : ∀ k : t, 0 < g (w k.val)) (gx : 0 < g x)
    (hi : PivotTest S P w t i x) (hj : PivotTest S P w t j x) : i = j := by
  have pos (l : t) (h : PivotTest S P w t l x) : 0 < F l x := by
    apply h.positive (x:=q+r) _ g hg gx _ (fun k e => hf l k e.symm)
    · rw [map_add]; exact hs l
    intro k hk
    rw [map_add]
    exact add_nonneg (hq k hk) (hr k hk)
  have eq (z) (hz : z ∈ TestCone S P) : F j x * F i z = F i x * F j z :=
    le_antisymm (hi.bound hz g hg gx _ (fun k e => hf i k e.symm) _ (hn j) (pos i hi).le)
      (hj.bound hz g hg gx _ (fun k e => hf j k e.symm) _ (hn i) (pos j hj).le)
  by_contra ne
  apply hd i j ne
  apply mul_left_cancel₀ (pos j hj).ne'
  rw [← mul_assoc,eq q hq,mul_comm (F j q) (F i r),← mul_assoc,eq r hr]
  ring

theorem positive_after_pivot {F : t → W →L[ℝ] ℝ} {j : t}
    (hq : q ∈ TestCone S P) (hr : r ∈ TestCone S P)
    (hs : ∀ l, 0 < F l q + F l r)
    (hf : ∀ l k : t, l ≠ k → F l (w k.val) = 0)
    (hn : ∀ l k : t, 0 ≤ F l (w k.val))
    (hd : ∀ l k : t, l ≠ k → F l q * F k r ≠ F k q * F l r)
    (g : W →L[ℝ] ℝ) (hg : ∀ k : t, 0 < g (w k.val)) (gx : 0 < g x)
    (hj : PivotTest S P w t j x) :
    0 < F j x ∧ ∀ l : t, l ≠ j →
      F l x * (F j q + F j r) < F j x * (F l q + F l r) := by
  have pos : 0 < F j x := by
    apply hj.positive (x:=q+r) _ g hg gx _ (fun k e => hf j k e.symm)
    · rw [map_add]; exact hs j
    intro k hk
    rw [map_add]
    exact add_nonneg (hq k hk) (hr k hk)
  refine ⟨pos,?_⟩
  intro l ne
  have bound (z) (hz : z ∈ TestCone S P) :=
    hj.bound hz g hg gx _ (fun k e => hf j k e.symm) _ (hn l) pos.le
  rw [mul_add,mul_add]
  by_contra! bad
  have eq₁ : F j x * F l q = F l x * F j q := by linarith [bound q hq,bound r hr]
  have eq₂ : F j x * F l r = F l x * F j r := by linarith [bound q hq,bound r hr]
  apply hd l j ne
  apply mul_left_cancel₀ pos.ne'
  rw [← mul_assoc,eq₁,mul_comm (F j q) (F l r),← mul_assoc,eq₂]
  ring

end LeanSolid.RigidBody.Grasping
