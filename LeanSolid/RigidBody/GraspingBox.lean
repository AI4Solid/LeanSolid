module

public import LeanSolid.RigidBody.GraspingPolySeven
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The open-hemisphere condition in Theorem 3 does not imply
positive spanning of the insphere directions, even on a compact solid
with connected boundary and no axis of symmetry. -/
@[expose] public section
noncomputable section
namespace LeanSolid.RigidBody.Grasping

open LeanSolid.Math Filter Set Metric Module
open scoped Topology RealInnerProductSpace
local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "u" => EuclideanSpace.single

def boxWidth (i : Fin 3) : ℝ := if i = 2 then 2 else 1
def longBox : Set V := {x | ∀ i, |x i| ≤ boxWidth i}

theorem box_one (i) : 1 ≤ boxWidth i := by unfold boxWidth; split <;> norm_num

theorem box_ball : closedBall (0 : V) 1 ⊆ longBox := by
  intro x hx i
  have hn : ‖x‖ ≤ 1 := by simpa using hx
  exact (show |x i| ≤ ‖x‖ from PiLp.norm_apply_le x i).trans (hn.trans (box_one i))

theorem box_compact : IsCompact longBox := by
  have hc : IsClosed longBox := by
    unfold longBox
    rw [ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const
  apply (isCompact_closedBall (0 : V) 4).of_isClosed_subset hc
  intro x hx
  have h (i) : x i ^ 2 ≤ 4 := by
    have hle : |x i| ≤ 2 := (hx i).trans (by unfold boxWidth; split <;> norm_num)
    nlinarith [sq_abs (x i),abs_nonneg (x i)]
  rw [mem_closedBall,dist_zero_right]
  apply le_of_sq_le_sq _ (by norm_num)
  rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_succ,Fin.sum_univ_two]
  norm_num
  linarith [h 0,h (Fin.succ (0 : Fin 2)),h (Fin.succ (1 : Fin 2))]

theorem box_solid : IsConnected (frontier longBox) ∧ closure (interior longBox) = longBox := by
  have hv : Convex ℝ longBox := by
    intro x hx y hy a b ha hb hab i
    simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb]
    exact (add_le_add (mul_le_mul_of_nonneg_left (hx i) ha)
      (mul_le_mul_of_nonneg_left (hy i) hb)).trans (by rw [← add_mul,hab,one_mul])
  have hi : (interior longBox).Nonempty :=
    ⟨0,interior_maximal (ball_subset_closedBall.trans box_ball) isOpen_ball (mem_ball_self one_pos)⟩
  refine ⟨?_,(hv.closure_interior_eq_closure_of_nonempty_interior hi).trans
    box_compact.isClosed.closure_eq⟩
  obtain ⟨g,_,_,hg⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall hv hi box_compact.isBounded
  have hr : 1 < Module.finrank ℝ V := by simp
  have hs := isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank hr) (0 : V) zero_le_one
  rw [← hg] at hs
  simpa using hs.image g.symm g.symm.continuous.continuousOn

theorem box_active {x : V} (hx : x ∈ frontier longBox) : ∃ i, |x i| = boxWidth i := by
  by_contra! hn
  apply hx.2
  rw [mem_interior_iff_mem_nhds]
  change ∀ᶠ y in 𝓝 x, ∀ i, |y i| ≤ boxWidth i
  apply eventually_all.mpr
  intro i
  have ht : Continuous (fun y : V => |y i|) := by fun_prop
  exact ht.continuousAt.eventually (ge_mem_nhds
    (lt_of_le_of_ne (box_compact.isClosed.frontier_subset hx i) (hn i)))

theorem box_flat {x : V} {i : Fin 3} (hx : |x i| = boxWidth i)
    (hh : ∀ j, j ≠ i → |x j| < boxWidth j) :
    ∃ s : ℝ, |s| = 1 ∧ FlatAt longBox x (u i s) := by
  have he : ∀ᶠ y in 𝓝 x, ∀ j, j ≠ i → |y j| ≤ boxWidth j := by
    apply eventually_all.mpr
    intro j
    by_cases h : j = i
    · exact Eventually.of_forall fun _ h' => (h' h).elim
    have ht : Continuous (fun y : V => |y j|) := by fun_prop
    filter_upwards [ht.continuousAt.eventually (ge_mem_nhds (hh j h))] with y hy
    exact fun _ => hy
  have hloc : ∀ᶠ y in 𝓝 x, y ∈ longBox ↔ |y i| ≤ boxWidth i := by
    filter_upwards [he] with y hy
    exact ⟨fun h => h i,fun h j => if he : j = i then he.symm ▸ h else hy j he⟩
  have ht : Continuous (fun y : V => y i) := by fun_prop
  rcases le_total 0 (x i) with hs|hs
  · rw [abs_of_nonneg hs] at hx
    refine ⟨-1,by simp,by simp [EuclideanSpace.single,PiLp.norm_single],?_⟩
    filter_upwards [hloc,ht.continuousAt.eventually
      (le_mem_nhds (show 0 < x i by linarith [box_one i]))] with y hy hy'
    simpa [EuclideanSpace.inner_single_left,abs_of_nonneg hy',hx] using hy
  · rw [abs_of_nonpos hs] at hx
    refine ⟨1,by simp,by simp [EuclideanSpace.single,PiLp.norm_single],?_⟩
    filter_upwards [hloc,ht.continuousAt.eventually
      (ge_mem_nhds (show x i < 0 by linarith [box_one i]))] with y hy hy'
    simp [EuclideanSpace.inner_single_left,hy,abs_of_nonpos hy',← hx]

def boxSigns : Finset ℝ := {-1,1}

theorem box_sign {x : ℝ} (hx : |x| = 1) : x ∈ boxSigns := by
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h] at hx; simp [boxSigns,hx]
  · rw [abs_of_nonpos h] at hx; simp [boxSigns,show x = -1 by linarith]

def boxNormals : Finset V :=
  (Finset.univ ×ˢ boxSigns).image fun a : Fin 3 × ℝ => u a.1 a.2

def boxEdges : Finset (V × V) :=
  (Finset.univ ×ˢ (Finset.univ ×ˢ (Finset.univ ×ˢ (boxSigns ×ˢ boxSigns)))).image
    fun a : Fin 3 × Fin 3 × Fin 3 × ℝ × ℝ =>
      (u a.1 (a.2.2.2.1 * boxWidth a.1) + u a.2.1 (a.2.2.2.2 * boxWidth a.2.1),u a.2.2.1 1)

theorem box_factor {x : ℝ} {i} (hx : |x| = boxWidth i) :
    ∃ a ∈ boxSigns, a * boxWidth i = x := by
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h] at hx; exact ⟨1,by simp [boxSigns],by linarith⟩
  · rw [abs_of_nonpos h] at hx; exact ⟨-1,by simp [boxSigns],by linarith⟩

def boxSurface : PolySurface longBox where
  solid := box_solid.2
  normals := boxNormals
  edges := boxEdges
  cover := by
    intro p hp
    obtain ⟨i,hi⟩ := box_active hp
    by_cases h : ∀ j, j ≠ i → |p j| < boxWidth j
    · obtain ⟨s,hs,hf⟩ := box_flat hi h
      exact Or.inl ⟨_,Finset.mem_image.mpr ⟨(i,s),Finset.mem_product.mpr
        ⟨Finset.mem_univ _,box_sign hs⟩,rfl⟩,hf⟩
    push Not at h
    obtain ⟨j,hj,hj'⟩ := h
    obtain ⟨a,ha,ha'⟩ := box_factor hi
    obtain ⟨b,hb,hb'⟩ := box_factor ((box_compact.isClosed.frontier_subset hp j).antisymm hj')
    have ht : ∃ k : Fin 3, k ≠ i ∧ k ≠ j ∧ ∀ l, l = i ∨ l = j ∨ l = k := by
      exact (show ∀ i j : Fin 3, j ≠ i → ∃ k : Fin 3, k ≠ i ∧ k ≠ j ∧
        ∀ l, l = i ∨ l = j ∨ l = k by decide) i j hj
    obtain ⟨k,hki,hkj,hk⟩ := ht
    right
    refine ⟨_,Finset.mem_image.mpr ⟨(i,j,k,a,b),by simp [ha,hb],rfl⟩,p k,?_⟩
    ext l
    rcases hk l with rfl|rfl|rfl <;>
      simp [ha',hb',EuclideanSpace.single,hj,hki,hkj,
        Ne.symm hj,Ne.symm hki,Ne.symm hkj]

/-- The four distinct points at the short-face centers. -/
def boxTips : Fin 4 → V := ![u 0 1,u 0 (-1),u 1 1,u 1 (-1)]

theorem box_tips_injective : Function.Injective boxTips := by
  intro i j he
  have hx := congrArg (fun x : V => x 0) he
  have hy := congrArg (fun x : V => x 1) he
  clear he
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | solve | norm_num [boxTips,EuclideanSpace.single] at hx
    | solve | norm_num [boxTips,EuclideanSpace.single] at hy

theorem box_exact_contacts {p : V} :
    p ∈ frontier longBox ∧ dist 0 p = 1 ↔ p ∈ range boxTips := by
  constructor
  · rintro ⟨hp,hd⟩
    obtain ⟨i,hi⟩ := box_active hp
    rw [dist_zero_left] at hd
    have hs : |p i| = 1 := le_antisymm
      ((show |p i| ≤ ‖p‖ from PiLp.norm_apply_le p i).trans hd.le) ((box_one i).trans hi.ge)
    have he : p = u i (p i) := by
      apply sub_eq_zero.mp
      apply norm_eq_zero.mp
      have hh := norm_sub_sq_real p (u i (p i))
      rw [EuclideanSpace.inner_single_right] at hh
      simp [hd,EuclideanSpace.single,PiLp.norm_single,hs] at hh
      nlinarith [sq_abs (p i),congrArg (fun a : ℝ => a^2) hs]
    have hne : i ≠ 2 := by
      intro h
      rw [hs,h] at hi
      unfold boxWidth at hi
      norm_num at hi
    have hval := box_sign hs
    simp only [boxSigns,Finset.mem_insert,Finset.mem_singleton] at hval
    rw [he]
    rcases hval with h|h <;> rw [h] <;> fin_cases i <;> first
      | exact ⟨0,rfl⟩ | exact ⟨1,rfl⟩ | exact ⟨2,rfl⟩ | exact ⟨3,rfl⟩ | contradiction
  · rintro ⟨i,rfl⟩
    have hh (j : Fin 3) (hj : j ≠ 2) (s : ℝ) (hs : |s| = 1) :
        (u j s : V) ∈ frontier longBox ∧ dist 0 (u j s : V) = 1 := by
      have ha : |(u j s : V) j| = boxWidth j := by simp [EuclideanSpace.single,hs,boxWidth,hj]
      have ht (k) (hk : k ≠ j) : |(u j s : V) k| < boxWidth k := by
        simpa [EuclideanSpace.single,hk] using (show 0 < boxWidth k by linarith [box_one k])
      obtain ⟨_,_,hf⟩ := box_flat ha ht
      exact ⟨hf.front,by simp [EuclideanSpace.single,PiLp.norm_single,hs]⟩
    fin_cases i
    · exact hh 0 (by decide) 1 (by simp)
    · exact hh 0 (by decide) (-1) (by simp)
    · exact hh 1 (by decide) 1 (by simp)
    · exact hh 1 (by decide) (-1) (by simp)

theorem box_isolated (i : Fin 4) : IsolatedTouch longBox 0 (boxTips i) := by
  obtain ⟨hp,hd⟩ := box_exact_contacts.mpr (mem_range_self i)
  refine ⟨hp,hd.symm ▸ one_pos,by rw [hd]; exact box_ball,?_⟩
  have ht : ∀ᶠ x in 𝓝 (boxTips i), ∀ j, x = boxTips j → x = boxTips i := by
    apply eventually_all.mpr
    intro j
    by_cases he : boxTips i = boxTips j
    · exact Eventually.of_forall fun _ h => h.trans he.symm
    filter_upwards [eventually_ne_nhds he] with x hx
    exact fun h => (hx h).elim
  filter_upwards [ht] with x hx
  intro hf he
  obtain ⟨j,hj⟩ := box_exact_contacts.mp ⟨hf,he.trans hd⟩
  exact hx j hj.symm

theorem box_maximal (c : V) (r : ℝ) (h : closedBall c r ⊆ longBox) : r ≤ 1 := by
  by_contra! hh
  have hr : 0 < r := by linarith
  have h₁ := h (show c + u 0 r ∈ closedBall c r by
    simp [mem_closedBall,dist_eq_norm,EuclideanSpace.single,PiLp.norm_single,abs_of_pos hr]) 0
  have h₂ := h (show c - u 0 r ∈ closedBall c r by
    simp [mem_closedBall,EuclideanSpace.single,PiLp.norm_single,abs_of_pos hr]) 0
  simp [boxWidth,EuclideanSpace.single,abs_le] at h₁ h₂
  linarith

theorem box_open_condition :
    ¬ ∃ v : V, ∀ i, ⟪v,boxTips i⟫ < 0 := by
  rintro ⟨v,hv⟩
  have h₀ := hv 0
  have h₁ := hv 1
  simp [boxTips,EuclideanSpace.inner_single_right] at h₀ h₁
  linarith

theorem box_not_spanning :
    ¬ IsPositiveSpanning (fun i => (0 : V) - boxTips i) := by
  intro h
  obtain ⟨s,a,_,he⟩ := h (u 2 1)
  let L := innerSL ℝ (u 2 1 : V)
  have hz (i) : L (0-boxTips i) = 0 := by
    change ⟪(u 2 1 : V),0-boxTips i⟫ = 0
    rw [inner_sub_right,inner_zero_right,EuclideanSpace.inner_single_left]
    fin_cases i <;> simp [boxTips,EuclideanSpace.single]
  have hh := congrArg L he
  rw [map_sum] at hh
  simp only [map_smul,hz,smul_zero,Finset.sum_const_zero] at hh
  change 0 = ⟪(u 2 1 : V),u 2 1⟫ at hh
  rw [EuclideanSpace.inner_single_left] at hh
  simp [EuclideanSpace.single] at hh

theorem box_no_axis : ¬ HasRotationAxis longBox :=
  boxSurface.no_axis box_compact ⟨0,box_ball (mem_closedBall_self zero_le_one)⟩

theorem box_seven :
    ∃ p n : Fin 7 → V, (∀ i, FlatAt longBox (p i) (n i)) ∧
      IsFormClosure (fun i => spatialFinger 0 (EuclideanSpace.equiv (Fin 3) ℝ (p i))
        (EuclideanSpace.equiv (Fin 3) ℝ (n i))) :=
  polyhedron_seven boxSurface box_compact ⟨0,box_ball (mem_closedBall_self zero_le_one)⟩ 0

end LeanSolid.RigidBody.Grasping
