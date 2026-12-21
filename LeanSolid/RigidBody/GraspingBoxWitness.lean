module

public import LeanSolid.RigidBody.GraspingBox
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! An explicit seven-finger grasp of the long box. The rational data are
from Claude's cross-check, Review 001, B2. Forces use inward unit normals.
Moments and the target wrench are expressed about the origin. -/

@[expose] public section
noncomputable section
namespace LeanSolid.RigidBody.Grasping

open LeanSolid.Math Filter Set
open scoped Topology RealInnerProductSpace

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "E" => EuclideanSpace.equiv (Fin 3) ℝ

def boxPoint (i : Fin 7) : V :=
  WithLp.toLp 2 (![![1,0,-3/2], ![1/2,-1/2,-2], ![1/2,-1,0],
    ![0,1,-1], ![0,1,3/2], ![-1,1/2,1/2], ![0,-1/2,2]] i)

def boxNormal (i : Fin 7) : V :=
  WithLp.toLp 2 (![![-1,0,0], ![0,0,1], ![0,1,0], ![0,-1,0],
    ![0,-1,0], ![1,0,0], ![0,0,-1]] i)

def boxLoad (i : Fin 7) : SpatialWrench := spatialFinger 0 (E (boxPoint i)) (E (boxNormal i))

def boxPreload : Fin 7 → ℝ := ![5,20,5,3,2,5,20]

private theorem signed_flat {x : V} (i : Fin 3) (hx : |x i| = boxWidth i)
    (hh : ∀ j, j ≠ i → |x j| < boxWidth j) :
    FlatAt longBox x (EuclideanSpace.single i (if 0 ≤ x i then (-1 : ℝ) else 1)) := by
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
  split_ifs with hs
  · rw [abs_of_nonneg hs] at hx
    refine ⟨by simp [EuclideanSpace.single,PiLp.norm_single],?_⟩
    filter_upwards [hloc,ht.continuousAt.eventually
      (le_mem_nhds (show 0 < x i by linarith [box_one i]))] with y hy hy'
    simpa [EuclideanSpace.inner_single_left,abs_of_nonneg hy',hx] using hy
  · have hs := le_of_not_ge hs
    rw [abs_of_nonpos hs] at hx
    refine ⟨by simp [EuclideanSpace.single,PiLp.norm_single],?_⟩
    filter_upwards [hloc,ht.continuousAt.eventually
      (ge_mem_nhds (show x i < 0 by linarith [box_one i]))] with y hy hy'
    simp [EuclideanSpace.inner_single_left,hy,abs_of_nonpos hy',← hx]

theorem boxPoint_flat (i : Fin 7) : FlatAt longBox (boxPoint i) (boxNormal i) := by
  let k : Fin 3 := ![0,2,1,1,1,0,2] i
  have hx : |boxPoint i k| = boxWidth k := by
    fin_cases i <;> norm_num [boxPoint,k,boxWidth]
  have hh : ∀ j, j ≠ k → |boxPoint i j| < boxWidth j := by
    intro j
    fin_cases i <;> fin_cases j <;> norm_num [boxPoint,k,boxWidth]
  convert signed_flat k hx hh using 1
  ext j
  fin_cases i <;> fin_cases j <;>
    norm_num [k,boxNormal,boxPoint,EuclideanSpace.single,PiLp.single_apply]

set_option maxHeartbeats 1200000 in
theorem boxLoad_sum (a : Fin 7 → ℝ) :
    Fintype.linearCombination ℝ boxLoad a =
    (![a 5 - a 0,a 2 - a 3 - a 4,a 1 - a 6],
      ![(a 6 - a 1)/2 - a 3 + 3*a 4/2,(3*a 0 - a 1 + a 5)/2,(a 2 - a 5)/2]) := by
  rw [Fintype.linearCombination_apply]
  apply Prod.ext <;> funext i <;> fin_cases i <;>
    norm_num [Fin.sum_univ_succ,boxLoad,spatialFinger,torque,boxPoint,boxNormal,cross_apply] <;>
    ring

theorem boxLoad_balance : (∀ i, 0 < boxPreload i) ∧
    Fintype.linearCombination ℝ boxLoad boxPreload = 0 := by
  constructor
  · intro i
    fin_cases i <;> norm_num [boxPreload]
  rw [boxLoad_sum]
  apply Prod.ext <;> funext i <;> fin_cases i <;> norm_num [boxPreload]

/-- Signed synthesis with the seventh coefficient set to zero proves full row rank. -/
theorem boxLoad_spans : Function.Surjective (Fintype.linearCombination ℝ boxLoad) := by
  rintro ⟨f,m⟩
  let a := (2*m 1 + f 2 - f 0)/4
  let c := 2*m 2 + f 0 + a
  let h := (2*m 0 + f 2 + 2*(c - f 1))/5
  refine ⟨![a,f 2,c,c - f 1 - h,h,f 0 + a,0],?_⟩
  rw [boxLoad_sum]
  apply Prod.ext <;> funext i <;> fin_cases i <;> norm_num [a,c,h] <;> ring

theorem box_explicit_seven :
    (∀ i, FlatAt longBox (boxPoint i) (boxNormal i)) ∧ IsFormClosure boxLoad :=
  ⟨boxPoint_flat,(isFormClosure_iff _).mpr ⟨boxLoad_spans,boxPreload,boxLoad_balance⟩⟩

end LeanSolid.RigidBody.Grasping
