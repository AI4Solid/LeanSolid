module

public import LeanSolid.RigidBody.GraspingTrace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! Lemma 4 for families of closed planar boundary components. -/
@[expose] public section
noncomputable section
namespace LeanSolid.RigidBody.Grasping

open LeanSolid.Math Filter Set Metric
local notation "V" => EuclideanSpace ℝ (Fin 2)
local notation "e" => EuclideanSpace.equiv (Fin 2) ℝ

/-- A common separator forces the centers of all disks to coincide.
The components can have different radii. -/
theorem nonconcentric_positive {ι : Type*} (K : ι → Set V) (T : ∀ i, BoundaryTrace (K i))
    (hc : ∀ i, IsCompact (K i)) (hi : ∀ i, (interior (K i)).Nonempty)
    (hn : ¬ ∃ o : V, ∀ i, ∃ r, 0 < r ∧ K i = closedBall o r) :
    IsPositiveSpanning (fun w : ↥(⋃ i, regularWrenches (T i)) => w.val) := by
  by_contra hh
  obtain ⟨f,hf,hs⟩ := (not_positiveSpanning_iff_separator _).mp hh
  let a := f (![1,0],0)
  let b := f (![0,1],0)
  let c := f (0,1)
  have hne : ¬ (a = 0 ∧ b = 0 ∧ c = 0) := by
    rintro ⟨h₁,h₂,h₃⟩
    apply hf
    apply ContinuousLinearMap.ext
    intro w
    rw [wrench_coordinates]
    simp [show f (![1,0],0) = 0 from h₁,show f (![0,1],0) = 0 from h₂,
      show f (0,1) = 0 from h₃]
  apply hn
  refine ⟨(e).symm ![-b/c,a/c],fun i => ?_⟩
  obtain ⟨_,hk⟩ := separator_constant (T i) f
    (fun w hw => hs ⟨w,mem_iUnion.mpr ⟨i,hw⟩⟩)
  obtain ⟨o,r,hr,hz,hb,ha,he⟩ := disk_and_center_of_constant_potential (hc i) (hi i) hne hk
  have ho : e o = ![-b/c,a/c] := by
    funext j
    fin_cases j
    · change e o 0 = -b/c
      exact (eq_div_iff hz).mpr (by linarith)
    · change e o 1 = a/c
      exact (eq_div_iff hz).mpr (by linarith)
  exact ⟨r,hr,by rw [← ho,ContinuousLinearEquiv.symm_apply_apply,he]⟩

end LeanSolid.RigidBody.Grasping
