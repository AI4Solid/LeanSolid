module

public import LeanSolid.RigidBody.GraspingFour
public import LeanSolid.RigidBody.GraspingDisk
public import LeanSolid.RigidBody.GraspingPlanar
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Regular points on a closed boundary supply moving wrench rays.
A separating linear functional integrates to a quadratic potential. -/
@[expose] public section
noncomputable section
namespace LeanSolid.RigidBody.Grasping

open LeanSolid.Math Filter Set Metric
open scoped RealInnerProductSpace Topology

local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "e₂" => EuclideanSpace.equiv (Fin 2) ℝ

/-- An oriented piecewise regular boundary in Cartesian coordinates.
The parameter runs counterclockwise with the material on its left.
Corners are excluded from the regular set. Only regular fingers are used,
and the normal need only be continuous at regular parameters. -/
structure BoundaryTrace (K : Set E₂) where
  p : ℝ → Vector 2
  normal : ℝ → Vector 2
  speed : ℝ → ℝ
  regular : Set ℝ
  closed : p 0 = p 1
  continuous : ContinuousOn p (Icc 0 1)
  covers : p '' Icc 0 1 = (e₂) '' frontier K
  open_regular : IsOpen regular
  inside : regular ⊆ Ioo 0 1
  finite_breaks : ∃ bad : Finset ℝ, ∀ t ∈ Ioo 0 1, t ∉ bad → t ∈ regular
  unit : ∀ t ∈ regular, normal t 0 ^ 2 + normal t 1 ^ 2 = 1
  continuous_normal : ∀ t ∈ regular, ContinuousAt normal t
  moving : ∀ t ∈ regular, 0 < speed t
  dx : ∀ t ∈ regular, HasDerivAt (fun s => p s 0) (speed t * normal t 1) t
  dy : ∀ t ∈ regular, HasDerivAt (fun s => p s 1) (-(speed t * normal t 0)) t

variable {K : Set E₂}

/-- Regular contact wrenches about the fixed Cartesian origin. -/
def regularWrenches (T : BoundaryTrace K) : Set PlanarWrench :=
  (fun t => planarFinger 0 (T.p t) (T.normal t)) '' T.regular

theorem moving_regular_wrenches (T : BoundaryTrace K) : MovingRays (regularWrenches T) := by
  rintro _ ⟨t,ht,rfl⟩
  let W := fun s => planarFinger 0 (T.p s) (T.normal s)
  have hn (s) (hs : s ∈ T.regular) : W s ≠ 0 := by
    intro h
    have h₁ : T.normal s = 0 := congrArg Prod.fst h
    have h₂ := T.unit s hs
    simp [h₁] at h₂
  refine ⟨hn t ht,?_⟩
  have hc : ContinuousAt W t := by
    have h₀ (i : Fin 2) := (continuous_apply i).continuousAt.comp (T.continuous.continuousAt (Icc_mem_nhds (T.inside ht).1 (T.inside ht).2))
    have h₁ (i : Fin 2) := (continuous_apply i).continuousAt.comp (T.continuous_normal t ht)
    exact (T.continuous_normal t ht).prodMk ((((h₀ 0).sub continuousAt_const).mul (h₁ 1)).sub
      (((h₀ 1).sub continuousAt_const).mul (h₁ 0)))
  by_contra h
  have he : ∀ᶠ s in 𝓝 t, W s ∈ ℝ ∙ W t := by
    filter_upwards [hc.eventually (not_frequently.mp h),T.open_regular.mem_nhds ht] with s hs hr
    exact by_contra fun hne => hs ⟨⟨s,hr,rfl⟩,hne⟩
  let D := fun s => T.p s 0 * T.normal t 1 - T.p s 1 * T.normal t 0
  have hD : D =ᶠ[𝓝 t] fun _ => D t := by
    filter_upwards [he,T.open_regular.mem_nhds ht] with s hs hr
    obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp hs
    have hne : a ≠ 0 := by
      intro hz; rw [hz,zero_smul] at ha; exact hn _ hr ha.symm
    have h₁ : a • T.normal t = T.normal s := congrArg Prod.fst ha
    have h₂ := congrArg Prod.snd ha
    apply mul_left_cancel₀ hne
    simp only [W,planarFinger,Prod.smul_snd,Pi.zero_apply,sub_zero,← h₁,
      Pi.smul_apply,smul_eq_mul] at h₂
    unfold D
    linear_combination -h₂
  have hd := ((T.dx t ht).mul_const (T.normal t 1)).sub ((T.dy t ht).mul_const (T.normal t 0))
  have hz := hd.unique ((hasDerivAt_const t (D t)).congr_of_eventuallyEq hD)
  apply (T.moving t ht).ne'
  linear_combination hz - T.speed t * (T.unit t ht)

theorem wrench_coordinates (f : PlanarWrench →L[ℝ] ℝ) (x : PlanarWrench) :
    f x = x.1 0 * f (![1,0],0) + x.1 1 * f (![0,1],0) + x.2 * f (0,1) := by
  have he : x.1 0 • ((![1,0],0) : PlanarWrench) + x.1 1 • ((![0,1],0) : PlanarWrench)
      + x.2 • ((0,1) : PlanarWrench) = x := by
    ext i
    · fin_cases i <;> simp
    · simp
  simpa only [map_add,map_smul,smul_eq_mul] using (congrArg f he).symm

theorem separator_constant (T : BoundaryTrace K)
    (f : PlanarWrench →L[ℝ] ℝ) (hf : ∀ u ∈ regularWrenches T, f u ≤ 0) :
    ∃ k, ∀ x ∈ frontier K, graspPotential (f (![1,0],0)) (f (![0,1],0)) (f (0,1)) (e₂ x) = k := by
  let a := f (![1,0],0)
  let b := f (![0,1],0)
  let c := f (0,1)
  let G := fun s => graspPotential a b c (T.p s)
  let R := fun s => T.speed s * f (planarFinger 0 (T.p s) (T.normal s))
  have hd (s) (hs : s ∈ T.regular) : HasDerivAt G (R s) s := by
    have h := T.dx s hs
    have g := T.dy s hs
    apply (((g.const_mul (-a)).add (h.const_mul b)).add
      (((h.pow 2).add (g.pow 2)).const_mul (c/2))).congr_deriv
    unfold R
    rw [wrench_coordinates]
    simp only [a,b,c,planarFinger,Pi.zero_apply,sub_zero]
    ring
  have h₀ (i : Fin 2) : ContinuousOn (fun s => T.p s i) (Icc 0 1) :=
    (continuous_apply i).comp_continuousOn T.continuous
  have hc : ContinuousOn G (Icc 0 1) := ((continuousOn_const.mul (h₀ 1)).add
    (continuousOn_const.mul (h₀ 0))).add (continuousOn_const.mul (((h₀ 0).pow 2).add ((h₀ 1).pow 2)))
  have hle (u v : ℝ) (hu : 0 ≤ u) (hv : v ≤ 1) (huv : u ≤ v) : G v ≤ G u := by
    rcases huv.eq_or_lt with rfl|hlt
    · exact le_rfl
    by_contra! h
    obtain ⟨bad,hg⟩ := T.finite_breaks
    have hgood (s) (hs : s ∈ Ioo u v) (hb : s ∉ bad) :=
      hg s ⟨hu.trans_lt hs.1,hs.2.trans_le hv⟩ hb
    obtain ⟨s,hs,hn',hp⟩ := exists_pos_rate_of_piecewise_differentiable_increase G R bad
      u v hlt (hc.mono (Icc_subset_Icc hu hv)) (fun t ht hb => hd t (hgood t ht hb)) h
    have hr := hgood s hs hn'
    exact hp.not_ge (mul_nonpos_of_nonneg_of_nonpos (T.moving _ hr).le (hf _ ⟨s,hr,rfl⟩))
  refine ⟨G 0,fun x hx => ?_⟩
  have hmem : e₂ x ∈ T.p '' Icc 0 1 := by rw [T.covers]; exact mem_image_of_mem _ hx
  obtain ⟨u,hu,hx'⟩ := hmem
  rw [← hx']
  have he : G 0 = G 1 := by unfold G; rw [T.closed]
  exact le_antisymm (hle 0 u le_rfl hu.2 hu.1) (he.le.trans (hle u 1 hu.1 le_rfl hu.2))

theorem regular_positive_spanning (T : BoundaryTrace K)
    (hc : IsCompact K) (hi : (interior K).Nonempty)
    (hnd : ∀ o r, 0 < r → K ≠ closedBall o r) :
    IsPositiveSpanning (fun w : regularWrenches T => w.val) := by
  by_contra hn
  obtain ⟨f,hf,hs⟩ := (not_positiveSpanning_iff_separator _).mp hn
  obtain ⟨k,hk⟩ := separator_constant T f (fun w hw => hs ⟨w,hw⟩)
  have hne : ¬ (f (![1,0],0) = 0 ∧ f (![0,1],0) = 0 ∧ f (0,1) = 0) := by
    rintro ⟨h₁,h₂,h₃⟩
    apply hf
    apply ContinuousLinearMap.ext
    intro w
    rw [wrench_coordinates]
    simp [h₁,h₂,h₃]
  obtain ⟨o,r,hr,he⟩ := disk_of_constant_potential hc hi hne hk
  exact hnd o r hr he

/-- Theorem 1. Four fingers at regular points suffice. This argument
never requires a convex combination at a corner, a curvature bound or
any regularity of the medial axis. -/
theorem planar_four_of_trace (T : BoundaryTrace K)
    (hc : IsCompact K) (hi : (interior K).Nonempty)
    (hnd : ∀ o r, 0 < r → K ≠ closedBall o r) :
    ∃ t : Fin 4 → ℝ, (∀ i, t i ∈ T.regular) ∧
      IsFormClosure (fun i => planarFinger 0 (T.p (t i)) (T.normal (t i))) := by
  have hd : Module.finrank ℝ PlanarWrench = 3 := by
    norm_num [PlanarWrench, Math.Vector, Module.finrank_prod, Module.finrank_pi]
  obtain ⟨u,hu,hf⟩ := four_of_moving_rays hd (moving_regular_wrenches T)
    (regular_positive_spanning T hc hi hnd)
  choose t ht he using (show ∀ i, ∃ s ∈ T.regular,
    planarFinger 0 (T.p s) (T.normal s) = u i from hu)
  refine ⟨t,ht,?_⟩
  simpa only [he] using hf

end LeanSolid.RigidBody.Grasping
