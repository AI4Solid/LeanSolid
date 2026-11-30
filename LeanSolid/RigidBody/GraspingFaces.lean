module

public import LeanSolid.RigidBody.GraspingBoundary
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Forward invariance at intersections of defining faces -/

@[expose] public section

noncomputable section

namespace LeanSolid.RigidBody.Grasping

open LeanSolid.Math Set Filter
open scoped Topology NNReal

private theorem all_nonpos_of_maximizing_rate_nonpos {ι : Type*} [Finite ι]
    {f rate : ι → ℝ → ℝ} (hd : ∀ i t, HasDerivAt (f i) (rate i t) t)
    (hzero : ∀ i, f i 0 ≤ 0)
    (hside : ∀ i t, 0 ≤ t → 0 < f i t → (∀ j, f j t ≤ f i t) → rate i t ≤ 0) :
    ∀ i t, 0 ≤ t → f i t ≤ 0 := by
  intro witness t ht
  by_contra! hpositive
  let ε := f witness t / (2 * (t + 1))
  have hε : 0 < ε := div_pos hpositive (by linarith)
  let barrier (i : ι) (s : ℝ) := f i s - ε * (s + 1)
  have hbarrier (i : ι) (s : ℝ) : HasDerivAt (barrier i) (rate i s - ε) s := by
    have hlin := ((hasDerivAt_id s).add_const 1).const_mul ε
    have h := (hd i s).sub hlin
    change HasDerivAt (barrier i) (rate i s - ε * 1) s at h
    simpa only [mul_one] using h
  have hc (i : ι) : Continuous (barrier i) :=
    continuous_iff_continuousAt.mpr fun s => (hbarrier i s).continuousAt
  have hb0 (i : ι) : barrier i 0 < 0 := by
    dsimp only [barrier]
    linarith [hzero i]
  have hbt : 0 < barrier witness t := by
    have hden : 2 * (t + 1) ≠ 0 := by linarith
    have he : ε * (2 * (t + 1)) = f witness t := div_mul_cancel₀ _ hden
    dsimp only [barrier]
    linarith [show ε * (2 * (t + 1)) = 2 * (ε * (t + 1)) by ring]
  let reached := Icc 0 t ∩ ⋃ i, {s | 0 ≤ barrier i s}
  have hcompact : IsCompact reached := isCompact_Icc.inter_right
    (isClosed_iUnion_of_finite fun i => isClosed_le continuous_const (hc i))
  obtain ⟨a, ha⟩ := hcompact.exists_isLeast
    ⟨t, ⟨⟨ht, le_rfl⟩, mem_iUnion.mpr ⟨witness, hbt.le⟩⟩⟩
  have hat : a ∈ Icc 0 t := ha.1.1
  obtain ⟨i, hi⟩ := mem_iUnion.mp ha.1.2
  have ha0 : 0 < a := by
    refine lt_of_le_of_ne hat.1 ?_
    intro he
    exact (not_lt_of_ge (he ▸ hi)) (hb0 i)
  have hall (j : ι) : barrier j a ≤ 0 := by
    by_contra! hpos
    have hval : (0 : ℝ) ∈ Icc (barrier j 0) (barrier j a) := ⟨(hb0 j).le, hpos.le⟩
    obtain ⟨b, hb, hbf⟩ := intermediate_value_Icc ha0.le (hc j).continuousOn hval
    have hbne : b ≠ a := fun he => hpos.ne' (he ▸ hbf)
    have hba := lt_of_le_of_ne hb.2 hbne
    have hbReach : b ∈ reached :=
      ⟨⟨hb.1, hb.2.trans hat.2⟩, mem_iUnion.mpr ⟨j, hbf.symm.le⟩⟩
    exact (not_le_of_gt hba) (ha.2 hbReach)
  have hia : barrier i a = 0 := le_antisymm (hall i) hi
  have hfpos : 0 < f i a := by
    have hprod := mul_pos hε (show 0 < a + 1 by linarith)
    dsimp only [barrier] at hia
    linarith
  have hfmax (j : ι) : f j a ≤ f i a := by
    have hj := hall j
    dsimp only [barrier] at hia hj
    linarith
  have hleft (s : ℝ) (hs : s ∈ Ioo 0 a) : barrier i s ≤ barrier i a := by
    rw [hia]
    by_contra! hpos
    have hsReach : s ∈ reached :=
      ⟨⟨hs.1.le, hs.2.le.trans hat.2⟩, mem_iUnion.mpr ⟨i, hpos.le⟩⟩
    exact (not_le_of_gt hs.2) (ha.2 hsReach)
  have deriv_nonneg_of_left_max {f : ℝ → ℝ} {a rate : ℝ} (ha : 0 < a)
      (hd : HasDerivAt f rate a) (hmax : ∀ t ∈ Ioo 0 a, f t ≤ f a) : 0 ≤ rate := by
    by_contra! hneg
    have hnear : ∀ᶠ s in 𝓝[<] (0 : ℝ), s ∈ Ioo (-a) 0 :=
      Ioo_mem_nhdsLT (neg_lt_zero.mpr ha)
    have hsign := hd.tendsto_slope_zero_left.eventually (Iio_mem_nhds hneg)
    obtain ⟨s, hs, hsign⟩ := (hnear.and hsign).exists
    have ht : a + s ∈ Ioo 0 a := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hslope : 0 ≤ s⁻¹ * (f (a + s) - f a) :=
      mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr hs.2.le) (sub_nonpos.mpr (hmax _ ht))
    exact (not_lt_of_ge hslope) hsign
  have hderiv := deriv_nonneg_of_left_max ha0 (hbarrier i a) hleft
  linarith [hside i a hat.1 hfpos hfmax]

/-- A finite collection of constraints stays feasible if the exterior
differential bound holds for every currently most violated constraint. -/
theorem all_nonpos_of_maximizing_exterior_rate_bound {ι : Type*} [Finite ι]
    {g rate : ι → ℝ → ℝ} {K : ℝ}
    (hd : ∀ i t, HasDerivAt (g i) (rate i t) t) (hzero : ∀ i, g i 0 ≤ 0)
    (hside : ∀ i t, 0 ≤ t → 0 < g i t → (∀ j, g j t ≤ g i t) →
      rate i t ≤ K * g i t) :
    ∀ i t, 0 ≤ t → g i t ≤ 0 := by
  let f (i : ι) (t : ℝ) := Real.exp (-K * t) * g i t
  let fRate (i : ι) (t : ℝ) := Real.exp (-K * t) * (rate i t - K * g i t)
  have hf (i : ι) (t : ℝ) : HasDerivAt (f i) (fRate i t) t := by
    have harg : HasDerivAt (fun s : ℝ => -K * s) (-K) t := by
      simpa only [mul_one, id_eq] using (hasDerivAt_id t).const_mul (-K)
    have he := ((Real.hasDerivAt_exp (-K * t)).comp t harg).mul (hd i t)
    change HasDerivAt (f i) _ t at he
    exact he.congr_deriv (by dsimp [fRate]; ring)
  have hfzero (i : ι) : f i 0 ≤ 0 := by simpa [f] using hzero i
  have hfside (i : ι) (t : ℝ) (ht : 0 ≤ t) (hpos : 0 < f i t)
      (hmax : ∀ j, f j t ≤ f i t) : fRate i t ≤ 0 := by
    have hp := Real.exp_pos (-K * t)
    have hgi : 0 < g i t := by
      by_contra! h
      exact (not_le_of_gt hpos) (mul_nonpos_of_nonneg_of_nonpos hp.le h)
    have hgmax (j : ι) : g j t ≤ g i t := (mul_le_mul_iff_of_pos_left hp).mp (hmax j)
    exact mul_nonpos_of_nonneg_of_nonpos hp.le (sub_nonpos.mpr (hside i t ht hgi hgmax))
  intro i t ht
  have hft := all_nonpos_of_maximizing_rate_nonpos hf hfzero hfside i t ht
  by_contra! hgt
  exact (not_lt_of_ge hft) (mul_pos (Real.exp_pos _) hgt)

/-- Forward invariance for the intersection of finitely many defining
sublevel sets. The rate bound is needed only on the most violated faces,
and applies to each maximizing face at a tie. -/
theorem rigidTrajectory_stays_in_finite_sublevels {ι : Type*} [Finite ι]
    (origin linear angular : Vector 3) (path : ℝ → Vector 3)
    (hpath : IsRigidVelocityTrajectory origin linear angular path)
    (level : ι → Vector 3 → ℝ) (normal : ι → Vector 3 → Vector 3 →L[ℝ] ℝ)
    (hlevel : ∀ i x, HasFDerivAt (level i) (normal i x) x)
    (K : ℝ)
    (hExterior : ∀ i x, 0 < level i x → (∀ j, level j x ≤ level i x) →
      normal i x (rigidVelocity origin linear angular x) ≤ K * level i x)
    (hstart : ∀ i, level i (path 0) ≤ 0) :
    ∀ t, 0 ≤ t → ∀ i, level i (path t) ≤ 0 := by
  have hderiv (i : ι) (t : ℝ) : HasDerivAt (fun s => level i (path s))
      (normal i (path t) (rigidVelocity origin linear angular (path t))) t :=
    (hlevel i (path t)).comp_hasDerivAt t (hasDerivAt_pi.mpr (hpath t))
  intro t ht i
  exact all_nonpos_of_maximizing_exterior_rate_bound hderiv hstart
    (fun i s _ hpos hmax => hExterior i (path s) hpos hmax) i t ht

/-- Boundary signs are needed only on the feasible part of each face.
For each most violated face, a nearby feasible point on that face transfers
the sign to the exterior estimate via Lipschitz continuity. -/
theorem rigidTrajectory_stays_in_finite_sublevels_of_face_witnesses {ι : Type*} [Finite ι]
    (origin linear angular : Vector 3) (path : ℝ → Vector 3)
    (hpath : IsRigidVelocityTrajectory origin linear angular path)
    (level : ι → Vector 3 → ℝ) (normal : ι → Vector 3 → Vector 3 →L[ℝ] ℝ)
    (hlevel : ∀ i x, HasFDerivAt (level i) (normal i x) x)
    (L : ℝ≥0) (C : ℝ)
    (hL : ∀ i, LipschitzWith L (fun x => normal i x (rigidVelocity origin linear angular x)))
    (hboundary : ∀ i y, (∀ j, level j y ≤ 0) → level i y = 0 →
      normal i y (rigidVelocity origin linear angular y) ≤ 0)
    (hWitness : ∀ i x, 0 < level i x → (∀ j, level j x ≤ level i x) →
      ∃ y, (∀ j, level j y ≤ 0) ∧ level i y = 0 ∧ dist x y ≤ C * level i x)
    (hstart : ∀ i, level i (path 0) ≤ 0) :
    ∀ t, 0 ≤ t → ∀ i, level i (path t) ≤ 0 := by
  apply rigidTrajectory_stays_in_finite_sublevels origin linear angular path hpath level normal
    hlevel ((L : ℝ) * C) _ hstart
  intro i x hx hmax
  obtain ⟨y, hy, hface, hdist⟩ := hWitness i x hx hmax
  let rate (z : Vector 3) := normal i z (rigidVelocity origin linear angular z)
  have hdiff : |rate x - rate y| ≤ (L : ℝ) * (C * level i x) := by
    simpa only [Real.dist_eq] using (hL i).dist_le_mul_of_le hdist
  have hxle := (le_abs_self (rate x - rate y)).trans hdiff
  have hyle : rate y ≤ 0 := hboundary i y hy hface
  change rate x ≤ ((L : ℝ) * C) * level i x
  linarith only [hxle, hyle, mul_assoc (L : ℝ) C (level i x)]

end LeanSolid.RigidBody.Grasping
