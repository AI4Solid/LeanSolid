module

public import LeanSolid.RigidBody.GraspingRadialFriction
public import LeanSolid.RigidBody.GraspingAxisymmetric
public import LeanSolid.RigidBody.GraspingContactNormals
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Connected.Clopen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! # The contact balance at a locally maximal inscribed ball -/

@[expose] public section

noncomputable section

namespace LeanSolid.RigidBody.Grasping

open Set Metric
open scoped Topology RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Compactness of the convex hull of a compact set in finite dimension,
using Carathéodory and a finite union of images of compact simplexes. -/
theorem isCompact_convexHull_of_isCompact (S : Set E) (hS : IsCompact S) :
    IsCompact (convexHull ℝ S) := by
  classical
  let coeffs (n : ℕ) : Set (Fin n → ℝ) :=
    {w | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}
  have hcoeffs (n : ℕ) : IsCompact (coeffs n) := by
    apply (isCompact_univ_pi (fun _ : Fin n => isCompact_Icc (a := (0 : ℝ)) (b := 1))).of_isClosed_subset
    · have he : coeffs n = (⋂ i : Fin n, {w | 0 ≤ w i}) ∩ {w | ∑ i, w i = 1} := by
        ext w
        simp [coeffs]
      rw [he]
      exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
        (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)
    · intro w hw i _
      refine ⟨hw.1 i, ?_⟩
      exact (Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)).trans_eq hw.2
  let combos (n : ℕ) : Set E :=
    (fun p : (Fin n → ℝ) × (Fin n → E) => ∑ i, p.1 i • p.2 i) ''
      (coeffs n ×ˢ Set.pi Set.univ (fun _ : Fin n => S))
  have hcompact (n : ℕ) : IsCompact (combos n) := by
    apply ((hcoeffs n).prod (isCompact_univ_pi fun _ => hS)).image
    exact continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp continuous_fst).smul ((continuous_apply i).comp continuous_snd)
  have heq : convexHull ℝ S = ⋃ n ∈ Finset.range (Module.finrank ℝ E + 2), combos n := by
    ext x
    constructor
    · intro hx
      obtain ⟨J, hJ, v, w, hv, hi, hw, hsum, hvalue⟩ :=
        eq_pos_convex_span_of_mem_convexHull hx
      let e := Fintype.equivFin J
      have hcard := hi.card_le_finrank_succ.trans
        (Nat.add_le_add_right (Submodule.finrank_le (vectorSpan ℝ (Set.range v))) 1)
      refine mem_iUnion.mpr ⟨Fintype.card J, mem_iUnion.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩⟩
      refine ⟨(w ∘ e.symm, v ∘ e.symm), ⟨?_, ?_⟩, ?_⟩
      · refine ⟨fun i => (hw (e.symm i)).le, ?_⟩
        exact (Equiv.sum_comp e.symm w).trans hsum
      · exact fun i _ => hv (Set.mem_range_self (e.symm i))
      · exact (Equiv.sum_comp e.symm (fun j => w j • v j)).trans hvalue
    · intro hx
      obtain ⟨n, hn⟩ := mem_iUnion.mp hx
      obtain ⟨_, hp⟩ := mem_iUnion.mp hn
      obtain ⟨⟨w, v⟩, ⟨hw, hv⟩, rfl⟩ := hp
      exact (convex_convexHull ℝ S).sum_mem (fun i _ => hw.1 i) hw.2
        (fun i _ => subset_convexHull ℝ S (hv i (Set.mem_univ i)))
  rw [heq]
  exact (Finset.range _).isCompact_biUnion (fun n _ => hcompact n)

/-- Inward radial displacement directions at the closest points of `S`.
They have the same positive length when the center lies off `S`. -/
def nearestInwardDisplacements (S : Set E) (center : E) : Set E :=
  (fun p => center - p) '' {p ∈ S | dist center p = infDist center S}

/-- A local maximum of the distance to a nonempty compact boundary has
balanced nearest-contact directions. This proves the geometric obstruction
to improving the inscribed ball by a small displacement. -/
theorem zero_mem_convexHull_nearestInwardDisplacements
    (S : Set E) (hcompact : IsCompact S) (hne : S.Nonempty) (center : E)
    (hmax : IsLocalMax (fun x => infDist x S) center) :
    (0 : E) ∈ convexHull ℝ (nearestInwardDisplacements S center) := by
  let r := infDist center S
  let nearest := {p ∈ S | dist center p = r}
  have hNearest : IsCompact nearest :=
    hcompact.inter_right (isClosed_eq (continuous_const.dist continuous_id) continuous_const)
  have hDirs : IsCompact (nearestInwardDisplacements S center) :=
    hNearest.image (continuous_const.sub continuous_id)
  by_contra hout
  obtain ⟨f, bound, hbound, hf⟩ := geometric_hahn_banach_point_closed
    (convex_convexHull ℝ _) (isCompact_convexHull_of_isCompact _ hDirs).isClosed hout
  have hb : 0 < bound := by simpa only [map_zero] using hbound
  let d := (InnerProductSpace.toDual ℝ E).symm f
  have hinner (v : E) : ⟪d, v⟫ = f v := InnerProductSpace.toDual_symm_apply
  have hcontact (p : E) (hp : p ∈ S) (hr : dist center p = r) :
      bound < ⟪d, center - p⟫ := by
    rw [hinner]
    exact hf _ (subset_convexHull ℝ _
      (mem_image_of_mem _ (show p ∈ nearest from ⟨hp, hr⟩)))
  let far := {p ∈ S | ⟪d, center - p⟫ ≤ bound}
  have hContinuous : Continuous (fun p : E => ⟪d, center - p⟫) :=
    continuous_const.inner (continuous_const.sub continuous_id)
  have hFarCompact : IsCompact far :=
    hcompact.inter_right (isClosed_le hContinuous continuous_const)
  have hgap : ∃ gap > (0 : ℝ), ∀ p ∈ far, r + gap ≤ dist center p := by
    by_cases hNonempty : far.Nonempty
    · obtain ⟨p, hp, hmin⟩ := hFarCompact.exists_isMinOn hNonempty
        (continuous_const.dist continuous_id).continuousOn
      have hle : r ≤ dist center p := infDist_le_dist_of_mem hp.1
      have hne' : r ≠ dist center p := fun he => (not_lt_of_ge hp.2) (hcontact p hp.1 he.symm)
      refine ⟨dist center p - r, sub_pos.mpr (lt_of_le_of_ne hle hne'), fun q hq => ?_⟩
      have hm : dist center p ≤ dist center q := hmin hq
      linarith
    · exact ⟨1, zero_lt_one, fun p hp => (hNonempty ⟨p, hp⟩).elim⟩
  obtain ⟨gap, gapPos, hgap⟩ := hgap
  change {x : E | infDist x S ≤ r} ∈ 𝓝 center at hmax
  obtain ⟨δ, δpos, hδ⟩ := Metric.mem_nhds_iff.mp hmax
  let scale := min δ gap / (2 * (‖d‖ + 1))
  have hscale : 0 < scale := div_pos (lt_min δpos gapPos) (by positivity)
  have hproduct : scale * (2 * (‖d‖ + 1)) = min δ gap :=
    div_mul_cancel₀ _ (by positivity)
  have hshift : scale * ‖d‖ < min δ gap := by
    have hnonneg := norm_nonneg d
    nlinarith
  let moved := center + scale • d
  have hmoved : dist moved center = scale * ‖d‖ := by
    rw [dist_eq_norm]
    change ‖center + scale • d - center‖ = _
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hscale]
  have hmaxMoved : infDist moved S ≤ r := hδ (by
    rw [mem_ball, hmoved]
    exact hshift.trans_le (min_le_left _ _))
  obtain ⟨p, hp, hmin⟩ := hcompact.exists_isMinOn hne
    (continuous_const.dist continuous_id).continuousOn (f := fun p => dist moved p)
  have hpdist : dist moved p ≤ r := by
    have hEq : infDist moved S = dist moved p := by
      apply le_antisymm (infDist_le_dist_of_mem hp)
      exact (le_infDist hne).mpr fun q hq => hmin hq
    rwa [← hEq]
  by_cases hfar : p ∈ far
  · have htri := dist_triangle center moved p
    rw [dist_comm center moved, hmoved] at htri
    have hpGap := hgap p hfar
    linarith [hshift.trans_le (min_le_right δ gap)]
  · have hgood : bound < ⟪d, center - p⟫ := by
      apply lt_of_not_ge
      exact fun he => hfar ⟨hp, he⟩
    have hdist : r ≤ dist center p := infDist_le_dist_of_mem hp
    have hr : 0 ≤ r := infDist_nonneg
    have hsquared : (dist moved p)^2 =
        (dist center p)^2 + 2 * (scale * ⟪d, center - p⟫) + ‖scale • d‖^2 := by
      rw [dist_eq_norm, dist_eq_norm]
      have he : moved - p = (center - p) + scale • d := by
        dsimp only [moved]
        abel
      rw [he, norm_add_sq_real, real_inner_smul_right, real_inner_comm (center - p) d]
    have hpositive : 0 < scale * ⟪d, center - p⟫ := mul_pos hscale (hb.trans hgood)
    have hleSq : (dist moved p)^2 ≤ (dist center p)^2 := by
      gcongr
      exact hpdist.trans hdist
    nlinarith [sq_nonneg ‖scale • d‖]

omit [FiniteDimensional ℝ E] in
/-- An open ball centered inside a closed body stays inside if every
boundary point is at least its radius away. -/
theorem ball_subset_interior_of_le_dist_frontier
    (body : Set E) (hclosed : IsClosed body) {center : E} {r : ℝ}
    (hc : center ∈ interior body) (hr : 0 < r)
    (hdist : ∀ x ∈ frontier body, r ≤ dist center x) :
    ball center r ⊆ interior body := by
  apply IsPreconnected.subset_left_of_subset_union isOpen_interior hclosed.isOpen_compl
    (disjoint_left.mpr fun x hx hxc => hxc (interior_subset hx))
  · intro x hx
    by_cases hxb : x ∈ body
    · left
      by_contra hnot
      have hfront : x ∈ frontier body := ⟨subset_closure hxb, hnot⟩
      have hxc : dist x center < r := hx
      exact (not_lt_of_ge (hdist x hfront)) (by simpa only [dist_comm x center] using hxc)
    · exact Or.inr hxb
  · exact ⟨center, mem_ball_self hr, hc⟩
  · exact (convex_ball _ _).isPreconnected

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- The part of the frontier outside a neighborhood of all original
contacts remains strictly farther than the radius for nearby centers. -/
theorem exists_strict_radius_margin_near_off_contact_patch
    (body patch : Set E) (hbody : IsCompact body) (hpatch : IsOpen patch)
    {center : E} {r : ℝ} (hc : center ∈ interior body)
    (hdist : ∀ x ∈ frontier body, r ≤ dist center x)
    (hcontact : ∀ x ∈ frontier body, dist center x = r → x ∈ patch) :
    ∃ ε > (0 : ℝ), ∀ z ∈ ball center ε,
      z ∈ interior body ∧ ∀ x ∈ frontier body \ patch, r < dist z x := by
  obtain ⟨δ, hδ, hnear⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hc)
  let far := frontier body ∩ patchᶜ
  have hcompact : IsCompact far :=
    (hbody.of_isClosed_subset isClosed_frontier hbody.isClosed.frontier_subset).inter_right
      hpatch.isClosed_compl
  have hmargin : ∃ gap > (0 : ℝ), ∀ x ∈ far, r + gap ≤ dist center x := by
    by_cases hne : far.Nonempty
    · obtain ⟨p, hp, hmin⟩ := hcompact.exists_isMinOn hne
        (continuous_const.dist continuous_id).continuousOn
      have hpstrict : r < dist center p := lt_of_le_of_ne (hdist p hp.1)
        (fun he => hp.2 (hcontact p hp.1 he.symm))
      refine ⟨dist center p - r, sub_pos.mpr hpstrict, fun x hx => ?_⟩
      have hm : dist center p ≤ dist center x := hmin hx
      linarith
    · exact ⟨1, zero_lt_one, fun x hx => (hne ⟨x, hx⟩).elim⟩
  obtain ⟨gap, hgap, hmargin⟩ := hmargin
  refine ⟨min δ gap, lt_min hδ hgap, ?_⟩
  intro z hz
  have hzd : dist z center < min δ gap := hz
  refine ⟨hnear (show z ∈ ball center δ from hzd.trans_le (min_le_left _ _)), ?_⟩
  intro x hx
  have hdist' := hmargin x hx
  have htriangle := dist_triangle center z x
  rw [dist_comm center z] at htriangle
  linarith [hzd.trans_le (min_le_right δ gap)]

omit [FiniteDimensional ℝ E] in
/-- For nearby centers the radius bound need only be checked on the
patch containing the original contacts. -/
theorem exists_ball_feasible_near_of_contact_patch
    (body patch : Set E) (hbody : IsCompact body) (hpatch : IsOpen patch)
    {center : E} {r : ℝ} (hc : center ∈ interior body) (hr : 0 < r)
    (hdist : ∀ x ∈ frontier body, r ≤ dist center x)
    (hcontact : ∀ x ∈ frontier body, dist center x = r → x ∈ patch) :
    ∃ ε > (0 : ℝ), ∀ z ∈ ball center ε,
      (∀ x ∈ frontier body ∩ patch, r ≤ dist z x) → ball z r ⊆ interior body := by
  obtain ⟨ε, hε, hmargin⟩ :=
    exists_strict_radius_margin_near_off_contact_patch body patch hbody hpatch hc hdist hcontact
  refine ⟨ε, hε, fun z hz hlocal => ?_⟩
  obtain ⟨hinside, hfar⟩ := hmargin z hz
  apply ball_subset_interior_of_le_dist_frontier body hbody.isClosed hinside hr
  intro x hx
  by_cases hp : x ∈ patch
  · exact hlocal x ⟨hx, hp⟩
  · exact (hfar x ⟨hx, hp⟩).le

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Near the original maximal ball, every candidate center has a
frontier point in the contact patch at distance at most the radius. -/
theorem exists_frontier_point_le_radius_near_maximal_center
    (body patch : Set E) (hbody : IsCompact body) (hpatch : IsOpen patch)
    {center : E} {r : ℝ} (hc : center ∈ interior body)
    (hne : (frontier body).Nonempty)
    (hmax : ∀ z ∈ body, infDist z (frontier body) ≤ r)
    (hdist : ∀ x ∈ frontier body, r ≤ dist center x)
    (hcontact : ∀ x ∈ frontier body, dist center x = r → x ∈ patch) :
    ∃ ε > (0 : ℝ), ∀ z ∈ ball center ε,
      ∃ x ∈ frontier body ∩ patch, dist z x ≤ r := by
  obtain ⟨ε, hε, hmargin⟩ :=
    exists_strict_radius_margin_near_off_contact_patch body patch hbody hpatch hc hdist hcontact
  have hcompact : IsCompact (frontier body) :=
    hbody.of_isClosed_subset isClosed_frontier hbody.isClosed.frontier_subset
  refine ⟨ε, hε, fun z hz => ?_⟩
  obtain ⟨hinside, hfar⟩ := hmargin z hz
  obtain ⟨p, hp, hmin⟩ := hcompact.exists_isMinOn hne
    (continuous_const.dist continuous_id).continuousOn
  have hdist' : dist z p ≤ r :=
    ((le_infDist hne).mpr fun _ hq => hmin hq).trans (hmax z (interior_subset hinside))
  exact ⟨p, ⟨hp, by by_contra hnot; exact (hfar p ⟨hp, hnot⟩).not_ge hdist'⟩, hdist'⟩

omit [FiniteDimensional ℝ E] in
/-- The centers of inscribed closed balls of a given positive radius
form a compact set. Membership is determined by the frontier distance. -/
theorem isCompact_setOf_inscribed_closedBall_centers
    (body : Set E) (hbody : IsCompact body) (hne : (frontier body).Nonempty)
    (r : ℝ) (hr : 0 < r) :
    IsCompact {z : E | closedBall z r ⊆ body} := by
  have he : {z : E | closedBall z r ⊆ body} =
      body ∩ {z : E | r ≤ infDist z (frontier body)} := by
    ext z
    constructor
    · intro hz
      refine ⟨hz (mem_closedBall_self hr.le), (le_infDist hne).mpr ?_⟩
      intro p hp
      by_contra! hlt
      have hball : ball z r ⊆ body := fun x hx => hz (ball_subset_closedBall hx)
      have hpball : dist p z < r := by rwa [dist_comm p z]
      have hpi : p ∈ interior body := interior_maximal hball isOpen_ball
        (show p ∈ ball z r from hpball)
      exact hp.2 hpi
    · rintro ⟨hz, hd⟩
      have hinside : z ∈ interior body := by
        by_contra hnot
        have hf : z ∈ frontier body := ⟨subset_closure hz, hnot⟩
        exact hr.not_ge (hd.trans (infDist_le_dist_of_mem hf) |>.trans_eq (dist_self z))
      have hlocal := ball_subset_interior_of_le_dist_frontier body hbody.isClosed hinside hr
        (fun _ hp => hd.trans (infDist_le_dist_of_mem hp))
      change closedBall z r ⊆ body
      rw [← closure_ball z hr.ne']
      exact closure_minimal (hlocal.trans interior_subset) hbody.isClosed
  rw [he]
  exact hbody.inter_right (isClosed_le continuous_const (continuous_infDist_pt _))

/-- A compact proper body with interior has a positive maximal inscribed
ball, and the inward radial displacements at its boundary contacts balance.
The radius is maximal as measured by the distance to the frontier over the
body's possible centers. -/
theorem exists_maximalInscribedBall_with_balanced_contacts
    (body : Set E) (hbody : IsCompact body) (hinterior : (interior body).Nonempty)
    (hproper : body ≠ Set.univ) :
    ∃ center : E, center ∈ interior body ∧
      0 < infDist center (frontier body) ∧
      (∀ x ∈ body, infDist x (frontier body) ≤ infDist center (frontier body)) ∧
      closedBall center (infDist center (frontier body)) ⊆ body ∧
      (0 : E) ∈ convexHull ℝ (nearestInwardDisplacements (frontier body) center) := by
  have hnonempty : body.Nonempty := hinterior.mono interior_subset
  have hfrontier : (frontier body).Nonempty := nonempty_frontier_iff.mpr ⟨hnonempty, hproper⟩
  have hcompactFrontier : IsCompact (frontier body) :=
    hbody.of_isClosed_subset isClosed_frontier hbody.isClosed.frontier_subset
  obtain ⟨center, hcenter, hmax⟩ := hbody.exists_isMaxOn hnonempty
    (continuous_infDist_pt (frontier body)).continuousOn
  obtain ⟨p, hp⟩ := hinterior
  have hpFrontier : p ∉ frontier body := fun h => h.2 hp
  have hpDist : 0 < infDist p (frontier body) :=
    (isClosed_frontier.notMem_iff_infDist_pos hfrontier).mp hpFrontier
  have hr : 0 < infDist center (frontier body) :=
    hpDist.trans_le (hmax (interior_subset hp))
  have hcenterInterior : center ∈ interior body := by
    by_contra hc
    have hmem : center ∈ frontier body := ⟨subset_closure hcenter, hc⟩
    exact hr.ne' (infDist_zero_of_mem hmem)
  have hlocal : IsLocalMax (fun x => infDist x (frontier body)) center :=
    Filter.mem_of_superset (isOpen_interior.mem_nhds hcenterInterior)
      (fun _ hx => hmax (interior_subset hx))
  have hball : ball center (infDist center (frontier body)) ⊆ interior body := by
    exact ball_subset_interior_of_le_dist_frontier body hbody.isClosed hcenterInterior hr
      (fun _ hp => infDist_le_dist_of_mem hp)
  have hclosed : closedBall center (infDist center (frontier body)) ⊆ body := by
    rw [← closure_ball center hr.ne']
    exact closure_minimal (hball.trans interior_subset) hbody.isClosed
  exact ⟨center, hcenterInterior, hr, fun _ hx => hmax hx, hclosed,
    zero_mem_convexHull_nearestInwardDisplacements (frontier body) hcompactFrontier
      hfrontier center hlocal⟩

/-- The planar frictional upper bound for a compact proper body with
interior, using the inward radial directions at its maximal disk contacts.
Admissibility of these directions under a chosen boundary contact model is
a separate geometric statement. -/
theorem exists_planarCoulombClosure_all_pos_of_maximal_disk
    (body : Set (EuclideanSpace ℝ (Fin 2))) (hbody : IsCompact body)
    (hinterior : (interior body).Nonempty) (hproper : body ≠ Set.univ)
    :
    ∃ (center : EuclideanSpace ℝ (Fin 2)) (radius : ℝ) (J : Type)
        (_ : Fintype J) (contact : J ↪ EuclideanSpace ℝ (Fin 2)),
      0 < radius ∧ closedBall center radius ⊆ body ∧
      Fintype.card J ≤ 3 ∧ (∀ j, contact j ∈ frontier body ∧ dist center (contact j) = radius) ∧
      ∀ μ > (0 : ℝ), IsPlanarCoulombClosure (EuclideanSpace.equiv (Fin 2) ℝ center)
        (fun j => EuclideanSpace.equiv (Fin 2) ℝ (contact j))
        (fun j => EuclideanSpace.equiv (Fin 2) ℝ (radius⁻¹ • (center - contact j))) μ := by
  obtain ⟨center, _, hr, _, hball, hbalance⟩ :=
    exists_maximalInscribedBall_with_balanced_contacts body hbody hinterior hproper
  let radius := infDist center (frontier body)
  let C := {p : EuclideanSpace ℝ (Fin 2) // p ∈ frontier body ∧ dist center p = radius}
  let radial (p : C) := center - p.val
  have hset : Set.range radial = nearestInwardDisplacements (frontier body) center := by
    ext v
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨p.val, p.property, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨⟨p, hp⟩, rfl⟩
  obtain ⟨J, hJ, index, preload, hcard, hpos, hsum, hzero⟩ :=
    exists_positive_preload_card_le_of_zero_mem_convexHull radial (hset.symm ▸ hbalance)
  let contact : J ↪ EuclideanSpace ℝ (Fin 2) :=
    index.trans ⟨Subtype.val, Subtype.val_injective⟩
  let e : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] LeanSolid.Math.Vector 2 :=
    (EuclideanSpace.equiv (Fin 2) ℝ).toLinearEquiv
  let inward (j : J) := e (radius⁻¹ • (center - contact j))
  let point (j : J) := e (contact j)
  have hRadial (j : J) : point j - e center = -(radius • inward j) := by
    dsimp only [point, inward]
    rw [map_smul, smul_smul, mul_inv_cancel₀ hr.ne', one_smul, ← map_neg, ← map_sub, neg_sub]
  have hnonzero (j : J) : inward j ≠ 0 := by
    intro hz
    have h := hRadial j
    rw [hz, smul_zero, neg_zero] at h
    have he : contact j = center := e.injective (sub_eq_zero.mp h)
    have hd := (index j).property.2
    change dist center (contact j) = radius at hd
    rw [he, dist_self] at hd
    exact hr.ne' hd.symm
  have hpreload : Fintype.linearCombination ℝ inward preload = 0 := by
    let normalize : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] LeanSolid.Math.Vector 2 :=
      radius⁻¹ • e.toLinearMap
    have h := congrArg normalize hzero
    rw [Fintype.linearCombination_apply, map_sum, map_zero] at h
    rw [Fintype.linearCombination_apply]
    change (∑ j, preload j • e (radius⁻¹ • (center - (index j).val))) = 0
    simpa only [map_smul, normalize, LinearMap.smul_apply, LinearEquiv.coe_coe, radial] using h
  have hJne : Nonempty J := by
    rcases isEmpty_or_nonempty J with hEmpty | hne
    · simp at hsum
    · exact hne
  obtain ⟨j⟩ := hJne
  refine ⟨center, radius, J, hJ, contact, hr, hball, ?_, fun k => (index k).property, ?_⟩
  · simpa only [finrank_euclideanSpace_fin] using hcard
  · intro μ hμ
    exact planarCoulombClosure_of_radial_preload _ radius hr point inward hRadial
      preload hpos hpreload j (hnonzero j) hμ

/-- Planar radial grasp at a specified positive friction coefficient. -/
theorem exists_planarCoulombClosure_of_maximal_disk
    (body : Set (EuclideanSpace ℝ (Fin 2))) (hbody : IsCompact body)
    (hinterior : (interior body).Nonempty) (hproper : body ≠ Set.univ)
    {μ : ℝ} (hμ : 0 < μ) :
    ∃ (center : EuclideanSpace ℝ (Fin 2)) (radius : ℝ) (J : Type)
        (_ : Fintype J) (contact : J ↪ EuclideanSpace ℝ (Fin 2)),
      0 < radius ∧ closedBall center radius ⊆ body ∧
      Fintype.card J ≤ 3 ∧ (∀ j, contact j ∈ frontier body ∧ dist center (contact j) = radius) ∧
      IsPlanarCoulombClosure (EuclideanSpace.equiv (Fin 2) ℝ center)
        (fun j => EuclideanSpace.equiv (Fin 2) ℝ (contact j))
        (fun j => EuclideanSpace.equiv (Fin 2) ℝ (radius⁻¹ • (center - contact j))) μ := by
  obtain ⟨center, r, J, hJ, contact, hr, hball, hcard, hcontact, hclose⟩ :=
    exists_planarCoulombClosure_all_pos_of_maximal_disk body hbody hinterior hproper
  exact ⟨center, r, J, hJ, contact, hr, hball, hcard, hcontact, hclose μ hμ⟩

/-- Boundary contacts of a ball at a prescribed distance from its center. -/
abbrev BallBoundaryContact {n : ℕ} (body : Set (EuclideanSpace ℝ (Fin n)))
    (center : EuclideanSpace ℝ (Fin n)) (radius : ℝ) :=
  {p : EuclideanSpace ℝ (Fin n) // p ∈ frontier body ∧ dist center p = radius}

/-- Cartesian inward unit direction of a radial ball contact. -/
def ballContactInward {n : ℕ} {body : Set (EuclideanSpace ℝ (Fin n))}
    {center : EuclideanSpace ℝ (Fin n)} {radius : ℝ}
    (p : BallBoundaryContact body center radius) : LeanSolid.Math.Vector n :=
  EuclideanSpace.equiv (Fin n) ℝ (radius⁻¹ • (center - p.val))

/-- A ball contact is at the stated radius along its outward radial line. -/
theorem ballContact_displacement {n : ℕ} {body : Set (EuclideanSpace ℝ (Fin n))}
    {center : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 < r)
    (p : BallBoundaryContact body center r) :
    EuclideanSpace.equiv (Fin n) ℝ p.val - EuclideanSpace.equiv (Fin n) ℝ center =
      -(r • ballContactInward p) := by
  let e := (EuclideanSpace.equiv (Fin n) ℝ).toLinearEquiv
  change e p.val - e center = -(r • e (r⁻¹ • (center - p.val)))
  rw [map_smul, smul_smul, mul_inv_cancel₀ hr.ne', one_smul, ← map_neg, ← map_sub, neg_sub]

/-- In Cartesian coordinates a radial direction at a ball contact is unit. -/
theorem ballContactInward_dot_self {body : Set (EuclideanSpace ℝ (Fin 3))}
    {center : EuclideanSpace ℝ (Fin 3)} {r : ℝ} (hr : 0 < r)
    (p : BallBoundaryContact body center r) :
    ballContactInward p ⬝ᵥ ballContactInward p = 1 := by
  let u := r⁻¹ • (center - p.val)
  have hdist : ‖center - p.val‖ = r := by
    rw [← dist_eq_norm]
    exact p.property.2
  have hnorm : ‖u‖ = 1 := by
    dsimp [u]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), hdist, inv_mul_cancel₀ hr.ne']
  have he : ⟪u, u⟫ = ballContactInward p ⬝ᵥ ballContactInward p := by
    rw [PiLp.inner_apply]
    simp [ballContactInward, u, dotProduct, abs_of_pos hr]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_pow, sq_abs]
    ring
  rw [← he, real_inner_self_eq_norm_sq, hnorm, one_pow]

/-- Distinct parallel directions at ball contacts must be antipodal. -/
theorem ballContactInward_eq_neg_of_parallel_ne {body : Set (EuclideanSpace ℝ (Fin 3))}
    {center : EuclideanSpace ℝ (Fin 3)} {r : ℝ} (hr : 0 < r)
    (p q : BallBoundaryContact body center r)
    (hne : ballContactInward p ≠ ballContactInward q)
    (hcross : crossProduct (ballContactInward p) (ballContactInward q) = 0) :
    ballContactInward q = -ballContactInward p := by
  let n := ballContactInward p
  let m := ballContactInward q
  have hn := ballContactInward_dot_self hr p
  have hm := ballContactInward_dot_self hr q
  have hnn : n ≠ 0 := by
    intro hz
    change n ⬝ᵥ n = 1 at hn
    rw [hz, dotProduct_zero] at hn
    exact zero_ne_one hn
  have hdep : ¬ LinearIndependent ℝ ![n, m] :=
    fun h => (crossProduct_ne_zero_iff_linearIndependent.mpr h) hcross
  rw [LinearIndependent.pair_iff' hnn, not_forall_not] at hdep
  obtain ⟨a, ha⟩ := hdep
  have ha' : m = a • n := ha.symm
  change m ⬝ᵥ m = 1 at hm
  rw [ha', smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at hm
  change n ⬝ᵥ n = 1 at hn
  rw [hn, mul_one] at hm
  have he : a = 1 ∨ a = -1 := by
    have hz : (a - 1) * (a + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp hz with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  rcases he with rfl | rfl
  · exact (hne (by simpa using ha)).elim
  · simpa using ha'

/-- The non-antipodal part of the spatial frictional upper bound. The center
is a local maximizer of distance to the frontier. The chosen nearest contact
directions are assumed admissible in the intended contact model. -/
theorem exists_spatialCoulombClosure_of_nonparallel_ball_contacts
    (body : Set (EuclideanSpace ℝ (Fin 3))) (hbody : IsCompact body)
    (hfrontier : (frontier body).Nonempty) (center : EuclideanSpace ℝ (Fin 3))
    (hmax : IsLocalMax (fun x => infDist x (frontier body)) center)
    (hr : 0 < infDist center (frontier body))
    (hNoParallel : ∀ (p q : BallBoundaryContact body center (infDist center (frontier body))),
      ballContactInward p ≠ ballContactInward q →
      crossProduct (ballContactInward p) (ballContactInward q) ≠ 0)
    {μ : ℝ} (hμ : 0 < μ) :
    ∃ (J : Type) (_ : Fintype J)
        (contact : J ↪ BallBoundaryContact body center (infDist center (frontier body))),
      Fintype.card J ≤ 4 ∧
      IsSpatialCoulombClosure (EuclideanSpace.equiv (Fin 3) ℝ center)
        (fun j => EuclideanSpace.equiv (Fin 3) ℝ (contact j).val)
        (fun j => ballContactInward (contact j)) μ := by
  let r := infDist center (frontier body)
  let C := BallBoundaryContact body center r
  let e := (EuclideanSpace.equiv (Fin 3) ℝ).toLinearEquiv
  let inward (p : C) := ballContactInward p
  let point (p : C) := e p.val
  let normalize : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] LeanSolid.Math.Vector 3 :=
    r⁻¹ • e.toLinearMap
  have hC : IsCompact (frontier body) :=
    hbody.of_isClosed_subset isClosed_frontier hbody.isClosed.frontier_subset
  have hbalance := zero_mem_convexHull_nearestInwardDisplacements
    (frontier body) hC hfrontier center hmax
  have hset : normalize '' nearestInwardDisplacements (frontier body) center = Set.range inward := by
    ext v
    constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      refine ⟨⟨p, hp⟩, ?_⟩
      change e (r⁻¹ • (center - p)) = r⁻¹ • e (center - p)
      exact map_smul e _ _
    · rintro ⟨p, rfl⟩
      refine ⟨center - p.val, ⟨p.val, p.property, rfl⟩, ?_⟩
      change r⁻¹ • e (center - p.val) = e (r⁻¹ • (center - p.val))
      exact (map_smul e _ _).symm
  have hhull : (0 : LeanSolid.Math.Vector 3) ∈ convexHull ℝ (Set.range inward) := by
    rw [← hset, ← normalize.image_convexHull]
    exact ⟨0, hbalance, map_zero normalize⟩
  have hradial (p : C) : point p - e center = -(r • inward p) := ballContact_displacement hr p
  have hnonzero (p : C) : inward p ≠ 0 := by
    intro hz
    have hp := hradial p
    rw [hz, smul_zero, neg_zero] at hp
    have he : p.val = center := e.injective (sub_eq_zero.mp hp)
    have hd := p.property.2
    rw [he, dist_self] at hd
    exact hr.ne' hd.symm
  exact exists_spatialCoulombClosure_card_le_four_of_radial_hull (e center) r hr
    point inward hradial hnonzero hNoParallel hhull hμ

/-- The radial construction at a locally maximal ball either closes with
at most four contacts or produces an antipodal pair to supplement. -/
theorem exists_antipodal_ball_contacts_or_spatialCoulombClosure
    (body : Set (EuclideanSpace ℝ (Fin 3))) (hbody : IsCompact body)
    (hfrontier : (frontier body).Nonempty) (center : EuclideanSpace ℝ (Fin 3))
    (hmax : IsLocalMax (fun x => infDist x (frontier body)) center)
    (hr : 0 < infDist center (frontier body))
    {μ : ℝ} (hμ : 0 < μ) :
    let C := BallBoundaryContact body center (infDist center (frontier body))
    (∃ p q : C, ballContactInward q = -ballContactInward p) ∨
      (∃ (J : Type) (_ : Fintype J) (contact : J ↪ C),
        Fintype.card J ≤ 4 ∧
        IsSpatialCoulombClosure (EuclideanSpace.equiv (Fin 3) ℝ center)
          (fun j => EuclideanSpace.equiv (Fin 3) ℝ (contact j).val)
          (fun j => ballContactInward (contact j)) μ) := by
  let C := BallBoundaryContact body center (infDist center (frontier body))
  by_cases h : ∃ p q : C, ballContactInward q = -ballContactInward p
  · exact Or.inl h
  · right
    apply exists_spatialCoulombClosure_of_nonparallel_ball_contacts
      body hbody hfrontier center hmax hr ?_ hμ
    intro p q hne hz
    exact h ⟨p, q, ballContactInward_eq_neg_of_parallel_ne hr p q hne hz⟩

/-- For a compact spatial body with interior, the maximal-ball construction
produces a radial grasp of at most four fingers or an explicit axial
opposite pair ready for the antipodal construction. -/
theorem exists_maximalBall_antipodal_pair_or_spatialCoulombClosure
    (body : Set (EuclideanSpace ℝ (Fin 3))) (hbody : IsCompact body)
    (hinterior : (interior body).Nonempty) (hproper : body ≠ Set.univ)
    {μ : ℝ} (hμ : 0 < μ) :
    ∃ center : EuclideanSpace ℝ (Fin 3),
      let r := infDist center (frontier body)
      let C := BallBoundaryContact body center r
      0 < r ∧ closedBall center r ⊆ body ∧
      ((∃ p q : C, ballContactInward p ≠ 0 ∧
          ballContactInward q = -ballContactInward p ∧
          EuclideanSpace.equiv (Fin 3) ℝ p.val - EuclideanSpace.equiv (Fin 3) ℝ center =
            -(r • ballContactInward p) ∧
          EuclideanSpace.equiv (Fin 3) ℝ q.val - EuclideanSpace.equiv (Fin 3) ℝ center =
            r • ballContactInward p) ∨
        (∃ (J : Type) (_ : Fintype J) (contact : J ↪ C),
          Fintype.card J ≤ 4 ∧
          IsSpatialCoulombClosure (EuclideanSpace.equiv (Fin 3) ℝ center)
            (fun j => EuclideanSpace.equiv (Fin 3) ℝ (contact j).val)
            (fun j => ballContactInward (contact j)) μ)) := by
  obtain ⟨center, hc, hr, hmax, hball, _⟩ :=
    exists_maximalInscribedBall_with_balanced_contacts body hbody hinterior hproper
  have hf : (frontier body).Nonempty :=
    nonempty_frontier_iff.mpr ⟨hinterior.mono interior_subset, hproper⟩
  have hlocal : IsLocalMax (fun x => infDist x (frontier body)) center :=
    Filter.mem_of_superset (isOpen_interior.mem_nhds hc) (fun _ hx => hmax _ (interior_subset hx))
  refine ⟨center, hr, hball, ?_⟩
  rcases exists_antipodal_ball_contacts_or_spatialCoulombClosure body hbody hf center hlocal hr hμ
    with ⟨p, q, hopp⟩ | hclose
  · left
    have hnonzero : ballContactInward p ≠ 0 := by
      intro hz
      have hn := ballContactInward_dot_self hr p
      rw [hz, dotProduct_zero] at hn
      exact zero_ne_one hn
    refine ⟨p, q, hnonzero, hopp, ballContact_displacement hr p, ?_⟩
    rw [ballContact_displacement hr q, hopp, smul_neg, neg_neg]
  · exact Or.inr hclose

private theorem regularSublevel_euclidean_geometry {n : ℕ}
    (level : LeanSolid.Math.Vector n → ℝ)
    (hcompact : IsCompact {x | level x ≤ 0})
    (hinterior : (interior {x | level x ≤ 0}).Nonempty) (hproper : ∃ x, 0 < level x) :
    let e := EuclideanSpace.equiv (Fin n) ℝ
    let B := e ⁻¹' {x | level x ≤ 0}
    IsCompact B ∧ (interior B).Nonempty ∧ B ≠ Set.univ := by
  let e := EuclideanSpace.equiv (Fin n) ℝ
  let body := {x | level x ≤ 0}
  let B := e ⁻¹' body
  refine ⟨e.toHomeomorph.isCompact_preimage.mpr hcompact, ?_, ?_⟩
  · obtain ⟨x, hx⟩ := hinterior
    refine ⟨e.symm x, ?_⟩
    change e.symm x ∈ interior (e.toHomeomorph ⁻¹' body)
    rw [← e.toHomeomorph.preimage_interior]
    change e (e.symm x) ∈ interior body
    simpa only [e.apply_symm_apply] using hx
  · obtain ⟨x, hx⟩ := hproper
    intro he
    change B = Set.univ at he
    have hxB : e.symm x ∈ B := by rw [he]; exact Set.mem_univ _
    change level (e (e.symm x)) ≤ 0 at hxB
    rw [e.apply_symm_apply] at hxB
    exact hx.not_ge hxB

/-- A regular defining sublevel supplies an admissible radial unit finger
at every boundary contact of a positive-radius inscribed ball. -/
theorem exists_regular_sublevel_radial_contact {n : ℕ} {ι : Type*}
    (point inward : ι → LeanSolid.Math.Vector n) (level : LeanSolid.Math.Vector n → ℝ)
    (D : LeanSolid.Math.Vector n → LeanSolid.Math.Vector n →L[ℝ] ℝ)
    (hlevel : ∀ x, HasFDerivAt level (D x) x)
    (hcontact : ∀ x, level x = 0 →
      ∃ i, point i = x ∧ ∃ c : ℝ, 0 < c ∧
        ∀ v, D x v = -(c * (inward i ⬝ᵥ v)))
    (hunit : ∀ i, ‖(EuclideanSpace.equiv (Fin n) ℝ).symm (inward i)‖ = 1)
    (center : EuclideanSpace ℝ (Fin n)) (r : ℝ) (hr : 0 < r)
    (hball : closedBall center r ⊆ (EuclideanSpace.equiv (Fin n) ℝ) ⁻¹' {x | level x ≤ 0})
    (p : BallBoundaryContact ((EuclideanSpace.equiv (Fin n) ℝ) ⁻¹' {x | level x ≤ 0}) center r) :
    ∃ i, point i = EuclideanSpace.equiv (Fin n) ℝ p.val ∧ inward i = ballContactInward p := by
  let E := EuclideanSpace ℝ (Fin n)
  let e := EuclideanSpace.equiv (Fin n) ℝ
  let body := {x | level x ≤ 0}
  let x := e p.val
  have hxFront : x ∈ frontier body := by
    change p.val ∈ e.toHomeomorph ⁻¹' frontier body
    rw [e.toHomeomorph.preimage_frontier]
    exact p.property.1
  have hcont : Continuous level := continuous_iff_continuousAt.mpr
    (fun y => (hlevel y).continuousAt)
  have hclosed : IsClosed body := isClosed_le hcont continuous_const
  have hxBody : x ∈ body := hclosed.frontier_subset hxFront
  have hxLevel : level x = 0 := by
    apply le_antisymm (show level x ≤ 0 from hxBody)
    by_contra! hxneg
    have hs : IsOpen {y | level y < 0} := isOpen_lt hcont continuous_const
    exact ((mem_frontier_iff_notMem_interior hxBody).1 hxFront)
      (interior_maximal (fun _ hy => (show level _ < 0 from hy).le) hs hxneg)
  obtain ⟨i, hi, c, hc, hD⟩ := hcontact x hxLevel
  let n := e.symm (inward i)
  let K := (-D x).comp e.toContinuousLinearMap
  have hinner (v : E) : ⟪n, v⟫ = inward i ⬝ᵥ e v := by
    rw [PiLp.inner_apply]
    simp [n, e, dotProduct, mul_comm]
  have hK : K = c • innerSL ℝ n := by
    ext v
    change -D x (e v) = c * ⟪n, v⟫
    rw [hD, neg_neg, hinner]
  have hderiv : HasFDerivAt (fun y : E => -level (e y)) (c • innerSL ℝ n) p.val := by
    rw [← hK]
    exact (hlevel x).neg.comp p.val e.toContinuousLinearMap.hasFDerivAt
  have hmin : IsLocalMinOn (fun y : E => -level (e y)) (closedBall center r) p.val := by
    filter_upwards [self_mem_nhdsWithin (s := closedBall center r) (a := p.val)] with y hy
    change -level x ≤ -level (e y)
    rw [hxLevel, neg_zero]
    exact neg_nonneg.mpr (show level (e y) ≤ 0 from hball hy)
  have hpNorm : ‖center - p.val‖ = r := by
    rw [← dist_eq_norm]
    exact p.property.2
  have hradial := inward_eq_radial_of_local_face_minimum center p.val n r c hr hc
    hpNorm (hunit i) _ hmin hderiv
  refine ⟨i, hi, ?_⟩
  change inward i = e (r⁻¹ • (center - p.val))
  rw [hradial, smul_smul, inv_mul_cancel₀ hr.ne', one_smul, e.apply_symm_apply]

/-- The planar three-contact frictional upper bound for a compact regular
defining sublevel set with available inward unit normals. -/
theorem exists_planarCoulombClosure_card_le_three_of_regular_sublevel {ι : Type*}
    (point inward : ι → LeanSolid.Math.Vector 2)
    (level : LeanSolid.Math.Vector 2 → ℝ)
    (D : LeanSolid.Math.Vector 2 → LeanSolid.Math.Vector 2 →L[ℝ] ℝ)
    (hlevel : ∀ x, HasFDerivAt level (D x) x)
    (hcontact : ∀ x, level x = 0 →
      ∃ i, point i = x ∧ ∃ c : ℝ, 0 < c ∧
        ∀ v, D x v = -(c * (inward i ⬝ᵥ v)))
    (hunit : ∀ i, ‖(EuclideanSpace.equiv (Fin 2) ℝ).symm (inward i)‖ = 1)
    (hcompact : IsCompact {x | level x ≤ 0})
    (hinterior : (interior {x | level x ≤ 0}).Nonempty)
    (hproper : ∃ x, 0 < level x)
    {μ : ℝ} (hμ : 0 < μ) :
    ∃ (origin : LeanSolid.Math.Vector 2) (J : Type) (_ : Fintype J) (contact : J → ι),
      Fintype.card J ≤ 3 ∧
        IsPlanarCoulombClosure origin (fun j => point (contact j)) (fun j => inward (contact j)) μ := by
  let e := EuclideanSpace.equiv (Fin 2) ℝ
  let B := e ⁻¹' {x | level x ≤ 0}
  obtain ⟨hBc, hBi, hBp⟩ := regularSublevel_euclidean_geometry level hcompact hinterior hproper
  obtain ⟨center, r, J, _, selected, hr, hball, hcard, hboundary, hclosure⟩ :=
    exists_planarCoulombClosure_of_maximal_disk B hBc hBi hBp hμ
  have havail (j : J) := exists_regular_sublevel_radial_contact
    point inward level D hlevel hcontact hunit center r hr hball ⟨selected j, hboundary j⟩
  choose contact hp hn using havail
  refine ⟨e center, J, inferInstance, contact, hcard, ?_⟩
  have hpoint : (fun j => point (contact j)) = (fun j => e (selected j)) := funext hp
  have hinward : (fun j => inward (contact j)) =
      (fun j => e (r⁻¹ • (center - selected j))) := funext hn
  rwa [hpoint, hinward]

/-- The spatial four-contact frictional upper bound for a compact regular
defining sublevel set with the stated quantitative boundary estimates and
available inward unit normals. The proof starts from a maximal inscribed
ball and handles both the radial and antipodal branches. -/
theorem exists_spatialCoulombClosure_card_le_four_of_regular_sublevel {ι : Type*}
    (point inward : ι → LeanSolid.Math.Vector 3)
    (level : LeanSolid.Math.Vector 3 → ℝ)
    (D : LeanSolid.Math.Vector 3 → LeanSolid.Math.Vector 3 →L[ℝ] ℝ)
    (hlevel : ∀ x, HasFDerivAt level (D x) x)
    (hcontact : ∀ x, level x = 0 →
      ∃ i, point i = x ∧ ∃ c : ℝ, 0 < c ∧
        ∀ v, D x v = -(c * (inward i ⬝ᵥ v)))
    (hunit : ∀ i, ‖(EuclideanSpace.equiv (Fin 3) ℝ).symm (inward i)‖ = 1)
    (hcompact : IsCompact {x | level x ≤ 0})
    (hinterior : (interior {x | level x ≤ 0}).Nonempty)
    (hproper : ∃ x, 0 < level x)
    (C : ℝ) (hdistance : ∀ x, 0 < level x →
      ∃ y, level y = 0 ∧ dist x y ≤ C * level x)
    (hRate : ∀ origin axis, ∃ L : NNReal,
      LipschitzWith L (fun x => D x (rigidVelocity origin 0 axis x)))
    {μ : ℝ} (hμ : 0 < μ) :
    ∃ (origin : LeanSolid.Math.Vector 3) (J : Type) (_ : Fintype J) (contact : J → ι),
      Fintype.card J ≤ 4 ∧
        IsSpatialCoulombClosure origin (fun j => point (contact j)) (fun j => inward (contact j)) μ := by
  let E := EuclideanSpace ℝ (Fin 3)
  let e := EuclideanSpace.equiv (Fin 3) ℝ
  let body := {x | level x ≤ 0}
  let B : Set E := e ⁻¹' body
  obtain ⟨hBcompact, hBinterior, hBproper⟩ := regularSublevel_euclidean_geometry level hcompact hinterior hproper
  obtain ⟨center, hr, hball, hcase⟩ :=
    exists_maximalBall_antipodal_pair_or_spatialCoulombClosure B hBcompact hBinterior hBproper hμ
  let r := infDist center (frontier B)
  let BC := BallBoundaryContact B center r
  have avail (p : BC) : ∃ i, point i = e p.val ∧ inward i = ballContactInward p :=
    exists_regular_sublevel_radial_contact point inward level D hlevel hcontact hunit center r hr hball p
  rcases hcase with ⟨p, q, hn, hOpp, hp, hq⟩ | ⟨J, _, selected, hcard, hclosure⟩
  · obtain ⟨i, hi, hni⟩ := avail p
    obtain ⟨j, hj, hnj⟩ := avail q
    obtain ⟨Lf, hLf⟩ := hRate (e center) (inward i)
    obtain ⟨Lr, hLr⟩ := hRate (e center) (-inward i)
    obtain ⟨count, hcount, contact, hclosure⟩ :=
      exists_contact_coulombClosure_of_regular_sublevel_and_antipodal_pair (e center)
        point inward i j r hr (hni ▸ hn) (by rw [hni, hnj]; exact hOpp)
        (by rw [hi, hni]; exact hp) (by rw [hj, hni]; exact hq) level D hlevel hcontact
        hcompact hinterior C hdistance Lf Lr hLf hLr hμ
    exact ⟨e center, Fin count, inferInstance, contact, by simpa using hcount, hclosure⟩
  · have hselected (j : J) := avail (selected j)
    choose contact hpoint hnormal using hselected
    refine ⟨e center, J, inferInstance, contact, hcard, ?_⟩
    have hp' : (fun j => point (contact j)) = (fun j => e (selected j).val) := funext hpoint
    have hn' : (fun j => inward (contact j)) = (fun j => ballContactInward (selected j)) := funext hnormal
    rwa [hp', hn']

/-- Admissible directions on the inward radial rays suffice for the planar
upper bound. The force directions need not already be unit-scaled. -/
theorem exists_planarCoulombClosure_card_le_three_of_admissible_radial_rays
    (body : Set (EuclideanSpace ℝ (Fin 2)))
    (admissible : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → Prop)
    (hbody : IsCompact body) (hinterior : (interior body).Nonempty) (hproper : body ≠ Set.univ)
    (hray : ∀ (center p : EuclideanSpace ℝ (Fin 2)) (r : ℝ), 0 < r →
      closedBall center r ⊆ body → p ∈ frontier body → dist center p = r →
      ∃ scale > (0 : ℝ), admissible p (scale • (center - p)))
    {μ : ℝ} (hμ : 0 < μ) :
    ∃ (center : EuclideanSpace ℝ (Fin 2)) (J : Type) (_ : Fintype J)
        (contact : J ↪ EuclideanSpace ℝ (Fin 2)) (inward : J → EuclideanSpace ℝ (Fin 2)),
      Fintype.card J ≤ 3 ∧ (∀ j, admissible (contact j) (inward j)) ∧
      IsPlanarCoulombClosure (EuclideanSpace.equiv (Fin 2) ℝ center)
        (fun j => EuclideanSpace.equiv (Fin 2) ℝ (contact j))
        (fun j => EuclideanSpace.equiv (Fin 2) ℝ (inward j)) μ := by
  obtain ⟨center, r, J, _, contact, hr, hball, hcard, hcontact, hclose⟩ :=
    exists_planarCoulombClosure_all_pos_of_maximal_disk body hbody hinterior hproper
  have hchoice (j : J) := hray center (contact j) r hr hball (hcontact j).1 (hcontact j).2
  choose scale hs hadm using hchoice
  let e := EuclideanSpace.equiv (Fin 2) ℝ
  refine ⟨center, J, inferInstance, contact, fun j => scale j • (center - contact j),
    hcard, hadm, ?_⟩
  have h := planarCoulombClosure_all_pos_rescale_normals (e center) (fun j => e (contact j))
    (fun j => e (r⁻¹ • (center - contact j))) (fun j => scale j * r)
    (fun j => mul_pos (hs j) hr) hclose μ hμ
  have he (j : J) : (scale j * r) • e (r⁻¹ • (center - contact j)) =
      e (scale j • (center - contact j)) := by
    rw [map_smul e, map_smul e, smul_smul, mul_assoc, mul_inv_cancel₀ hr.ne', mul_one]
  simpa only [he] using h

/-- The planar three-finger upper bound for compact bodies whose boundary
has the stated smooth, convex, or concave local model. -/
theorem exists_planarCoulombClosure_card_le_three_of_local_contact_models
    (body : Set (EuclideanSpace ℝ (Fin 2)))
    (admissible : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → Prop)
    (hbody : IsCompact body) (hinterior : (interior body).Nonempty) (hproper : body ≠ Set.univ)
    (hlocal : ∀ p ∈ frontier body, HasLocalContactModel body admissible p)
    {μ : ℝ} (hμ : 0 < μ) :
    ∃ (center : EuclideanSpace ℝ (Fin 2)) (J : Type) (_ : Fintype J)
        (contact : J ↪ EuclideanSpace ℝ (Fin 2)) (inward : J → EuclideanSpace ℝ (Fin 2)),
      Fintype.card J ≤ 3 ∧ (∀ j, admissible (contact j) (inward j)) ∧
      IsPlanarCoulombClosure (EuclideanSpace.equiv (Fin 2) ℝ center)
        (fun j => EuclideanSpace.equiv (Fin 2) ℝ (contact j))
        (fun j => EuclideanSpace.equiv (Fin 2) ℝ (inward j)) μ := by
  apply exists_planarCoulombClosure_card_le_three_of_admissible_radial_rays
    body admissible hbody hinterior hproper ?_ hμ
  intro center p r hr hball hp hdist
  rw [dist_eq_norm] at hdist
  exact exists_admissible_radial_ray_of_ball_local_models body admissible center p r hr hdist
    hball (hlocal p hp)

end LeanSolid.RigidBody.Grasping
