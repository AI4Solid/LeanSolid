module

public import LeanSolid.RigidBody.GraspingSeparation
import LeanSolid.RigidBody.GraspingSeven
public import LeanSolid.RigidBody.GraspingInscribedBall
public import LeanSolid.RigidBody.GraspingSupportWidth
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.Analysis.Convex.Strict
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Asymptotics.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Maps.Proper.Basic

/-! # Planar closure by two couples -/

@[expose] public section

noncomputable section

namespace LeanSolid.RigidBody.Grasping

open LeanSolid.Math Set Matrix Filter
open scoped Topology NNReal

/-- A family of planar directions positively spans exactly when no closed
half-plane through the origin contains every direction. -/
theorem planar_positiveSpanning_iff_no_closed_halfPlane {ι : Type*}
    (direction : ι → EuclideanSpace ℝ (Fin 2)) :
    IsPositiveSpanning direction ↔
      ∀ n : EuclideanSpace ℝ (Fin 2), n ≠ 0 → ∃ i, inner ℝ n (direction i) > 0 := by
  classical
  constructor
  · intro h n hn
    by_contra! hside
    apply ((not_positiveSpanning_iff_separator direction).mpr ?_) h
    refine ⟨InnerProductSpace.toDual ℝ _ n, ?_, ?_⟩
    · intro hz
      apply hn
      exact (InnerProductSpace.toDual ℝ _).injective (by simpa using hz)
    · intro i
      rw [InnerProductSpace.toDual_apply_apply]
      exact hside i
  · intro h
    by_contra hspan
    obtain ⟨f, hf, hside⟩ := (not_positiveSpanning_iff_separator direction).mp hspan
    let n := (InnerProductSpace.toDual ℝ _).symm f
    have hn : n ≠ 0 := by
      intro hz
      apply hf
      apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm.injective
      rw [map_zero]
      exact hz
    obtain ⟨i, hi⟩ := h n hn
    rw [InnerProductSpace.toDual_symm_apply] at hi
    exact hi.not_ge (hside i)

/-- The closed-half-plane test is also a test for force closure of a
finite family of planar normals. -/
theorem planar_forceClosure_iff_no_closed_halfPlane {ι : Type*} [Fintype ι]
    (direction : ι → EuclideanSpace ℝ (Fin 2)) :
    IsFormClosure direction ↔
      ∀ n : EuclideanSpace ℝ (Fin 2), n ≠ 0 → ∃ i, inner ℝ n (direction i) > 0 := by
  rw [← planar_positiveSpanning_iff_no_closed_halfPlane]
  constructor
  · intro h x
    obtain ⟨a, ha, he⟩ := h (-x)
    exact ⟨Finset.univ, a, fun i _ => (ha i).le,
      by simpa only [Fintype.linearCombination_apply, neg_neg] using he⟩
  · intro h
    apply (isFormClosure_iff_nonnegative direction).mpr
    intro x
    classical
    obtain ⟨s, a, ha, he⟩ := h (-x)
    let b (i : ι) := if i ∈ s then a i else 0
    refine ⟨b, fun i => ?_, ?_⟩
    · by_cases hi : i ∈ s
      · simpa [b, hi] using ha i hi
      · simp [b, hi]
    · rw [Fintype.linearCombination_apply, ← Finset.sum_subset (s₂ := Finset.univ)
        (Finset.subset_univ s) (fun i _ hi => by simp [b, hi])]
      exact (show (∑ i ∈ s, b i • direction i) = -x from by
        rw [← he]
        exact Finset.sum_congr rfl fun i hi => by simp [b, hi])

/-- A balanced family of planar unit directions without an opposite pair
contains a force-closing triple. The simplex selected by Carathéodory
cannot have zero, one, or two vertices. -/
theorem exists_planar_forceClosure_three_of_balanced_unit_directions {ι : Type*}
    (inward : ι → EuclideanSpace ℝ (Fin 2))
    (hunit : ∀ i, ‖inward i‖ = 1)
    (hopp : ∀ i j, inward i ≠ -inward j)
    (hhull : 0 ∈ convexHull ℝ (Set.range inward)) :
    ∃ contact : Fin 3 ↪ ι, IsFormClosure (fun j => inward (contact j)) := by
  classical
  let E := EuclideanSpace ℝ (Fin 2)
  obtain ⟨J, hJ, dirs, loads, hsubset, hind, hpos, hsum, hzero⟩ :=
    eq_pos_convex_span_of_mem_convexHull hhull
  choose idx hidx using fun j => hsubset (Set.mem_range_self j)
  have hnorm (j : J) : ‖dirs j‖ = 1 := by rw [← hidx]; exact hunit _
  have hcard := hind.card_le_finrank_succ
  have hspanLe : vectorSpan ℝ (Set.range dirs) ≤ Submodule.span ℝ (Set.range dirs) := by
    rw [vectorSpan_def]
    apply Submodule.span_le.mpr
    rintro _ ⟨u, hu, v, hv, rfl⟩
    exact Submodule.sub_mem _ (Submodule.subset_span hu) (Submodule.subset_span hv)
  have hdim : Module.finrank ℝ E = 2 := finrank_euclideanSpace_fin
  have hle : Fintype.card J ≤ 3 := by
    have h := Submodule.finrank_le (vectorSpan ℝ (Set.range dirs))
    change Module.finrank ℝ (vectorSpan ℝ (Set.range dirs)) ≤ Module.finrank ℝ E at h
    omega
  have balance {n : ℕ} (eq : Fintype.card J = n) :
      let e := (Fintype.equivFinOfCardEq eq).symm
      (∑ j : Fin n, loads (e j) • dirs (e j)) = 0 := by
    exact (Equiv.sum_comp _ (fun j => loads j • dirs j)).trans hzero
  have hnot0 : Fintype.card J ≠ 0 := by
    intro hz
    have : IsEmpty J := Fintype.card_eq_zero_iff.mp hz
    simp at hsum
  have hnot1 : Fintype.card J ≠ 1 := by
    intro he
    let e := (Fintype.equivFinOfCardEq he).symm
    have h := balance he
    change (∑ j : Fin 1, loads (e j) • dirs (e j)) = 0 at h
    rw [Fin.sum_univ_one] at h
    have hn : dirs (e 0) ≠ 0 := by
      intro hzero
      have hu := hnorm (e 0)
      rw [hzero, norm_zero] at hu
      exact zero_ne_one hu
    exact smul_ne_zero (hpos _).ne' hn h
  have hnot2 : Fintype.card J ≠ 2 := by
    intro he
    let e := (Fintype.equivFinOfCardEq he).symm
    have h := balance he
    change (∑ j : Fin 2, loads (e j) • dirs (e j)) = 0 at h
    rw [Fin.sum_univ_two] at h
    have hneg := eq_neg_of_add_eq_zero_left h
    have hcoe := congrArg (fun x : E => ‖x‖) hneg
    rw [norm_neg, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (hpos _), abs_of_pos (hpos _), hnorm, hnorm, mul_one, mul_one] at hcoe
    have hsame : loads (e 0) • dirs (e 0) = loads (e 0) • (-dirs (e 1)) := by
      rw [smul_neg, hneg, hcoe]
    have heq := (smul_right_injective E (hpos (e 0)).ne') hsame
    exact hopp (idx (e 0)) (idx (e 1)) (by simpa only [hidx] using heq)
  have hthree : Fintype.card J = 3 := by omega
  let e := (Fintype.equivFinOfCardEq hthree).symm
  let contact : Fin 3 ↪ ι :=
    ⟨fun j => idx (e j), fun a b hab => e.injective (hind.injective
      ((hidx (e a)).symm.trans ((congrArg inward hab).trans (hidx (e b)))))⟩
  have htop : vectorSpan ℝ (Set.range dirs) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have hb := Submodule.finrank_le (vectorSpan ℝ (Set.range dirs))
    change Module.finrank ℝ (vectorSpan ℝ (Set.range dirs)) ≤ Module.finrank ℝ E at hb
    change Module.finrank ℝ (vectorSpan ℝ (Set.range dirs)) = Module.finrank ℝ E
    omega
  have hrange : Set.range (fun j => inward (contact j)) = Set.range dirs := by
    ext x
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨e j, (hidx (e j)).symm⟩
    · rintro ⟨j, rfl⟩
      obtain ⟨k, rfl⟩ := e.surjective j
      exact ⟨k, hidx (e k)⟩
  refine ⟨contact, (isFormClosure_iff _).mpr ⟨?_, fun j => loads (e j), fun j => hpos _, ?_⟩⟩
  · rw [← span_range_eq_top_iff_surjective_fintypeLinearCombination, hrange]
    rw [htop] at hspanLe
    exact top_le_iff.mp hspanLe
  · rw [Fintype.linearCombination_apply]
    change (∑ j : Fin 3, loads (e j) • inward (idx (e j))) = 0
    simpa only [hidx] using balance hthree

/-- The maximal-disk construction gives either two opposite radial contacts
or a force-closing triple of actual boundary contact points. -/
theorem exists_maximalDisk_antipodal_or_forceClosure_three
    (body : Set (EuclideanSpace ℝ (Fin 2))) (hcompact : IsCompact body)
    (hinterior : (interior body).Nonempty) (hproper : body ≠ Set.univ) :
    ∃ center : EuclideanSpace ℝ (Fin 2),
      let r := Metric.infDist center (frontier body)
      let C := BallBoundaryContact body center r
      let inward := fun p : C => r⁻¹ • (center - p.val)
      0 < r ∧ Metric.closedBall center r ⊆ body ∧
        ((∃ p q : C, inward p = -inward q) ∨
          ∃ contact : Fin 3 ↪ C, IsFormClosure (fun j => inward (contact j))) := by
  obtain ⟨center, _, hr, _, hball, hbalance⟩ :=
    exists_maximalInscribedBall_with_balanced_contacts body hcompact hinterior hproper
  let E := EuclideanSpace ℝ (Fin 2)
  let r := Metric.infDist center (frontier body)
  let C := BallBoundaryContact body center r
  let inward (p : C) := r⁻¹ • (center - p.val)
  refine ⟨center, hr, hball, ?_⟩
  by_cases h : ∃ p q : C, inward p = -inward q
  · exact Or.inl h
  · right
    have hunit (p : C) : ‖inward p‖ = 1 := by
      have hp : ‖center - p.val‖ = r := by rw [← dist_eq_norm]; exact p.property.2
      change ‖r⁻¹ • (center - p.val)‖ = 1
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), hp, inv_mul_cancel₀ hr.ne']
    let L : E →ₗ[ℝ] E := r⁻¹ • LinearMap.id
    have he : L '' nearestInwardDisplacements (frontier body) center = Set.range inward := by
      ext x
      constructor
      · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
        exact ⟨⟨p, hp⟩, rfl⟩
      · rintro ⟨p, rfl⟩
        exact ⟨center - p.val, ⟨p.val, p.property, rfl⟩, rfl⟩
    have hhull : 0 ∈ convexHull ℝ (Set.range inward) := by
      rw [← he, ← L.image_convexHull]
      exact ⟨0, hbalance, map_zero L⟩
    exact exists_planar_forceClosure_three_of_balanced_unit_directions
      inward hunit (fun p q hpq => h ⟨p, q, hpq⟩) hhull

/-- The algebraic construction in the last case of Theorem 1 (p. 66).
Two couples span the plane in their force directions and have opposite moments.
Their four constituent wrenches achieve form closure. -/
theorem planar_formClosure_of_two_couples
    (u v : Vector 2) (m₀ m₁ m₂ m₃ : ℝ)
    (hforce : ∀ f : Vector 2, ∃ a b : ℝ, a • u + b • v = f)
    (hpos : 0 < m₀ + m₁) (hneg : m₂ + m₃ < 0) :
    IsFormClosure (![ (u, m₀), (-u, m₁), (v, m₂), (-v, m₃) ] : Fin 4 → PlanarWrench) := by
  let wrench : Fin 4 → PlanarWrench := ![(u, m₀), (-u, m₁), (v, m₂), (-v, m₃)]
  change IsFormClosure wrench
  apply (isFormClosure_iff wrench).mpr
  refine ⟨?_, ![-(m₂ + m₃), -(m₂ + m₃), m₀ + m₁, m₀ + m₁], ?_, ?_⟩
  · intro target
    obtain ⟨a, b, hab⟩ := hforce target.1
    let c := (target.2 - (a * m₀ + b * m₂)) / (m₀ + m₁)
    refine ⟨![a + c, c, b, 0], ?_⟩
    apply Prod.ext
    · funext j
      have hj : a * u j + b * v j = target.1 j := congrFun hab j
      simp [Fintype.linearCombination_apply, Fin.sum_univ_four, wrench]
      linarith
    · have hc : c * (m₀ + m₁) = target.2 - (a * m₀ + b * m₂) :=
        div_mul_cancel₀ _ hpos.ne'
      simp [Fintype.linearCombination_apply, Fin.sum_univ_four, wrench]
      linarith [mul_add c m₀ m₁]
  · intro i
    fin_cases i <;> simp [hpos] <;> linarith
  · apply Prod.ext
    · funext j
      simp [Fintype.linearCombination_apply, Fin.sum_univ_four, wrench]
    · simp [Fintype.linearCombination_apply, Fin.sum_univ_four, wrench]
      ring

/-- Two alternative contacts with opposite moment signs can replace one
contact of a force-closing triple. Each alternative must still close
forces together with the two unchanged, zero-moment contacts. -/
theorem planar_formClosure_of_split_contact
    (u v plus minus : Vector 2) (mp mm : ℝ)
    (hp : 0 < mp) (hm : mm < 0)
    (hplus : IsFormClosure (![u, v, plus] : Fin 3 → Vector 2))
    (hminus : IsFormClosure (![u, v, minus] : Fin 3 → Vector 2)) :
    IsFormClosure (![ (u, 0), (v, 0), (plus, mp), (minus, mm) ] : Fin 4 → PlanarWrench) := by
  let A := Fintype.linearCombination ℝ
    (![ (u, 0), (v, 0), (plus, mp), (minus, mm) ] : Fin 4 → PlanarWrench)
  let P (a : Fin 3 → ℝ) : Fin 4 → ℝ := ![a 0, a 1, a 2, 0]
  let M (a : Fin 3 → ℝ) : Fin 4 → ℝ := ![a 0, a 1, 0, a 2]
  have evalP (a : Fin 3 → ℝ) :
      A (P a) = (Fintype.linearCombination ℝ ![u, v, plus] a, a 2 * mp) := by
    apply Prod.ext <;> simp [A, P, Fintype.linearCombination_apply,
      Fin.sum_univ_four, Fin.sum_univ_three]
  have evalM (a : Fin 3 → ℝ) :
      A (M a) = (Fintype.linearCombination ℝ ![u, v, minus] a, a 2 * mm) := by
    apply Prod.ext <;> simp [A, M, Fintype.linearCombination_apply,
      Fin.sum_univ_four, Fin.sum_univ_three]
  obtain ⟨p, hpos, hpzero⟩ := hplus 0
  obtain ⟨m, hneg, hmzero⟩ := hminus 0
  have hPzero : A (P p) = (0, p 2 * mp) := by rw [evalP, hpzero, neg_zero]
  have hMzero : A (M m) = (0, m 2 * mm) := by rw [evalM, hmzero, neg_zero]
  have hpMoment : 0 < p 2 * mp := mul_pos (hpos 2) hp
  have hmMoment : m 2 * mm < 0 := mul_neg_of_pos_of_neg (hneg 2) hm
  have nonnegP (a : Fin 3 → ℝ) (ha : ∀ i, 0 ≤ a i) : ∀ i, 0 ≤ P a i := by
    intro i
    fin_cases i
    · exact ha 0
    · exact ha 1
    · exact ha 2
    · exact le_rfl
  have nonnegM (a : Fin 3 → ℝ) (ha : ∀ i, 0 ≤ a i) : ∀ i, 0 ≤ M a i := by
    intro i
    fin_cases i
    · exact ha 0
    · exact ha 1
    · exact le_rfl
    · exact ha 2
  apply (isFormClosure_iff_nonnegative _).mpr
  intro external
  obtain ⟨a, ha, he⟩ := hplus external.1
  let residual := -external.2 - a 2 * mp
  have heval : A (P a) = (-external.1, a 2 * mp) := by rw [evalP, he]
  have addMoment (b : Fin 4 → ℝ) (d : ℝ) (hd : d ≠ 0) (hb : A b = (0, d))
      (hload : ∀ i, 0 ≤ b i) (hscale : 0 ≤ residual / d) :
      ∃ load : Fin 4 → ℝ, (∀ i, 0 ≤ load i) ∧ A load = -external := by
    refine ⟨P a + (residual / d) • b, fun i => ?_, ?_⟩
    · exact add_nonneg (nonnegP a (fun j => (ha j).le) i) (mul_nonneg hscale (hload i))
    · rw [map_add, map_smul, heval, hb]
      apply Prod.ext
      · simp [Prod.smul_mk]
      · change a 2 * mp + residual / d * d = -external.2
        rw [div_mul_cancel₀ _ hd]
        dsimp [residual]
        ring
  by_cases hr : 0 ≤ residual
  · exact addMoment (P p) _ hpMoment.ne' hPzero (nonnegP p fun i => (hpos i).le)
      (div_nonneg hr hpMoment.le)
  · apply addMoment (M m) _ hmMoment.ne hMzero (nonnegM m fun i => (hneg i).le)
    rw [div_eq_mul_inv]
    exact mul_nonneg_of_nonpos_of_nonpos (le_of_not_ge hr) (inv_nonpos.mpr hmMoment.le)

/-- Opposite-sign contact limits can have different limiting force directions,
provided both directions close forces with the two fixed contacts. -/
theorem exists_planar_formClosure_of_two_contact_limits
    (available : Set PlanarWrench) (u v wp wm : Vector 2)
    (hbaseP : IsFormClosure (![u, v, wp] : Fin 3 → Vector 2))
    (hbaseM : IsFormClosure (![u, v, wm] : Fin 3 → Vector 2))
    (hplus : wp ∈ closure (Prod.fst '' {a ∈ available | 0 < a.2}))
    (hminus : wm ∈ closure (Prod.fst '' {a ∈ available | a.2 < 0})) :
    ∃ p m : PlanarWrench, p ∈ available ∧ m ∈ available ∧
      IsFormClosure (![ (u, 0), (v, 0), p, m ] : Fin 4 → PlanarWrench) := by
  let triple (x : Vector 2) : Fin 3 → Vector 2 := ![u, v, x]
  have hc : Continuous triple := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_const
    · exact continuous_const
    · exact continuous_id
  let good := {x | IsFormClosure (triple x)}
  have hopen : IsOpen good := (isOpen_setOf_formClosure (ι := Fin 3) (E := Vector 2)).preimage hc
  have hpBase : wp ∈ good := hbaseP
  have hmBase : wm ∈ good := hbaseM
  rw [mem_closure_iff_frequently] at hplus hminus
  obtain ⟨_, ⟨⟨p, hp, rfl⟩, hpGood⟩⟩ := (hplus.and_eventually (hopen.mem_nhds hpBase)).exists
  obtain ⟨_, ⟨⟨m, hm, rfl⟩, hmGood⟩⟩ := (hminus.and_eventually (hopen.mem_nhds hmBase)).exists
  exact ⟨p, m, hp.1, hm.1,
    planar_formClosure_of_split_contact u v p.1 m.1 p.2 m.2 hp.2 hm.2 hpGood hmGood⟩

/-- The two limiting directions may coincide, as at an isolated contact. -/
theorem exists_planar_formClosure_of_split_contact_limits
    (available : Set PlanarWrench) (u v w : Vector 2)
    (hbase : IsFormClosure (![u, v, w] : Fin 3 → Vector 2))
    (hplus : w ∈ closure (Prod.fst '' {a ∈ available | 0 < a.2}))
    (hminus : w ∈ closure (Prod.fst '' {a ∈ available | a.2 < 0})) :
    ∃ p m : PlanarWrench, p ∈ available ∧ m ∈ available ∧
      IsFormClosure (![ (u, 0), (v, 0), p, m ] : Fin 4 → PlanarWrench) :=
  exists_planar_formClosure_of_two_contact_limits available u v w w hbase hbase hplus hminus

/-- A differentiable function with a strict two-sided local minimum
has derivatives of opposite signs arbitrarily close to the minimizer. -/
theorem exists_opposite_derivatives_near_strict_min
    (f rate : ℝ → ℝ) (hf : ∀ t, HasDerivAt f (rate t) t)
    (r : ℝ) (hr : 0 < r)
    (hmin : ∀ t, 0 < |t| → |t| < r → f 0 < f t)
    (ε : ℝ) (hε : 0 < ε) :
    (∃ t, 0 < t ∧ t < ε ∧ 0 < rate t) ∧
      (∃ t, -ε < t ∧ t < 0 ∧ rate t < 0) := by
  let d := min r ε / 2
  have hd : 0 < d := half_pos (lt_min hr hε)
  have hmin₀ : 0 < min r ε := lt_min hr hε
  have hdr : d < r := (half_lt_self hmin₀).trans_le (min_le_left _ _)
  have hdε : d < ε := (half_lt_self hmin₀).trans_le (min_le_right _ _)
  have hright : f 0 < f d := by
    apply hmin
    · rwa [abs_of_pos hd]
    · rwa [abs_of_pos hd]
  have hleft : f 0 < f (-d) := by
    apply hmin
    · rwa [abs_neg, abs_of_pos hd]
    · rwa [abs_neg, abs_of_pos hd]
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
  have hdiff : Differentiable ℝ f := fun x => (hf x).differentiableAt
  obtain ⟨a, ha, hrate⟩ := exists_deriv_eq_slope f hd hc.continuousOn hdiff.differentiableOn
  obtain ⟨b, hb, hrate'⟩ := exists_deriv_eq_slope f (neg_lt_zero.mpr hd)
    hc.continuousOn hdiff.differentiableOn
  rw [(hf a).deriv] at hrate
  rw [(hf b).deriv] at hrate'
  refine ⟨⟨a, ha.1, ha.2.trans hdε, ?_⟩, ⟨b, (neg_lt_neg hdε).trans hb.1, hb.2, ?_⟩⟩
  · rw [hrate]
    exact div_pos (sub_pos.mpr hright) (sub_pos.mpr hd)
  · rw [hrate']
    exact div_neg_of_neg_of_pos (sub_neg.mpr hleft) (sub_pos.mpr (neg_lt_zero.mpr hd))

/-- For an oriented planar contact curve, the derivative of squared
distance from the origin is a positive multiple of the contact moment. -/
theorem planar_distance_sq_hasDerivAt_moment
    (center : Vector 2) (point normal : ℝ → Vector 2) (speed : ℝ → ℝ)
    (h₀ : ∀ t, HasDerivAt (fun s => point s 0) (speed t * normal t 1) t)
    (h₁ : ∀ t, HasDerivAt (fun s => point s 1) (-(speed t * normal t 0)) t)
    (t : ℝ) :
    HasDerivAt (fun s => (point s 0 - center 0) ^ 2 + (point s 1 - center 1) ^ 2)
      (2 * speed t * (planarFinger center (point t) (normal t)).2) t := by
  have hd := (((h₀ t).sub_const (center 0)).pow 2).add
    (((h₁ t).sub_const (center 1)).pow 2)
  apply hd.congr_deriv
  simp only [planarFinger]
  ring

/-- At a strict local distance minimum along a regular contact curve, the
third direction of a force-closing triple admits the required split. -/
theorem exists_planar_formClosure_of_strict_distance_min_contact_curve
    (available : Set PlanarWrench) (center u v : Vector 2)
    (point normal : ℝ → Vector 2) (speed : ℝ → ℝ)
    (hcontinuous : ContinuousAt normal 0) (hspeed : ∀ t, 0 < speed t)
    (h₀ : ∀ t, HasDerivAt (fun s => point s 0) (speed t * normal t 1) t)
    (h₁ : ∀ t, HasDerivAt (fun s => point s 1) (-(speed t * normal t 0)) t)
    (r : ℝ) (hr : 0 < r)
    (hmin : ∀ t, 0 < |t| → |t| < r →
      (point 0 0 - center 0) ^ 2 + (point 0 1 - center 1) ^ 2 <
        (point t 0 - center 0) ^ 2 + (point t 1 - center 1) ^ 2)
    (havailable : ∀ t, |t| < r → planarFinger center (point t) (normal t) ∈ available)
    (hbase : IsFormClosure (![u, v, normal 0] : Fin 3 → Vector 2)) :
    ∃ p m : PlanarWrench, p ∈ available ∧ m ∈ available ∧
      IsFormClosure (![ (u, 0), (v, 0), p, m ] : Fin 4 → PlanarWrench) := by
  have near (ε : ℝ) (hε : 0 < ε) :
      (∃ t, |t| < r ∧ dist (normal 0) (normal t) < ε ∧
        0 < (planarFinger center (point t) (normal t)).2) ∧
      (∃ t, |t| < r ∧ dist (normal 0) (normal t) < ε ∧
        (planarFinger center (point t) (normal t)).2 < 0) := by
    obtain ⟨δ, hδ, hn⟩ := Metric.continuousAt_iff.mp hcontinuous ε hε
    obtain ⟨⟨a, ha, haδ, hapos⟩, ⟨b, hbδ, hb, hbneg⟩⟩ :=
      exists_opposite_derivatives_near_strict_min _ _
        (planar_distance_sq_hasDerivAt_moment center point normal speed h₀ h₁)
        r hr hmin (min r δ) (lt_min hr hδ)
    have hnear (t : ℝ) (ht : |t| < min r δ) :
        |t| < r ∧ dist (normal 0) (normal t) < ε := by
      refine ⟨ht.trans_le (min_le_left _ _), ?_⟩
      rw [dist_comm]
      apply hn
      rw [Real.dist_eq, sub_zero]
      exact ht.trans_le (min_le_right _ _)
    have ha' : |a| < min r δ := by rwa [abs_of_pos ha]
    have hb' : |b| < min r δ := by
      rw [abs_of_neg hb]
      linarith
    refine ⟨⟨a, (hnear a ha').1, (hnear a ha').2, ?_⟩, ⟨b, (hnear b hb').1, (hnear b hb').2, ?_⟩⟩
    · exact pos_of_mul_pos_right hapos (mul_nonneg zero_le_two (hspeed a).le)
    · exact neg_of_mul_neg_right hbneg (mul_nonneg zero_le_two (hspeed b).le)
  apply exists_planar_formClosure_of_split_contact_limits available u v (normal 0) hbase
  · apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨t, ht, hd, hm⟩ := (near ε hε).1
    exact ⟨normal t, ⟨planarFinger center (point t) (normal t), ⟨havailable t ht, hm⟩, rfl⟩, hd⟩
  · apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨t, ht, hd, hm⟩ := (near ε hε).2
    exact ⟨normal t, ⟨planarFinger center (point t) (normal t), ⟨havailable t ht, hm⟩, rfl⟩, hd⟩

/-- Leaving a constant-distance contact arc at its two endpoints supplies
opposite moment signs. Only arbitrarily close increases of squared
distance beyond each endpoint are needed. -/
theorem exists_planar_formClosure_of_contact_arc_ends
    (available : Set PlanarWrench) (center u v : Vector 2)
    (point normal : ℝ → Vector 2) (speed : ℝ → ℝ)
    (left right : ℝ) (hlr : left ≤ right) (r : ℝ) (hr : 0 < r)
    (hcontL : ContinuousAt normal left) (hcontR : ContinuousAt normal right)
    (hspeed : ∀ t, 0 < speed t)
    (h₀ : ∀ t, HasDerivAt (fun s => point s 0) (speed t * normal t 1) t)
    (h₁ : ∀ t, HasDerivAt (fun s => point s 1) (-(speed t * normal t 0)) t)
    (havailable : ∀ t, left - r < t → t < right + r →
      planarFinger center (point t) (normal t) ∈ available)
    (hbaseL : IsFormClosure (![u, v, normal left] : Fin 3 → Vector 2))
    (hbaseR : IsFormClosure (![u, v, normal right] : Fin 3 → Vector 2))
    (hEscape : let f := fun t =>
        (point t 0 - center 0) ^ 2 + (point t 1 - center 1) ^ 2
      ∀ δ > (0 : ℝ),
        (∃ a, left - δ < a ∧ a < left ∧ f left < f a) ∧
        (∃ b, right < b ∧ b < right + δ ∧ f right < f b)) :
    ∃ p m : PlanarWrench, p ∈ available ∧ m ∈ available ∧
      IsFormClosure (![ (u, 0), (v, 0), p, m ] : Fin 4 → PlanarWrench) := by
  let f (t : ℝ) := (point t 0 - center 0) ^ 2 + (point t 1 - center 1) ^ 2
  have hd (t : ℝ) := planar_distance_sq_hasDerivAt_moment center point normal speed h₀ h₁ t
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  have hdiff : Differentiable ℝ f := fun t => (hd t).differentiableAt
  apply exists_planar_formClosure_of_two_contact_limits available u v
    (normal right) (normal left) hbaseR hbaseL
  · apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨δ, hδ, hnear⟩ := Metric.continuousAt_iff.mp hcontR ε hε
    obtain ⟨b, hb, hbδ, hfb⟩ := (hEscape (min r δ) (lt_min hr hδ)).2
    obtain ⟨t, ht, hs⟩ := exists_deriv_eq_slope f hb hc.continuousOn hdiff.differentiableOn
    rw [(hd t).deriv] at hs
    have hpos : 0 < 2 * speed t * (planarFinger center (point t) (normal t)).2 := by
      rw [hs]
      exact div_pos (sub_pos.mpr hfb) (sub_pos.mpr hb)
    have hright : t < right + min r δ := ht.2.trans hbδ
    have hn : dist (normal right) (normal t) < ε := by
      rw [dist_comm]
      apply hnear
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht.1)]
      linarith [min_le_right r δ]
    have hav := havailable t (by linarith [ht.1]) (by linarith [min_le_left r δ])
    exact ⟨normal t, ⟨planarFinger center (point t) (normal t),
      ⟨hav, pos_of_mul_pos_right hpos (mul_nonneg zero_le_two (hspeed t).le)⟩, rfl⟩, hn⟩
  · apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨δ, hδ, hnear⟩ := Metric.continuousAt_iff.mp hcontL ε hε
    obtain ⟨a, haδ, ha, hfa⟩ := (hEscape (min r δ) (lt_min hr hδ)).1
    obtain ⟨t, ht, hs⟩ := exists_deriv_eq_slope f ha hc.continuousOn hdiff.differentiableOn
    rw [(hd t).deriv] at hs
    have hneg : 2 * speed t * (planarFinger center (point t) (normal t)).2 < 0 := by
      rw [hs]
      exact div_neg_of_neg_of_pos (sub_neg.mpr hfa) (sub_pos.mpr ha)
    have hleft : left - min r δ < t := haδ.trans ht.1
    have hn : dist (normal left) (normal t) < ε := by
      rw [dist_comm]
      apply hnear
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht.2)]
      linarith [min_le_right r δ]
    have hav := havailable t (by linarith [min_le_left r δ]) (by linarith [ht.2])
    exact ⟨normal t, ⟨planarFinger center (point t) (normal t),
      ⟨hav, neg_of_mul_neg_right hneg (mul_nonneg zero_le_two (hspeed t).le)⟩, rfl⟩, hn⟩

/-- At a concave vertex, an admissible segment of normal wrenches that
contains the radial wrench strictly between its ends supplies both signs. -/
theorem exists_planar_formClosure_of_concave_contact_segment
    (available : Set PlanarWrench) (u v w : Vector 2) (a b : PlanarWrench)
    (s : ℝ) (hs : 0 < s) (hs₁ : s < 1)
    (hradial : (1 - s) • a + s • b = (w, 0))
    (ha : a.2 ≠ 0)
    (hseg : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (1 - t) • a + t • b ∈ available)
    (hbase : IsFormClosure (![u, v, w] : Fin 3 → Vector 2)) :
    ∃ p m : PlanarWrench, p ∈ available ∧ m ∈ available ∧
      IsFormClosure (![ (u, 0), (v, 0), p, m ] : Fin 4 → PlanarWrench) := by
  let path (t : ℝ) : PlanarWrench := (1 - t) • a + t • b
  have hpath : Continuous path :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hm (t : ℝ) : (path t).2 = (t - s) * (b.2 - a.2) := by
    have hz := congrArg Prod.snd hradial
    change (1 - s) * a.2 + s * b.2 = 0 at hz
    change (1 - t) * a.2 + t * b.2 = _
    linarith
  have hdiff : b.2 - a.2 ≠ 0 := by
    intro hz
    have h := congrArg Prod.snd hradial
    change (1 - s) * a.2 + s * b.2 = 0 at h
    apply ha
    have he : b.2 = a.2 := sub_eq_zero.mp hz
    rw [he] at h
    linarith
  let plus := Prod.fst '' {a ∈ available | 0 < a.2}
  let minus := Prod.fst '' {a ∈ available | a.2 < 0}
  have htend : Filter.Tendsto (fun t => (path t).1) (nhds s) (nhds w) := by
    apply (continuous_fst.comp hpath).tendsto' s w
    exact congrArg Prod.fst hradial
  have outsideRight (S : Set (Vector 2))
      (hS : ∀ t, s < t → t < 1 → (path t).1 ∈ S) : w ∈ closure S := by
    apply mem_closure_of_tendsto (htend.mono_left (show nhdsWithin s (Ioi s) ≤ nhds s from nhdsWithin_le_nhds))
    filter_upwards [Ioo_mem_nhdsGT hs₁] with t ht
    exact hS t ht.1 ht.2
  have outsideLeft (S : Set (Vector 2))
      (hS : ∀ t, 0 < t → t < s → (path t).1 ∈ S) : w ∈ closure S := by
    apply mem_closure_of_tendsto (htend.mono_left (show nhdsWithin s (Iio s) ≤ nhds s from nhdsWithin_le_nhds))
    filter_upwards [Ioo_mem_nhdsLT hs] with t ht
    exact hS t ht.1 ht.2
  apply exists_planar_formClosure_of_split_contact_limits available u v w hbase
  · rcases lt_or_gt_of_ne hdiff with hneg | hpos
    · apply outsideLeft plus
      intro t h0 ht
      exact ⟨path t, ⟨hseg t h0.le (ht.trans hs₁).le,
        by rw [hm]; exact mul_pos_of_neg_of_neg (sub_neg.mpr ht) hneg⟩, rfl⟩
    · apply outsideRight plus
      intro t ht h1
      exact ⟨path t, ⟨hseg t (hs.trans ht).le h1.le,
        by rw [hm]; exact mul_pos (sub_pos.mpr ht) hpos⟩, rfl⟩
  · rcases lt_or_gt_of_ne hdiff with hneg | hpos
    · apply outsideRight minus
      intro t ht h1
      exact ⟨path t, ⟨hseg t (hs.trans ht).le h1.le,
        by rw [hm]; exact mul_neg_of_pos_of_neg (sub_pos.mpr ht) hneg⟩, rfl⟩
    · apply outsideLeft minus
      intro t h0 ht
      exact ⟨path t, ⟨hseg t h0.le (ht.trans hs₁).le,
        by rw [hm]; exact mul_neg_of_neg_of_pos (sub_neg.mpr ht) hpos⟩, rfl⟩

/-- A radial convex combination at a concave vertex lies strictly between
the two incident normals if neither incident wrench is radial. -/
theorem exists_planar_formClosure_of_concave_radial_vertex
    (available : Set PlanarWrench) (center point u v n₁ n₂ : Vector 2)
    (s c : ℝ) (hs : 0 ≤ s) (hs₁ : s ≤ 1)
    (hradial : (1 - s) • n₁ + s • n₂ = c • (center - point))
    (hn₁ : (planarFinger center point n₁).2 ≠ 0)
    (hn₂ : (planarFinger center point n₂).2 ≠ 0)
    (hcontact : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      planarFinger center point ((1 - t) • n₁ + t • n₂) ∈ available)
    (hbase : IsFormClosure (![u, v, c • (center - point)] : Fin 3 → Vector 2)) :
    ∃ p m : PlanarWrench, p ∈ available ∧ m ∈ available ∧
      IsFormClosure (![ (u, 0), (v, 0), p, m ] : Fin 4 → PlanarWrench) := by
  have hw (t : ℝ) :
      (1 - t) • planarFinger center point n₁ + t • planarFinger center point n₂ =
        planarFinger center point ((1 - t) • n₁ + t • n₂) := by
    apply Prod.ext
    · rfl
    · simp only [planarFinger, Prod.smul_mk, Prod.mk_add_mk, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]
      ring
  have hzero : planarFinger center point (c • (center - point)) =
      (c • (center - point), 0) := by
    apply Prod.ext
    · rfl
    · simp only [planarFinger, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      ring
  have h := (hw s).trans (by rw [hradial, hzero])
  have hstrict : 0 < s := lt_of_le_of_ne hs fun he => by
    have hz := congrArg Prod.snd h
    rw [← he] at hz
    exact hn₁ (by simpa using hz)
  have hstrict' : s < 1 := lt_of_le_of_ne hs₁ fun he => by
    have hz := congrArg Prod.snd h
    rw [he] at hz
    exact hn₂ (by simpa using hz)
  exact exists_planar_formClosure_of_concave_contact_segment available u v _
    (planarFinger center point n₁) (planarFinger center point n₂)
    s hstrict hstrict' h hn₁ (fun t ht ht₁ => (hw t).symm ▸ hcontact t ht ht₁) hbase

/-- Four contacts close if their force components span the plane and
there are nonnegative force-balanced loadings of opposite moment signs.
The two moment-producing loadings may share contacts. -/
theorem planar_formClosure_of_nonnegative_opposite_pure_moments
    (wrench : Fin 4 → PlanarWrench)
    (hforce : ∀ f : Vector 2, ∃ a : Fin 4 → ℝ, (∀ i, 0 ≤ a i) ∧
      (Fintype.linearCombination ℝ wrench a).1 = f)
    (plus minus : Fin 4 → ℝ) (hp : ∀ i, 0 ≤ plus i) (hm : ∀ i, 0 ≤ minus i)
    (hp0 : (Fintype.linearCombination ℝ wrench plus).1 = 0)
    (hm0 : (Fintype.linearCombination ℝ wrench minus).1 = 0)
    (hpM : 0 < (Fintype.linearCombination ℝ wrench plus).2)
    (hmM : (Fintype.linearCombination ℝ wrench minus).2 < 0) :
    IsFormClosure wrench := by
  let A := Fintype.linearCombination ℝ wrench
  apply (isFormClosure_iff_nonnegative _).mpr
  intro external
  obtain ⟨a, ha, hfa⟩ := hforce (-external.1)
  let residual := -external.2 - (A a).2
  have shift (b : Fin 4 → ℝ) (hb : ∀ i, 0 ≤ b i) (hb0 : (A b).1 = 0)
      (hbn : (A b).2 ≠ 0) (hscale : 0 ≤ residual / (A b).2) :
      ∃ load : Fin 4 → ℝ, (∀ i, 0 ≤ load i) ∧ A load = -external := by
    refine ⟨a + (residual / (A b).2) • b, fun i => add_nonneg (ha i) (mul_nonneg hscale (hb i)), ?_⟩
    rw [map_add, map_smul]
    apply Prod.ext
    · change (A a).1 + (residual / (A b).2) • (A b).1 = -external.1
      rw [hb0, smul_zero, add_zero]
      exact hfa
    · change (A a).2 + residual / (A b).2 * (A b).2 = -external.2
      rw [div_mul_cancel₀ _ hbn]
      dsimp [residual]
      ring
  by_cases h : 0 ≤ residual
  · exact shift plus hp hp0 hpM.ne' (div_nonneg h hpM.le)
  · apply shift minus hm hm0 hmM.ne
    rw [div_eq_mul_inv]
    exact mul_nonneg_of_nonpos_of_nonpos (le_of_not_ge h) (inv_nonpos.mpr hmM.le)

/-- The single-perturbation construction: keep a positive-moment finger
and two radial fingers, and find a negative-moment finger by leaving a
disk contact on the negative side of an oriented boundary chart. -/
theorem exists_planar_formClosure_of_fixed_positive_and_left_contact
    (available : Set PlanarWrench) (center u v : Vector 2) (fixed : PlanarWrench)
    (hfixedMoment : 0 < fixed.2)
    (point normal : ℝ → Vector 2) (speed : ℝ → ℝ)
    (hcont : ContinuousAt normal 0) (hspeed : ∀ t, 0 < speed t)
    (h₀ : ∀ t, HasDerivAt (fun s => point s 0) (speed t * normal t 1) t)
    (h₁ : ∀ t, HasDerivAt (fun s => point s 1) (-(speed t * normal t 0)) t)
    (r : ℝ) (hr : 0 < r)
    (havailable : ∀ t, -r < t → t < 0 → planarFinger center (point t) (normal t) ∈ available)
    (hbaseFixed : IsFormClosure (![u, v, fixed.1] : Fin 3 → Vector 2))
    (hbaseLimit : IsFormClosure (![u, v, normal 0] : Fin 3 → Vector 2))
    (hEscape : let f := fun t =>
        (point t 0 - center 0) ^ 2 + (point t 1 - center 1) ^ 2
      ∀ δ > (0 : ℝ), ∃ a, -δ < a ∧ a < 0 ∧ f 0 < f a) :
    ∃ moved : PlanarWrench, moved ∈ available ∧ moved.2 < 0 ∧
      IsFormClosure (![ (u, 0), (v, 0), fixed, moved ] : Fin 4 → PlanarWrench) := by
  let f (t : ℝ) := (point t 0 - center 0) ^ 2 + (point t 1 - center 1) ^ 2
  let triple (w : Vector 2) : Fin 3 → Vector 2 := ![u, v, w]
  have htriple : Continuous triple := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_const
    · exact continuous_const
    · exact continuous_id
  have hopen : IsOpen {w | IsFormClosure (triple w)} :=
    (isOpen_setOf_formClosure (ι := Fin 3) (E := Vector 2)).preimage htriple
  have hnear : ∀ᶠ t in nhds (0 : ℝ), IsFormClosure (triple (normal t)) :=
    hcont.eventually (hopen.mem_nhds hbaseLimit)
  obtain ⟨δ, hδ, hnear⟩ := Metric.eventually_nhds_iff.mp hnear
  obtain ⟨a, haδ, ha, hfa⟩ := hEscape (min r δ) (lt_min hr hδ)
  have hd (t : ℝ) := planar_distance_sq_hasDerivAt_moment center point normal speed h₀ h₁ t
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  have hdiff : Differentiable ℝ f := fun t => (hd t).differentiableAt
  obtain ⟨t, ht, hm⟩ := exists_deriv_eq_slope f ha hc.continuousOn hdiff.differentiableOn
  rw [(hd t).deriv] at hm
  have hneg : 2 * speed t * (planarFinger center (point t) (normal t)).2 < 0 := by
    rw [hm]
    exact div_neg_of_neg_of_pos (sub_neg.mpr hfa) (sub_pos.mpr ha)
  let moved := planarFinger center (point t) (normal t)
  have hmoved : moved.2 < 0 := neg_of_mul_neg_right hneg (mul_nonneg zero_le_two (hspeed t).le)
  have hleft : -(min r δ) < t := haδ.trans ht.1
  have hav := havailable t (by linarith [min_le_left r δ]) ht.2
  have hclose : IsFormClosure (triple (normal t)) := by
    apply hnear
    rw [Real.dist_eq, sub_zero, abs_of_neg ht.2]
    linarith [min_le_right r δ]
  exact ⟨moved, hav, hmoved,
    planar_formClosure_of_split_contact u v fixed.1 moved.1 fixed.2 moved.2
      hfixedMoment hmoved hbaseFixed hclose⟩

/-- A maximal interval of contacts at the minimum level has strictly
larger values arbitrarily close outside either endpoint. -/
theorem escape_of_maximal_minimum_interval
    (f : ℝ → ℝ) (level left right : ℝ)
    (hmin : ∀ t, level ≤ f t) (hflat : ∀ t ∈ Icc left right, f t = level)
    (hleft : IsLeast {a | ∀ t ∈ Icc a right, f t = level} left)
    (hright : IsGreatest {b | ∀ t ∈ Icc left b, f t = level} right)
    (δ : ℝ) (hδ : 0 < δ) :
    (∃ a, left - δ < a ∧ a < left ∧ level < f a) ∧
      (∃ b, right < b ∧ b < right + δ ∧ level < f b) := by
  constructor
  · by_contra! hn
    let a := left - δ / 2
    have ha : a < left := by dsimp [a]; linarith
    have ha' : left - δ < a := by dsimp [a]; linarith
    apply ha.not_ge
    apply hleft.2
    intro t ht
    by_cases h : t < left
    · exact le_antisymm (hn t (ha'.trans_le ht.1) h) (hmin t)
    · exact hflat t ⟨le_of_not_gt h, ht.2⟩
  · by_contra! hn
    let b := right + δ / 2
    have hb : right < b := by dsimp [b]; linarith
    have hb' : b < right + δ := by dsimp [b]; linarith
    apply hb.not_ge
    apply hright.2
    intro t ht
    by_cases h : right < t
    · exact le_antisymm (hn t h (ht.2.trans_lt hb')) (hmin t)
    · exact hflat t ⟨ht.1, le_of_not_gt h⟩

/-- The minimum-level component through a contact parameter is a maximal
closed interval when there is a noncontact parameter on each side. The
interval may degenerate to a point. -/
theorem exists_maximal_contact_interval
    (f : ℝ → ℝ) (hf : Continuous f) (level a t₀ b : ℝ)
    (hat : a < t₀) (htb : t₀ < b) (ht : f t₀ = level)
    (ha : f a ≠ level) (hb : f b ≠ level) :
    ∃ left right : ℝ, a < left ∧ left ≤ t₀ ∧ t₀ ≤ right ∧ right < b ∧
      (∀ t ∈ Icc left right, f t = level) ∧
      IsLeast {x | ∀ t ∈ Icc x right, f t = level} left ∧
      IsGreatest {x | ∀ t ∈ Icc left x, f t = level} right := by
  let S := {x | f x = level}
  let C := connectedComponentIn S t₀
  have hS : IsClosed S := isClosed_eq hf continuous_const
  have hsub : C ⊆ S := connectedComponentIn_subset _ _
  have hmem : t₀ ∈ C := mem_connectedComponentIn (show t₀ ∈ S from ht)
  have hconn : IsPreconnected C := isPreconnected_connectedComponentIn
  have hclosed : IsClosed C := by
    apply isClosed_of_closure_subset
    exact hconn.closure.subset_connectedComponentIn (subset_closure hmem)
      (closure_minimal hsub hS)
  have hbound : C ⊆ Ioo a b := by
    intro t htC
    constructor
    · by_contra! h
      exact ha (hsub (hconn.ordConnected.out htC hmem ⟨h, hat.le⟩))
    · by_contra! h
      exact hb (hsub (hconn.ordConnected.out hmem htC ⟨htb.le, h⟩))
  have hcompact : IsCompact C := isCompact_Icc.of_isClosed_subset hclosed
    (hbound.trans Ioo_subset_Icc_self)
  obtain ⟨left, hleft⟩ := hcompact.exists_isLeast ⟨t₀, hmem⟩
  obtain ⟨right, hright⟩ := hcompact.exists_isGreatest ⟨t₀, hmem⟩
  have hL := hleft.2 hmem
  have hR := hright.2 hmem
  have hflat (t : ℝ) (ht' : t ∈ Icc left right) : f t = level :=
    hsub (hconn.ordConnected.out hleft.1 hright.1 ht')
  refine ⟨left, right, (hbound hleft.1).1, hL, hR, (hbound hright.1).2,
    hflat, ⟨hflat, ?_⟩, ⟨hflat, ?_⟩⟩
  · intro x hx
    by_contra! hxL
    have hxs : Icc x right ⊆ S := hx
    have hxc : Icc x right ⊆ C :=
      isPreconnected_Icc.subset_connectedComponentIn ⟨hxL.le.trans hL, hR⟩ hxs
    exact hxL.not_ge (hleft.2 (hxc ⟨le_rfl, hxL.le.trans (hL.trans hR)⟩))
  · intro x hx
    by_contra! hxR
    have hxs : Icc left x ⊆ S := hx
    have hxc : Icc left x ⊆ C :=
      isPreconnected_Icc.subset_connectedComponentIn ⟨hL, hR.trans hxR.le⟩ hxs
    exact hxR.not_ge (hright.2 (hxc ⟨hL.trans (hR.trans hxR.le), le_rfl⟩))

/-- If a positive-period distance profile is not constant at its minimum,
each contact parameter lies in a maximal finite interval of contacts.
Both endpoints admit points of strictly larger distance arbitrarily close
on the outside. -/
theorem exists_contact_interval_and_escape_of_periodic_minimum
    (f : ℝ → ℝ) (hf : Continuous f) (period level t₀ q : ℝ)
    (hp : 0 < period) (hperiod : Function.Periodic f period)
    (hmin : ∀ t, level ≤ f t) (ht : f t₀ = level) (hq : level < f q) :
    ∃ left right : ℝ, left ≤ t₀ ∧ t₀ ≤ right ∧
      (∀ t ∈ Icc left right, f t = level) ∧
      ∀ δ > (0 : ℝ),
        (∃ a, left - δ < a ∧ a < left ∧ f left < f a) ∧
        (∃ b, right < b ∧ b < right + δ ∧ f right < f b) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (|q - t₀| / period)
  have hn' : |q - t₀| < (n : ℝ) * period := (div_lt_iff₀ hp).mp hn
  have ha : q + -((n : ℝ) * period) < t₀ := by
    linarith [le_abs_self (q - t₀)]
  have hb : t₀ < q + (n : ℝ) * period := by
    linarith [neg_abs_le (q - t₀)]
  obtain ⟨left, right, _, hL, hR, _, hflat, hleast, hgreatest⟩ :=
    exists_maximal_contact_interval f hf level _ t₀ _ ha hb ht
      (by rw [hperiod.neg_nat_mul n q]; exact hq.ne')
      (by rw [hperiod.nat_mul n q]; exact hq.ne')
  refine ⟨left, right, hL, hR, hflat, fun δ hδ => ?_⟩
  have hl := hflat left ⟨le_rfl, hL.trans hR⟩
  have hr := hflat right ⟨hL.trans hR, le_rfl⟩
  rw [hl, hr]
  exact escape_of_maximal_minimum_interval f level left right hmin hflat hleast hgreatest δ hδ

/-- A direction with two negative coordinates in the basis of the fixed
forces completes them to a force-closing triple. -/
theorem planar_forceClosure_of_negative_coordinates
    (u v w : Vector 2) (A B : Vector 2 →L[ℝ] ℝ)
    (hcoords : ∀ x, A x • u + B x • v = x)
    (ha : A w < 0) (hb : B w < 0) :
    IsFormClosure (![u, v, w] : Fin 3 → Vector 2) := by
  apply (isFormClosure_iff _).mpr
  refine ⟨?_, ![-A w, -B w, 1], ?_, ?_⟩
  · intro x
    refine ⟨![A x, B x, 0], ?_⟩
    simpa [Fintype.linearCombination_apply, Fin.sum_univ_three] using hcoords x
  · intro i
    fin_cases i
    · exact neg_pos.mpr ha
    · exact neg_pos.mpr hb
    · exact zero_lt_one
  · simp [Fintype.linearCombination_apply, Fin.sum_univ_three, neg_smul, ← neg_add, hcoords]

/-- The negative-coordinate sector cannot be left along a continuous arc
of unit directions unless the arc contains the negative of a fixed force. -/
theorem planar_forceClosure_along_contact_interval
    (u v : Vector 2) (A B : Vector 2 →L[ℝ] ℝ)
    (hcoords : ∀ x, A x • u + B x • v = x)
    (size : Vector 2 → ℝ) (hscale : ∀ a x, size (a • x) = |a| * size x)
    (hu : size u = 1) (hv : size v = 1)
    (normal : ℝ → Vector 2) (left right t₀ : ℝ)
    (ht₀ : t₀ ∈ Icc left right) (hc : ContinuousOn normal (Icc left right))
    (hunit : ∀ t ∈ Icc left right, size (normal t) = 1)
    (hopp : ∀ t ∈ Icc left right, normal t ≠ -u ∧ normal t ≠ -v)
    (ha : A (normal t₀) < 0) (hb : B (normal t₀) < 0) :
    ∀ t ∈ Icc left right, IsFormClosure (![u, v, normal t] : Fin 3 → Vector 2) := by
  let g (t : ℝ) := max (A (normal t)) (B (normal t))
  have hg : ContinuousOn g (Icc left right) :=
    continuous_max.comp_continuousOn
      ((A.continuous.comp_continuousOn hc).prodMk (B.continuous.comp_continuousOn hc))
  have hg₀ : g t₀ < 0 := max_lt ha hb
  have hne (t : ℝ) (ht : t ∈ Icc left right) : g t ≠ 0 := by
    intro hz
    have hleA : A (normal t) ≤ 0 := (le_max_left _ _).trans hz.le
    have hleB : B (normal t) ≤ 0 := (le_max_right _ _).trans hz.le
    rcases le_total (A (normal t)) (B (normal t)) with hAB | hBA
    · have hzB : B (normal t) = 0 := (max_eq_right hAB).symm.trans hz
      have he := hcoords (normal t)
      rw [hzB, zero_smul, add_zero] at he
      have h := congrArg size he
      rw [hscale, hu, mul_one, abs_of_nonpos hleA, hunit t ht] at h
      have heA : A (normal t) = -1 := by linarith
      rw [heA, neg_one_smul] at he
      exact (hopp t ht).1 he.symm
    · have hzA : A (normal t) = 0 := (max_eq_left hBA).symm.trans hz
      have he := hcoords (normal t)
      rw [hzA, zero_smul, zero_add] at he
      have h := congrArg size he
      rw [hscale, hv, mul_one, abs_of_nonpos hleB, hunit t ht] at h
      have heB : B (normal t) = -1 := by linarith
      rw [heB, neg_one_smul] at he
      exact (hopp t ht).2 he.symm
  intro t ht
  have hgt : g t < 0 := by
    by_contra! hpos
    rcases le_total t₀ t with h | h
    · have hsub : Icc t₀ t ⊆ Icc left right :=
        Icc_subset_Icc ht₀.1 ht.2
      obtain ⟨s, hs, he⟩ :=
        intermediate_value_Icc h (hg.mono hsub) (show 0 ∈ Icc (g t₀) (g t) from ⟨hg₀.le, hpos⟩)
      exact hne s (hsub hs) he
    · have hsub : Icc t t₀ ⊆ Icc left right :=
        Icc_subset_Icc ht.1 ht₀.2
      obtain ⟨s, hs, he⟩ :=
        intermediate_value_Icc' h (hg.mono hsub) (show 0 ∈ Icc (g t₀) (g t) from ⟨hg₀.le, hpos⟩)
      exact hne s (hsub hs) he
  exact planar_forceClosure_of_negative_coordinates u v (normal t) A B hcoords
    (lt_of_le_of_lt (le_max_left _ _) hgt) (lt_of_le_of_lt (le_max_right _ _) hgt)

/-- Extract the two negative coordinates directly from a strictly
positive zero-force loading of the original triple. -/
theorem planar_negative_coordinates_of_forceClosure
    (u v w : Vector 2) (A B : Vector 2 →L[ℝ] ℝ)
    (hAu : A u = 1) (hAv : A v = 0) (hBu : B u = 0) (hBv : B v = 1)
    (hclose : IsFormClosure (![u, v, w] : Fin 3 → Vector 2)) :
    A w < 0 ∧ B w < 0 := by
  obtain ⟨a, ha, hz⟩ := hclose 0
  have he : a 0 • u + a 1 • v + a 2 • w = 0 := by
    simpa [Fintype.linearCombination_apply, Fin.sum_univ_three] using hz
  have hA := congrArg A he
  have hB := congrArg B he
  simp only [map_add, map_smul, map_zero, smul_eq_mul, hAu, hAv, hBu, hBv,
    mul_one, mul_zero, add_zero, zero_add] at hA hB
  constructor
  · by_contra! hn
    linarith [ha 0, mul_nonneg (ha 2).le hn]
  · by_contra! hn
    linarith [ha 1, mul_nonneg (ha 2).le hn]

/-- Given an initial force-closing triple, both ends of any contact
interval with no antipodal directions retain force closure with its
two fixed forces. -/
theorem planar_forceClosure_at_contact_interval_ends
    (u v : Vector 2) (A B : Vector 2 →L[ℝ] ℝ)
    (hcoords : ∀ x, A x • u + B x • v = x)
    (hAu : A u = 1) (hAv : A v = 0) (hBu : B u = 0) (hBv : B v = 1)
    (size : Vector 2 → ℝ) (hscale : ∀ a x, size (a • x) = |a| * size x)
    (hu : size u = 1) (hv : size v = 1)
    (normal : ℝ → Vector 2) (left right t₀ : ℝ)
    (ht₀ : t₀ ∈ Icc left right) (hc : ContinuousOn normal (Icc left right))
    (hunit : ∀ t ∈ Icc left right, size (normal t) = 1)
    (hopp : ∀ t ∈ Icc left right, normal t ≠ -u ∧ normal t ≠ -v)
    (hclose : IsFormClosure (![u, v, normal t₀] : Fin 3 → Vector 2)) :
    IsFormClosure (![u, v, normal left] : Fin 3 → Vector 2) ∧
      IsFormClosure (![u, v, normal right] : Fin 3 → Vector 2) := by
  obtain ⟨ha, hb⟩ := planar_negative_coordinates_of_forceClosure u v (normal t₀)
    A B hAu hAv hBu hBv hclose
  have hall := planar_forceClosure_along_contact_interval u v A B hcoords size hscale
    hu hv normal left right t₀ ht₀ hc hunit hopp ha hb
  have hlr := ht₀.1.trans ht₀.2
  exact ⟨hall left ⟨le_rfl, hlr⟩, hall right ⟨hlr, le_rfl⟩⟩

/-- The periodic regular-chart case of the non-antipodal construction.
The contact interval and the two endpoint triples are obtained from
one force-closing triple, rather than supplied separately. -/
theorem exists_planar_formClosure_of_periodic_contact_without_antipodes
    (available : Set PlanarWrench) (center u v : Vector 2)
    (point normal : ℝ → Vector 2) (speed : ℝ → ℝ)
    (hcont : Continuous normal) (hspeed : ∀ t, 0 < speed t)
    (h₀ : ∀ t, HasDerivAt (fun s => point s 0) (speed t * normal t 1) t)
    (h₁ : ∀ t, HasDerivAt (fun s => point s 1) (-(speed t * normal t 0)) t)
    (havailable : ∀ t, planarFinger center (point t) (normal t) ∈ available)
    (A B : Vector 2 →L[ℝ] ℝ) (hcoords : ∀ x, A x • u + B x • v = x)
    (hAu : A u = 1) (hAv : A v = 0) (hBu : B u = 0) (hBv : B v = 1)
    (size : Vector 2 → ℝ) (hscale : ∀ a x, size (a • x) = |a| * size x)
    (hu : size u = 1) (hv : size v = 1)
    (hfixedU : (u, 0) ∈ available) (hfixedV : (v, 0) ∈ available)
    (period level t₀ q : ℝ) (hp : 0 < period)
    (hbase : IsFormClosure (![u, v, normal t₀] : Fin 3 → Vector 2))
    (hprofile : let f := fun t =>
        (point t 0 - center 0) ^ 2 + (point t 1 - center 1) ^ 2
      Function.Periodic f period ∧ (∀ t, level ≤ f t) ∧ f t₀ = level ∧ level < f q ∧
      ∀ t, f t = level → size (normal t) = 1 ∧ normal t ≠ -u ∧ normal t ≠ -v) :
    ∃ p m : PlanarWrench, p ∈ available ∧ m ∈ available ∧
      (∀ i, (![ (u, 0), (v, 0), p, m ] : Fin 4 → PlanarWrench) i ∈ available) ∧
      IsFormClosure (![ (u, 0), (v, 0), p, m ] : Fin 4 → PlanarWrench) := by
  let f (t : ℝ) := (point t 0 - center 0) ^ 2 + (point t 1 - center 1) ^ 2
  have hcf : Continuous f := continuous_iff_continuousAt.mpr fun t =>
    (planar_distance_sq_hasDerivAt_moment center point normal speed h₀ h₁ t).continuousAt
  obtain ⟨hperiod, hmin, ht₀, hq, hnormal⟩ := hprofile
  obtain ⟨left, right, hL, hR, hflat, hEscape⟩ :=
    exists_contact_interval_and_escape_of_periodic_minimum f hcf period level t₀ q
      hp hperiod hmin ht₀ hq
  obtain ⟨hleft, hright⟩ := planar_forceClosure_at_contact_interval_ends u v A B hcoords
    hAu hAv hBu hBv size hscale hu hv normal left right t₀ ⟨hL, hR⟩ hcont.continuousOn
    (fun t ht => (hnormal t (hflat t ht)).1)
    (fun t ht => (hnormal t (hflat t ht)).2) hbase
  obtain ⟨p, m, hP, hM, hclose⟩ := exists_planar_formClosure_of_contact_arc_ends
    available center u v point normal speed left right (hL.trans hR) 1 zero_lt_one
    hcont.continuousAt hcont.continuousAt hspeed h₀ h₁
    (fun t _ _ => havailable t) hleft hright hEscape
  refine ⟨p, m, hP, hM, ?_, hclose⟩
  intro i
  fin_cases i
  · exact hfixedU
  · exact hfixedV
  · exact hP
  · exact hM

/-- In a force-closing planar triple, removing the third force leaves
a basis. Eliminate its coefficient by subtracting a multiple of the
strictly positive zero-force loading. -/
theorem planar_coordinate_maps_of_forceClosure (u v w : Vector 2)
    (hclose : IsFormClosure (![u, v, w] : Fin 3 → Vector 2)) :
    ∃ A B : Vector 2 →L[ℝ] ℝ, (∀ x, A x • u + B x • v = x) ∧
      A u = 1 ∧ A v = 0 ∧ B u = 0 ∧ B v = 1 := by
  let L := Fintype.linearCombination ℝ (![u, v, w] : Fin 3 → Vector 2)
  let M := Fintype.linearCombination ℝ (![u, v] : Fin 2 → Vector 2)
  obtain ⟨hsurj, p, hp, hpzero⟩ := (isFormClosure_iff _).mp hclose
  have hM : Function.Surjective M := by
    intro x
    obtain ⟨a, ha⟩ := hsurj x
    let b := a - (a 2 / p 2) • p
    have hb : L b = x := by
      change L (a - (a 2 / p 2) • p) = x
      rw [map_sub, map_smul]
      change L a = x at ha
      change L p = 0 at hpzero
      rw [ha, hpzero, smul_zero, sub_zero]
    have hb₂ : b 2 = 0 := by
      change a 2 - (a 2 / p 2) * p 2 = 0
      rw [div_mul_cancel₀ _ (hp 2).ne', sub_self]
    refine ⟨![b 0, b 1], ?_⟩
    simpa [L, M, Fintype.linearCombination_apply, Fin.sum_univ_two,
      Fin.sum_univ_three, hb₂] using hb
  let e := (LinearEquiv.ofBijective M ⟨LinearMap.injective_iff_surjective.mpr hM, hM⟩).toContinuousLinearEquiv
  let A := (ContinuousLinearMap.proj (0 : Fin 2)).comp e.symm.toContinuousLinearMap
  let B := (ContinuousLinearMap.proj (1 : Fin 2)).comp e.symm.toContinuousLinearMap
  have hEval (x : Vector 2) : e x = x 0 • u + x 1 • v := by
    change M x = _
    simp [M, Fintype.linearCombination_apply, Fin.sum_univ_two]
  have hu : e (![1, 0] : Vector 2) = u := by rw [hEval]; simp
  have hv : e (![0, 1] : Vector 2) = v := by rw [hEval]; simp
  have hue : e.symm u = (![1, 0] : Vector 2) := by rw [← hu, e.symm_apply_apply]
  have hve : e.symm v = (![0, 1] : Vector 2) := by rw [← hv, e.symm_apply_apply]
  refine ⟨A, B, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    change (e.symm x) 0 • u + (e.symm x) 1 • v = x
    rw [← hEval, e.apply_symm_apply]
  · change (e.symm u) 0 = 1
    rw [hue]
    rfl
  · change (e.symm v) 0 = 0
    rw [hve]
    rfl
  · change (e.symm u) 1 = 0
    rw [hue]
    rfl
  · change (e.symm v) 1 = 1
    rw [hve]
    rfl

/-- The periodic unit-normal construction needs no supplied coordinate maps. -/
theorem exists_planar_formClosure_of_unit_periodic_contact_without_antipodes
    (available : Set PlanarWrench) (center u v : Vector 2)
    (point normal : ℝ → Vector 2) (speed : ℝ → ℝ)
    (hcont : Continuous normal) (hspeed : ∀ t, 0 < speed t)
    (h₀ : ∀ t, HasDerivAt (fun s => point s 0) (speed t * normal t 1) t)
    (h₁ : ∀ t, HasDerivAt (fun s => point s 1) (-(speed t * normal t 0)) t)
    (havailable : ∀ t, planarFinger center (point t) (normal t) ∈ available)
    (hu : ‖(EuclideanSpace.equiv (Fin 2) ℝ).symm u‖ = 1)
    (hv : ‖(EuclideanSpace.equiv (Fin 2) ℝ).symm v‖ = 1)
    (hfixedU : (u, 0) ∈ available) (hfixedV : (v, 0) ∈ available)
    (period level t₀ q : ℝ) (hp : 0 < period)
    (hbase : IsFormClosure (![u, v, normal t₀] : Fin 3 → Vector 2))
    (hprofile : let f := fun t =>
        (point t 0 - center 0) ^ 2 + (point t 1 - center 1) ^ 2
      Function.Periodic f period ∧ (∀ t, level ≤ f t) ∧ f t₀ = level ∧ level < f q ∧
      ∀ t, f t = level → ‖(EuclideanSpace.equiv (Fin 2) ℝ).symm (normal t)‖ = 1 ∧ normal t ≠ -u ∧ normal t ≠ -v) :
    ∃ p m : PlanarWrench, p ∈ available ∧ m ∈ available ∧
      (∀ i, (![ (u, 0), (v, 0), p, m ] : Fin 4 → PlanarWrench) i ∈ available) ∧
      IsFormClosure (![ (u, 0), (v, 0), p, m ] : Fin 4 → PlanarWrench) := by
  obtain ⟨A, B, hcoords, hAu, hAv, hBu, hBv⟩ :=
    planar_coordinate_maps_of_forceClosure u v (normal t₀) hbase
  let e := (EuclideanSpace.equiv (Fin 2) ℝ).symm
  let size (x : Vector 2) := ‖e x‖
  have hscale (a : ℝ) (x : Vector 2) : size (a • x) = |a| * size x := by
    change ‖e (a • x)‖ = _
    rw [map_smul, norm_smul, Real.norm_eq_abs]
  exact exists_planar_formClosure_of_periodic_contact_without_antipodes
    available center u v point normal speed hcont hspeed h₀ h₁ havailable
    A B hcoords hAu hAv hBu hBv size hscale hu hv hfixedU hfixedV
    period level t₀ q hp hbase hprofile

/-- A differentiable periodic function that takes two distinct values
has derivatives of both signs. -/
theorem exists_opposite_derivatives_of_periodic
    (f rate : ℝ → ℝ) (hd : ∀ t, HasDerivAt f (rate t) t)
    (period low high : ℝ) (hp : 0 < period) (hper : Function.Periodic f period)
    (hval : f low < f high) :
    (∃ a, 0 < rate a) ∧ ∃ b, rate b < 0 := by
  obtain ⟨n, hn⟩ := exists_nat_gt (|high - low| / period)
  have hdist : |high - low| < (n : ℝ) * period := (div_lt_iff₀ hp).mp hn
  have hL : high + -((n : ℝ) * period) < low := by linarith [le_abs_self (high - low)]
  have hR : low < high + (n : ℝ) * period := by linarith [neg_abs_le (high - low)]
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  have hdiff : Differentiable ℝ f := fun t => (hd t).differentiableAt
  obtain ⟨a, _, ha⟩ := exists_deriv_eq_slope f hR hc.continuousOn hdiff.differentiableOn
  obtain ⟨b, _, hb⟩ := exists_deriv_eq_slope f hL hc.continuousOn hdiff.differentiableOn
  rw [(hd a).deriv, hper.nat_mul n high] at ha
  rw [(hd b).deriv, hper.neg_nat_mul n high] at hb
  exact ⟨⟨a, ha ▸ div_pos (sub_pos.mpr hval) (sub_pos.mpr hR)⟩,
    ⟨b, hb ▸ div_neg_of_neg_of_pos (sub_neg.mpr hval) (sub_pos.mpr hL)⟩⟩

/-- Two Euclidean unit directions that are neither equal nor opposite
span the plane. -/
theorem planar_span_of_unit_ne_and_ne_neg (u v : Vector 2)
    (hu : ‖(EuclideanSpace.equiv (Fin 2) ℝ).symm u‖ = 1)
    (hv : ‖(EuclideanSpace.equiv (Fin 2) ℝ).symm v‖ = 1)
    (hne : v ≠ u) (hopp : v ≠ -u) :
    ∀ f : Vector 2, ∃ a b : ℝ, a • u + b • v = f := by
  let e := (EuclideanSpace.equiv (Fin 2) ℝ).symm
  have hu0 : u ≠ 0 := by
    intro h
    rw [h, map_zero, norm_zero] at hu
    exact zero_ne_one hu
  have hind : LinearIndependent ℝ (![u, v] : Fin 2 → Vector 2) := by
    apply (LinearIndependent.pair_iff' hu0).mpr
    intro c hc
    have h := congrArg (fun x : Vector 2 => ‖e x‖) hc
    change ‖e (c • u)‖ = ‖e v‖ at h
    rw [map_smul, norm_smul, Real.norm_eq_abs] at h
    change ‖e u‖ = 1 at hu
    change ‖e v‖ = 1 at hv
    rw [hu, hv, mul_one] at h
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp h with h | h
    · exact hne (by simpa [h] using hc.symm)
    · exact hopp (by simpa [h] using hc.symm)
  have htop := hind.span_eq_top_of_card_eq_finrank' (by
    simp [LeanSolid.Math.Vector])
  intro x
  have hs : Function.Surjective (Fintype.linearCombination ℝ (![u, v] : Fin 2 → Vector 2)) := by
    rw [← span_range_eq_top_iff_surjective_fintypeLinearCombination, htop]
  obtain ⟨c, hc⟩ := hs x
  exact ⟨c 0, c 1, by simpa [Fintype.linearCombination_apply, Fin.sum_univ_two] using hc⟩

/-- On an oriented centrally symmetric boundary chart, opposite points
supply zero-force pairs with equal moments. A nonconstant distance
profile supplies pairs of both moment signs. The final hypothesis says
that equal or opposite normals carry the same moment, as happens when
each inward normal determines a unique contact and the chart is central. -/
theorem exists_planar_formClosure_of_central_contact_chart
    (available : Set PlanarWrench) (center : Vector 2)
    (point normal : ℝ → Vector 2) (speed : ℝ → ℝ)
    (period half low high : ℝ) (hp : 0 < period)
    (hspeed : ∀ t, 0 < speed t)
    (h₀ : ∀ t, HasDerivAt (fun s => point s 0) (speed t * normal t 1) t)
    (h₁ : ∀ t, HasDerivAt (fun s => point s 1) (-(speed t * normal t 0)) t)
    (hunit : ∀ t, ‖(EuclideanSpace.equiv (Fin 2) ℝ).symm (normal t)‖ = 1)
    (hpoint : ∀ t, point (t + half) - center = -(point t - center))
    (hnormal : ∀ t, normal (t + half) = -normal t)
    (havailable : ∀ t, planarFinger center (point t) (normal t) ∈ available)
    (hprofile : let f := fun t =>
        (point t 0 - center 0) ^ 2 + (point t 1 - center 1) ^ 2
      Function.Periodic f period ∧ f low < f high)
    (hmatch : ∀ a b, normal b = normal a ∨ normal b = -normal a →
      (planarFinger center (point b) (normal b)).2 =
        (planarFinger center (point a) (normal a)).2) :
    ∃ wrench : Fin 4 → PlanarWrench,
      (∀ i, wrench i ∈ available) ∧ IsFormClosure wrench := by
  let W (t : ℝ) := planarFinger center (point t) (normal t)
  obtain ⟨hper, hval⟩ := hprofile
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := exists_opposite_derivatives_of_periodic _ _
    (planar_distance_sq_hasDerivAt_moment center point normal speed h₀ h₁)
    period low high hp hper hval
  have hmA : 0 < (W a).2 := pos_of_mul_pos_right ha (mul_nonneg zero_le_two (hspeed a).le)
  have hmB : (W b).2 < 0 := neg_of_mul_neg_right hb (mul_nonneg zero_le_two (hspeed b).le)
  have hne : normal b ≠ normal a := fun h => hmA.not_ge ((hmatch a b (Or.inl h)) ▸ hmB.le)
  have hopp : normal b ≠ -normal a := fun h => hmA.not_ge ((hmatch a b (Or.inr h)) ▸ hmB.le)
  have hspan := planar_span_of_unit_ne_and_ne_neg (normal a) (normal b) (hunit a) (hunit b) hne hopp
  have hpair (t : ℝ) : W (t + half) = (-normal t, (W t).2) := by
    apply Prod.ext
    · exact hnormal t
    · have hX := congrFun (hpoint t) (0 : Fin 2)
      have hY := congrFun (hpoint t) (1 : Fin 2)
      change point (t + half) 0 - center 0 = -(point t 0 - center 0) at hX
      change point (t + half) 1 - center 1 = -(point t 1 - center 1) at hY
      simp only [W, planarFinger, hnormal, hX, hY, Pi.neg_apply]
      ring
  refine ⟨![W a, W (a + half), W b, W (b + half)], ?_, ?_⟩
  · intro i
    fin_cases i
    · exact havailable a
    · exact havailable (a + half)
    · exact havailable b
    · exact havailable (b + half)
  · rw [hpair, hpair]
    exact planar_formClosure_of_two_couples (normal a) (normal b) _ _ _ _ hspan
      (add_pos hmA hmA) (add_neg hmB hmB)

/-- Strict supporting lines make contact positions unique for each normal. -/
theorem exists_planar_formClosure_of_strictly_supported_central_chart
    (available : Set PlanarWrench) (center : Vector 2)
    (point normal : ℝ → Vector 2) (speed : ℝ → ℝ)
    (period half low high : ℝ) (hp : 0 < period)
    (hspeed : ∀ t, 0 < speed t)
    (h₀ : ∀ t, HasDerivAt (fun s => point s 0) (speed t * normal t 1) t)
    (h₁ : ∀ t, HasDerivAt (fun s => point s 1) (-(speed t * normal t 0)) t)
    (hunit : ∀ t, ‖(EuclideanSpace.equiv (Fin 2) ℝ).symm (normal t)‖ = 1)
    (hpoint : ∀ t, point (t + half) - center = -(point t - center))
    (hnormal : ∀ t, normal (t + half) = -normal t)
    (havailable : ∀ t, planarFinger center (point t) (normal t) ∈ available)
    (hprofile : let f := fun t =>
        (point t 0 - center 0) ^ 2 + (point t 1 - center 1) ^ 2
      Function.Periodic f period ∧ f low < f high)
    (hsupport : ∀ a b, point b ≠ point a → 0 < normal a ⬝ᵥ (point b - point a)) :
    ∃ wrench : Fin 4 → PlanarWrench,
      (∀ i, wrench i ∈ available) ∧ IsFormClosure wrench := by
  have hunique (a b : ℝ) (hn : normal b = normal a) : point b = point a := by
    by_contra h
    have hp := hsupport a b h
    have hm := hsupport b a (Ne.symm h)
    rw [hn, ← neg_sub, dotProduct_neg] at hm
    linarith
  apply exists_planar_formClosure_of_central_contact_chart available center point normal speed
    period half low high hp hspeed h₀ h₁ hunit hpoint hnormal havailable hprofile
  intro a b hn
  rcases hn with he | he
  · rw [he, hunique a b he]
  · have hSame : normal b = normal (a + half) := he.trans (hnormal a).symm
    rw [hunique (a + half) b hSame, he]
    have hX := congrFun (hpoint a) (0 : Fin 2)
    have hY := congrFun (hpoint a) (1 : Fin 2)
    change point (a + half) 0 - center 0 = -(point a 0 - center 0) at hX
    change point (a + half) 1 - center 1 = -(point a 1 - center 1) at hY
    simp only [planarFinger, hX, hY, Pi.neg_apply]
    ring

/-- For opposite normal directions in a normal-angle chart, the
derivative of signed support width is the moment of the unit couple. -/
theorem planar_support_width_hasDerivAt_couple
    (center : Vector 2) (point normal : ℝ → Vector 2) (speed : ℝ → ℝ) (half : ℝ)
    (h₀ : ∀ t, HasDerivAt (fun s => point s 0) (speed t * normal t 1) t)
    (h₁ : ∀ t, HasDerivAt (fun s => point s 1) (-(speed t * normal t 0)) t)
    (hn₀ : ∀ t, HasDerivAt (fun s => normal s 0) (normal t 1) t)
    (hn₁ : ∀ t, HasDerivAt (fun s => normal s 1) (-normal t 0) t)
    (hOpp : ∀ t, normal (t + half) = -normal t)
    (t : ℝ) :
    HasDerivAt (fun s => normal s ⬝ᵥ (point s - point (s + half)))
      ((planarFinger center (point t) (normal t)).2 +
        (planarFinger center (point (t + half)) (normal (t + half))).2) t := by
  have hs : HasDerivAt (fun s : ℝ => s + half) 1 t := (hasDerivAt_id t).add_const half
  have hq₀ := (h₀ (t + half)).comp t hs
  have hq₁ := (h₁ (t + half)).comp t hs
  have hd := ((hn₀ t).mul ((h₀ t).sub hq₀)).add ((hn₁ t).mul ((h₁ t).sub hq₁))
  have he : (fun s => normal s ⬝ᵥ (point s - point (s + half))) =
      fun s => normal s 0 * (point s 0 - point (s + half) 0) +
        normal s 1 * (point s 1 - point (s + half) 1) := by
    funext s
    simp [dotProduct, Fin.sum_univ_two, Pi.sub_apply]
  rw [he]
  apply hd.congr_deriv
  simp only [planarFinger, Pi.sub_apply, Function.comp_apply, hOpp, Pi.neg_apply, mul_one]
  ring

/-- Two admissible opposite pairs with opposite net moment signs close
the planar grasp. The chart has unique positions for repeated normals. -/
theorem exists_planar_formClosure_of_opposite_couple_signs
    (available : Set PlanarWrench) (center : Vector 2)
    (point normal : ℝ → Vector 2)
    (half : ℝ)
    (hOpp : ∀ t, normal (t + half) = -normal t)
    (hunit : ∀ t, ‖(EuclideanSpace.equiv (Fin 2) ℝ).symm (normal t)‖ = 1)
    (hunique : ∀ a b, normal b = normal a → point b = point a)
    (hpos : let W := fun t => planarFinger center (point t) (normal t)
      ∃ t, W t ∈ available ∧ W (t + half) ∈ available ∧
        0 < (W t).2 + (W (t + half)).2)
    (hneg : let W := fun t => planarFinger center (point t) (normal t)
      ∃ t, W t ∈ available ∧ W (t + half) ∈ available ∧
        (W t).2 + (W (t + half)).2 < 0) :
    ∃ wrench : Fin 4 → PlanarWrench, (∀ i, wrench i ∈ available) ∧ IsFormClosure wrench := by
  let W (t : ℝ) := planarFinger center (point t) (normal t)
  obtain ⟨a, ha₀, ha₁, ha⟩ := hpos
  obtain ⟨b, hb₀, hb₁, hb⟩ := hneg
  have same (s t : ℝ) (he : normal t = normal s) : W t = W s := by
    dsimp [W]
    rw [he, hunique s t he]
  have opp (s t : ℝ) (he : normal t = -normal s) : W t = W (s + half) :=
    same (s + half) t (he.trans (hOpp s).symm)
  have hne : normal b ≠ normal a := by
    intro he
    have hsecond : normal (b + half) = normal (a + half) := by rw [hOpp, hOpp, he]
    change (W b).2 + (W (b + half)).2 < 0 at hb
    rw [same a b he, same (a + half) (b + half) hsecond] at hb
    exact ha.not_ge hb.le
  have hneg : normal b ≠ -normal a := by
    intro he
    have hsecond : normal (b + half) = normal a := by rw [hOpp, he, neg_neg]
    change (W b).2 + (W (b + half)).2 < 0 at hb
    rw [opp a b he, same a (b + half) hsecond, add_comm] at hb
    exact ha.not_ge hb.le
  have hspan := planar_span_of_unit_ne_and_ne_neg (normal a) (normal b)
    (hunit a) (hunit b) hne hneg
  have hpair (t : ℝ) : W (t + half) = (-normal t, (W (t + half)).2) :=
    Prod.ext (hOpp t) rfl
  refine ⟨![W a, W (a + half), W b, W (b + half)], ?_, ?_⟩
  · intro i
    fin_cases i
    · exact ha₀
    · exact ha₁
    · exact hb₀
    · exact hb₁
  · have h := planar_formClosure_of_two_couples (normal a) (normal b)
      (W a).2 (W (a + half)).2 (W b).2 (W (b + half)).2 hspan ha hb
    convert h using 1
    funext i
    fin_cases i
    · rfl
    · exact hpair a
    · rfl
    · exact hpair b

/-- Opposite supporting fingers close when their periodic signed width varies. -/
theorem exists_planar_formClosure_of_varying_support_width_of_deriv
    (available : Set PlanarWrench) (center : Vector 2)
    (point normal : ℝ → Vector 2)
    (period half low high : ℝ) (hp : 0 < period)
    (hd : ∀ t, HasDerivAt (fun s => normal s ⬝ᵥ (point s - point (s + half)))
      ((planarFinger center (point t) (normal t)).2 +
        (planarFinger center (point (t + half)) (normal (t + half))).2) t)
    (hOpp : ∀ t, normal (t + half) = -normal t)
    (hunit : ∀ t, ‖(EuclideanSpace.equiv (Fin 2) ℝ).symm (normal t)‖ = 1)
    (hunique : ∀ a b, normal b = normal a → point b = point a)
    (havailable : ∀ t, planarFinger center (point t) (normal t) ∈ available)
    (hprofile : let width := fun s => normal s ⬝ᵥ (point s - point (s + half))
      Function.Periodic width period ∧ width low < width high) :
    ∃ wrench : Fin 4 → PlanarWrench, (∀ i, wrench i ∈ available) ∧ IsFormClosure wrench := by
  obtain ⟨hper, hval⟩ := hprofile
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ :=
    exists_opposite_derivatives_of_periodic _ _ hd period low high hp hper hval
  exact exists_planar_formClosure_of_opposite_couple_signs available center point normal half
    hOpp hunit hunique
    ⟨a, havailable a, havailable (a + half), ha⟩
    ⟨b, havailable b, havailable (b + half), hb⟩

/-- A differentiable contact chart supplies the support-width derivative. -/
theorem exists_planar_formClosure_of_varying_support_width
    (available : Set PlanarWrench) (center : Vector 2)
    (point normal : ℝ → Vector 2) (speed : ℝ → ℝ)
    (period half low high : ℝ) (hp : 0 < period)
    (h₀ : ∀ t, HasDerivAt (fun s => point s 0) (speed t * normal t 1) t)
    (h₁ : ∀ t, HasDerivAt (fun s => point s 1) (-(speed t * normal t 0)) t)
    (hn₀ : ∀ t, HasDerivAt (fun s => normal s 0) (normal t 1) t)
    (hn₁ : ∀ t, HasDerivAt (fun s => normal s 1) (-normal t 0) t)
    (hOpp : ∀ t, normal (t + half) = -normal t)
    (hunit : ∀ t, ‖(EuclideanSpace.equiv (Fin 2) ℝ).symm (normal t)‖ = 1)
    (hunique : ∀ a b, normal b = normal a → point b = point a)
    (havailable : ∀ t, planarFinger center (point t) (normal t) ∈ available)
    (hprofile : let width := fun s => normal s ⬝ᵥ (point s - point (s + half))
      Function.Periodic width period ∧ width low < width high) :
    ∃ wrench : Fin 4 → PlanarWrench, (∀ i, wrench i ∈ available) ∧ IsFormClosure wrench := by
  exact exists_planar_formClosure_of_varying_support_width_of_deriv
    available center point normal period half low high hp
    (planar_support_width_hasDerivAt_couple center point normal speed half h₀ h₁ hn₀ hn₁ hOpp)
    hOpp hunit hunique havailable hprofile

/-- In a constant-width chart every opposite unit pair has zero total
moment. This isolates the case needing a different contact selection. -/
theorem planar_couple_moment_eq_zero_of_constant_support_width
    (center : Vector 2) (point normal : ℝ → Vector 2) (speed : ℝ → ℝ) (half : ℝ)
    (h₀ : ∀ t, HasDerivAt (fun s => point s 0) (speed t * normal t 1) t)
    (h₁ : ∀ t, HasDerivAt (fun s => point s 1) (-(speed t * normal t 0)) t)
    (hn₀ : ∀ t, HasDerivAt (fun s => normal s 0) (normal t 1) t)
    (hn₁ : ∀ t, HasDerivAt (fun s => normal s 1) (-normal t 0) t)
    (hOpp : ∀ t, normal (t + half) = -normal t)
    (width : ℝ) (hwidth : ∀ t, normal t ⬝ᵥ (point t - point (t + half)) = width)
    (t : ℝ) :
    (planarFinger center (point t) (normal t)).2 +
      (planarFinger center (point (t + half)) (normal (t + half))).2 = 0 := by
  have hd := planar_support_width_hasDerivAt_couple center point normal speed half
    h₀ h₁ hn₀ hn₁ hOpp t
  rw [show (fun s => normal s ⬝ᵥ (point s - point (s + half))) = fun _ => width from
    funext hwidth] at hd
  exact hd.unique (hasDerivAt_const t width)

/-- If both signs of each available wrench are available, a basis and a
fourth wrench with all three basis coefficients nonzero suffice. -/
theorem exists_planar_formClosure_of_signed_basis_and_fourth
    (available : Set PlanarWrench) (basis : Fin 3 → PlanarWrench)
    (hbasis : ∀ i, basis i ∈ available)
    (hneg : ∀ w ∈ available, -w ∈ available)
    (hspan : Function.Surjective (Fintype.linearCombination ℝ basis))
    (fourth : PlanarWrench) (hfourth : fourth ∈ available)
    (c : Fin 3 → ℝ) (hnz : ∀ i, c i ≠ 0)
    (hrep : Fintype.linearCombination ℝ basis c = fourth) :
    ∃ wrench : Fin 4 → PlanarWrench, (∀ i, wrench i ∈ available) ∧ IsFormClosure wrench := by
  let sign (i : Fin 3) : ℝ := if 0 ≤ c i then 1 else -1
  let b (i : Fin 3) := sign i • basis i
  let wrench : Fin 4 → PlanarWrench := ![b 0, b 1, b 2, -fourth]
  have hbi (i : Fin 3) : b i ∈ available := by
    by_cases h : 0 ≤ c i
    · simpa [b, sign, h] using hbasis i
    · simpa [b, sign, h] using hneg (basis i) (hbasis i)
  refine ⟨wrench, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact hbi 0
    · exact hbi 1
    · exact hbi 2
    · exact hneg fourth hfourth
  have hSigned (i : Fin 3) (a : ℝ) : (a * sign i) • b i = a • basis i := by
    by_cases h : 0 ≤ c i <;> simp [b, sign, h]
  have hAbs (i : Fin 3) : |c i| • b i = c i • basis i := by
    by_cases h : 0 ≤ c i
    · simp [b, sign, h, abs_of_nonneg h]
    · simp [b, sign, h, abs_of_neg (lt_of_not_ge h)]
  apply (isFormClosure_iff wrench).mpr
  refine ⟨?_, ![|c 0|, |c 1|, |c 2|, 1], ?_, ?_⟩
  · intro x
    obtain ⟨a, ha⟩ := hspan x
    refine ⟨![a 0 * sign 0, a 1 * sign 1, a 2 * sign 2, 0], ?_⟩
    simpa [wrench, Fintype.linearCombination_apply, Fin.sum_univ_four,
      Fin.sum_univ_three, hSigned] using ha
  · intro i
    fin_cases i
    · exact abs_pos.mpr (hnz 0)
    · exact abs_pos.mpr (hnz 1)
    · exact abs_pos.mpr (hnz 2)
    · exact zero_lt_one
  · simp [wrench, Fintype.linearCombination_apply, Fin.sum_univ_four, hAbs]
    rw [Fintype.linearCombination_apply, Fin.sum_univ_three] at hrep
    rw [hrep, add_neg_cancel]

/-- A constant-width chart makes the available chart wrenches
centrally symmetric, even when the boundary points are not. -/
theorem planar_opposite_wrench_eq_neg_of_constant_support_width
    (center : Vector 2) (point normal : ℝ → Vector 2) (speed : ℝ → ℝ) (half : ℝ)
    (h₀ : ∀ t, HasDerivAt (fun s => point s 0) (speed t * normal t 1) t)
    (h₁ : ∀ t, HasDerivAt (fun s => point s 1) (-(speed t * normal t 0)) t)
    (hn₀ : ∀ t, HasDerivAt (fun s => normal s 0) (normal t 1) t)
    (hn₁ : ∀ t, HasDerivAt (fun s => normal s 1) (-normal t 0) t)
    (hOpp : ∀ t, normal (t + half) = -normal t)
    (width : ℝ) (hwidth : ∀ t, normal t ⬝ᵥ (point t - point (t + half)) = width)
    (t : ℝ) :
    planarFinger center (point (t + half)) (normal (t + half)) =
      -planarFinger center (point t) (normal t) := by
  apply Prod.ext
  · exact hOpp t
  · exact eq_neg_of_add_eq_zero_right
      (planar_couple_moment_eq_zero_of_constant_support_width center point normal speed half
        h₀ h₁ hn₀ hn₁ hOpp width hwidth t)

private theorem exists_planar_chart_basis_of_dense_nonzero
    (W : ℝ → PlanarWrench)
    (hdense : ∀ L : PlanarWrench →L[ℝ] ℝ, L ≠ 0 → Dense {t | L (W t) ≠ 0}) :
    ∃ base : Fin 3 → ℝ,
      Function.Surjective (Fintype.linearCombination ℝ (W ∘ base)) := by
  classical
  have htop : Submodule.span ℝ (Set.range W) = ⊤ := by
    by_contra h
    obtain ⟨L, hn, hk⟩ := (Submodule.span ℝ (Set.range W)).exists_le_ker_of_lt_top
      (lt_top_iff_ne_top.mpr h)
    let F := L.toContinuousLinearMap
    have hF : F ≠ 0 := by
      intro hz
      apply hn
      apply LinearMap.ext
      intro x
      exact congrArg (fun G : PlanarWrench →L[ℝ] ℝ => G x) hz
    obtain ⟨t, ht⟩ := (hdense F hF).nonempty
    have hmem : W t ∈ LinearMap.ker L := hk (Submodule.subset_span (mem_range_self t))
    exact ht (LinearMap.mem_ker.mp hmem)
  have hdim : Module.finrank ℝ (Submodule.span ℝ (Set.range W)) = 3 := by
    rw [htop, finrank_top]
    simp [PlanarWrench, LeanSolid.Math.Vector, Module.finrank_prod]
  have h := Submodule.exists_fun_fin_finrank_span_eq ℝ (Set.range W)
  rw [hdim] at h
  obtain ⟨basis, hmem, hspan, _⟩ := h
  choose base hbase using hmem
  refine ⟨base, ?_⟩
  have he : W ∘ base = basis := funext hbase
  rw [he, ← span_range_eq_top_iff_surjective_fintypeLinearCombination, hspan, htop]

/-- A continuous signed wrench family supplies the fourth wrench if the
nonzero set of every nonzero linear functional is dense along the family. -/
theorem exists_planar_formClosure_of_signed_chart_and_dense_nonzero
    (W : ℝ → PlanarWrench) (hcont : Continuous W)
    (hOpp : ∀ t, ∃ s, W s = -W t)
    (hdense : ∀ L : PlanarWrench →L[ℝ] ℝ, L ≠ 0 → Dense {t | L (W t) ≠ 0}) :
    ∃ wrench : Fin 4 → PlanarWrench,
      (∀ i, wrench i ∈ Set.range W) ∧ IsFormClosure wrench := by
  obtain ⟨base, hspan⟩ := exists_planar_chart_basis_of_dense_nonzero W hdense
  let A := Fintype.linearCombination ℝ (W ∘ base)
  have hdim : Module.finrank ℝ (Fin 3 → ℝ) = Module.finrank ℝ PlanarWrench := by
    simp [PlanarWrench, LeanSolid.Math.Vector, Module.finrank_prod]
  have hinj : Function.Injective A :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr hspan
  let e := (LinearEquiv.ofBijective A ⟨hinj, hspan⟩).toContinuousLinearEquiv
  let L (i : Fin 3) := (ContinuousLinearMap.proj i : (Fin 3 → ℝ) →L[ℝ] ℝ).comp
    e.symm.toContinuousLinearMap
  have hL (i : Fin 3) : L i ≠ 0 := by
    intro hz
    have hz' := congrArg (fun F : PlanarWrench →L[ℝ] ℝ => F (e (fun _ => 1))) hz
    change (e.symm (e (fun _ => 1))) i = 0 at hz'
    rw [e.symm_apply_apply] at hz'
    exact one_ne_zero hz'
  let S (i : Fin 3) := {t | L i (W t) ≠ 0}
  have ho (i : Fin 3) : IsOpen (S i) :=
    (isClosed_eq ((L i).continuous.comp hcont) continuous_const).isOpen_compl
  have hd (i : Fin 3) : Dense (S i) := hdense (L i) (hL i)
  have hAll : Dense ((S 0 ∩ S 1) ∩ S 2) :=
    ((hd 0).inter_of_isOpen_left (hd 1) (ho 0)).inter_of_isOpen_left (hd 2)
      ((ho 0).inter (ho 1))
  obtain ⟨t, ht⟩ := hAll.nonempty
  let c := e.symm (W t)
  have hnz (i : Fin 3) : c i ≠ 0 := by
    fin_cases i
    · exact ht.1.1
    · exact ht.1.2
    · exact ht.2
  have hneg : ∀ w ∈ Set.range W, -w ∈ Set.range W := by
    rintro _ ⟨s, rfl⟩
    exact hOpp s
  exact exists_planar_formClosure_of_signed_basis_and_fourth (Set.range W) (W ∘ base)
    (fun i => mem_range_self (base i)) hneg hspan (W t) (mem_range_self t) c hnz
    (e.apply_symm_apply (W t))

/-- A constant-width chart yields four fingers when its wrench family
has no nonzero linear functional vanishing on a whole open
parameter interval, expressed by the dense-nonzero hypothesis. -/
theorem exists_planar_formClosure_of_constant_width_dense_chart
    (center : Vector 2) (point normal : ℝ → Vector 2) (speed : ℝ → ℝ) (half : ℝ)
    (h₀ : ∀ t, HasDerivAt (fun s => point s 0) (speed t * normal t 1) t)
    (h₁ : ∀ t, HasDerivAt (fun s => point s 1) (-(speed t * normal t 0)) t)
    (hn₀ : ∀ t, HasDerivAt (fun s => normal s 0) (normal t 1) t)
    (hn₁ : ∀ t, HasDerivAt (fun s => normal s 1) (-normal t 0) t)
    (hOpp : ∀ t, normal (t + half) = -normal t)
    (width : ℝ) (hwidth : ∀ t, normal t ⬝ᵥ (point t - point (t + half)) = width)
    (hdense : ∀ L : PlanarWrench →L[ℝ] ℝ, L ≠ 0 →
      Dense {t | L (planarFinger center (point t) (normal t)) ≠ 0}) :
    ∃ wrench : Fin 4 → PlanarWrench,
      (∀ i, ∃ t, wrench i = planarFinger center (point t) (normal t)) ∧
      IsFormClosure wrench := by
  let W (t : ℝ) := planarFinger center (point t) (normal t)
  have hp (j : Fin 2) : Continuous (fun t : ℝ => point t j) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    fin_cases j
    · exact (h₀ t).continuousAt
    · exact (h₁ t).continuousAt
  have hn (j : Fin 2) : Continuous (fun t : ℝ => normal t j) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    fin_cases j
    · exact (hn₀ t).continuousAt
    · exact (hn₁ t).continuousAt
  have hc : Continuous W := (continuous_pi hn).prodMk
    ((((hp 0).sub continuous_const).mul (hn 1)).sub
      (((hp 1).sub continuous_const).mul (hn 0)))
  have hop (t : ℝ) : ∃ s, W s = -W t := ⟨t + half,
    planar_opposite_wrench_eq_neg_of_constant_support_width center point normal speed half
      h₀ h₁ hn₀ hn₁ hOpp width hwidth t⟩
  obtain ⟨wrench, hw, hclose⟩ :=
    exists_planar_formClosure_of_signed_chart_and_dense_nonzero W hc hop hdense
  refine ⟨wrench, fun i => ?_, hclose⟩
  obtain ⟨t, ht⟩ := hw i
  exact ⟨t, ht.symm⟩

/-- Two adjacent coordinate planes suffice for the signed selection. An
available wrench with nonzero components on the first two axes changes
the basis so that a wrench on the last two axes has full support. -/
theorem exists_planar_formClosure_of_signed_two_coordinate_planes
    (available : Set PlanarWrench) (u v w x y : PlanarWrench)
    (hu : u ∈ available) (hw : w ∈ available)
    (hx : x ∈ available) (hy : y ∈ available)
    (hneg : ∀ z ∈ available, -z ∈ available)
    (hspan : Function.Surjective (Fintype.linearCombination ℝ
      (![u, v, w] : Fin 3 → PlanarWrench)))
    (a b c d : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (hX : x = a • u + b • v) (hY : y = c • v + d • w) :
    ∃ wrench : Fin 4 → PlanarWrench, (∀ i, wrench i ∈ available) ∧ IsFormClosure wrench := by
  let basis : Fin 3 → PlanarWrench := ![u, x, w]
  have hsub : ∀ e : ℝ, (-(e / b * a)) • u + (e / b) • x = e • v := by
    intro e
    rw [hX, smul_add, smul_smul, smul_smul, neg_smul,
      neg_add_cancel_left, div_mul_cancel₀ _ hb]
  have hsurj : Function.Surjective (Fintype.linearCombination ℝ basis) := by
    intro z
    obtain ⟨k, hk⟩ := hspan z
    refine ⟨![k 0 - k 1 / b * a, k 1 / b, k 2], ?_⟩
    simp only [Fintype.linearCombination_apply, Fin.sum_univ_three] at hk ⊢
    change (k 0 - k 1 / b * a) • u + (k 1 / b) • x + k 2 • w = z
    rw [sub_smul, sub_eq_add_neg, add_assoc (k 0 • u), ← neg_smul, hsub]
    exact hk
  let coeff : Fin 3 → ℝ := ![-(c / b * a), c / b, d]
  have hcoeff (i : Fin 3) : coeff i ≠ 0 := by
    fin_cases i
    · exact neg_ne_zero.mpr (mul_ne_zero (div_ne_zero hc hb) ha)
    · exact div_ne_zero hc hb
    · exact hd
  have hrep : Fintype.linearCombination ℝ basis coeff = y := by
    simp only [Fintype.linearCombination_apply, Fin.sum_univ_three]
    change (-(c / b * a)) • u + (c / b) • x + d • w = y
    rw [hsub, ← hY]
  apply exists_planar_formClosure_of_signed_basis_and_fourth available basis
    ?_ hneg hsurj y hy coeff hcoeff hrep
  intro i
  fin_cases i
  · exact hu
  · exact hx
  · exact hw

/-- A signed wrench family needs only a nonaxial neighbor of each basis
direction. If no individual wrench has full coordinate support, two
different coordinate planes supply the required four fingers. -/
theorem exists_planar_formClosure_of_signed_basis_with_neighbors
    (available : Set PlanarWrench) (basis : Fin 3 → PlanarWrench)
    (hbasis : ∀ i, basis i ∈ available)
    (hspan : Function.Surjective (Fintype.linearCombination ℝ basis))
    (hneg : ∀ z ∈ available, -z ∈ available)
    (hnear : ∀ i : Fin 3, ∃ z ∈ available, ∃ c : Fin 3 → ℝ,
      Fintype.linearCombination ℝ basis c = z ∧ c i ≠ 0 ∧ ∃ j ≠ i, c j ≠ 0) :
    ∃ wrench : Fin 4 → PlanarWrench, (∀ i, wrench i ∈ available) ∧ IsFormClosure wrench := by
  by_cases hall : ∃ z ∈ available, ∃ c : Fin 3 → ℝ,
      Fintype.linearCombination ℝ basis c = z ∧ ∀ i, c i ≠ 0
  · obtain ⟨z, hz, c, he, hn⟩ := hall
    exact exists_planar_formClosure_of_signed_basis_and_fourth available basis
      hbasis hneg hspan z hz c hn he
  have two (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
      (x y : PlanarWrench) (hx : x ∈ available) (hy : y ∈ available)
      (a b c d : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
      (hX : x = a • basis i + b • basis j) (hY : y = c • basis j + d • basis k) :
      ∃ wrench : Fin 4 → PlanarWrench, (∀ i, wrench i ∈ available) ∧ IsFormClosure wrench := by
    let order : Fin 3 → Fin 3 := ![i, j, k]
    have hi : Function.Injective order := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all [order]
    let e := Equiv.ofBijective order ⟨hi, Finite.surjective_of_injective hi⟩
    have hs : Function.Surjective (Fintype.linearCombination ℝ
        (![basis i, basis j, basis k] : Fin 3 → PlanarWrench)) := by
      intro target
      obtain ⟨w, hw⟩ := hspan target
      refine ⟨w ∘ e, ?_⟩
      rw [Fintype.linearCombination_apply] at hw ⊢
      have heq (l : Fin 3) : (![basis i, basis j, basis k] : Fin 3 → PlanarWrench) l =
          basis (e l) := by fin_cases l <;> rfl
      simp only [heq, Function.comp_apply]
      exact (Equiv.sum_comp e (fun l => w l • basis l)).trans hw
    exact exists_planar_formClosure_of_signed_two_coordinate_planes available
      (basis i) (basis j) (basis k) x y (hbasis i) (hbasis k) hx hy hneg hs
      a b c d ha hb hc hd hX hY
  have eq2 (z : PlanarWrench) (c : Fin 3 → ℝ)
      (he : Fintype.linearCombination ℝ basis c = z) :
      z = c 0 • basis 0 + c 1 • basis 1 + c 2 • basis 2 := by
    simpa [Fintype.linearCombination_apply, Fin.sum_univ_three] using he.symm
  have missing (z : PlanarWrench) (hz : z ∈ available) (c : Fin 3 → ℝ)
      (he : Fintype.linearCombination ℝ basis c = z) (i j k : Fin 3)
      (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hi : c i ≠ 0) (hj : c j ≠ 0) :
      c k = 0 := by
    by_contra hk
    apply hall ⟨z, hz, c, he, ?_⟩
    intro l
    have hl : l = i ∨ l = j ∨ l = k := by
      fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
        first | contradiction | decide
    rcases hl with rfl | rfl | rfl
    · exact hi
    · exact hj
    · exact hk
  obtain ⟨x, hx, a, hxa, ha, j, hj, haj⟩ := hnear 0
  fin_cases j
  · exact (hj rfl).elim
  · have ha2 := missing x hx a hxa 0 1 2 (by decide) (by decide) (by decide) ha haj
    have hX := eq2 x a hxa
    rw [ha2, zero_smul, add_zero] at hX
    obtain ⟨y, hy, b, hyb, hb, k, hk, hbk⟩ := hnear 2
    fin_cases k
    · have hb1 := missing y hy b hyb 2 0 1 (by decide) (by decide) (by decide) hb hbk
      have hY := eq2 y b hyb
      rw [hb1, zero_smul, add_zero] at hY
      exact two 1 0 2 (by decide) (by decide) (by decide) x y hx hy
        (a 1) (a 0) (b 0) (b 2) haj ha hbk hb (hX.trans (add_comm _ _)) hY
    · have hb0 := missing y hy b hyb 2 1 0 (by decide) (by decide) (by decide) hb hbk
      have hY := eq2 y b hyb
      rw [hb0, zero_smul, zero_add] at hY
      exact two 0 1 2 (by decide) (by decide) (by decide) x y hx hy
        (a 0) (a 1) (b 1) (b 2) ha haj hbk hb hX hY
    · exact (hk rfl).elim
  · have ha1 := missing x hx a hxa 0 2 1 (by decide) (by decide) (by decide) ha haj
    have hX := eq2 x a hxa
    rw [ha1, zero_smul, add_zero] at hX
    obtain ⟨y, hy, b, hyb, hb, k, hk, hbk⟩ := hnear 1
    fin_cases k
    · have hb2 := missing y hy b hyb 1 0 2 (by decide) (by decide) (by decide) hb hbk
      have hY := eq2 y b hyb
      rw [hb2, zero_smul, add_zero] at hY
      exact two 2 0 1 (by decide) (by decide) (by decide) x y hx hy
        (a 2) (a 0) (b 0) (b 1) haj ha hbk hb (hX.trans (add_comm _ _)) hY
    · exact (hk rfl).elim
    · have hb0 := missing y hy b hyb 1 2 0 (by decide) (by decide) (by decide) hb hbk
      have hY := eq2 y b hyb
      rw [hb0, zero_smul, zero_add] at hY
      exact two 0 2 1 (by decide) (by decide) (by decide) x y hx hy
        (a 0) (a 2) (b 2) (b 1) ha haj hbk hb hX (hY.trans (add_comm _ _))

/-- A continuous chart with both signs of each wrench available admits
four fingers if it spans and does not locally stay on a line at a basis point. -/
theorem exists_planar_formClosure_of_signed_wrenches_without_local_lines
    {T : Type*} [TopologicalSpace T] (available : Set PlanarWrench)
    (W : T → PlanarWrench) (hcont : Continuous W)
    (hmem : ∀ t, W t ∈ available) (hneg : ∀ w ∈ available, -w ∈ available)
    (base : Fin 3 → T)
    (hspan : Function.Surjective (Fintype.linearCombination ℝ (W ∘ base)))
    (hline : ∀ i, ¬ ∀ᶠ t in nhds (base i), ∃ c : ℝ, W t = c • W (base i)) :
    ∃ wrench : Fin 4 → PlanarWrench,
      (∀ i, wrench i ∈ available) ∧ IsFormClosure wrench := by
  let basis := W ∘ base
  let A := Fintype.linearCombination ℝ basis
  have hdim : Module.finrank ℝ (Fin 3 → ℝ) = Module.finrank ℝ PlanarWrench := by
    simp [PlanarWrench, LeanSolid.Math.Vector, Module.finrank_prod]
  have hinj : Function.Injective A :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr hspan
  let e := (LinearEquiv.ofBijective A ⟨hinj, hspan⟩).toContinuousLinearEquiv
  apply exists_planar_formClosure_of_signed_basis_with_neighbors available basis
    (fun i => hmem (base i)) hspan hneg
  intro i
  have hbase : e.symm (W (base i)) = Pi.single i 1 := by
    apply e.injective
    rw [e.apply_symm_apply]
    change W (base i) = A (Pi.single i 1)
    rw [Fintype.linearCombination_apply_single, one_smul]
    rfl
  have hc : Continuous (fun t => (e.symm (W t)) i) :=
    (continuous_apply i).comp (e.symm.continuous.comp hcont)
  have hn : (e.symm (W (base i))) i ≠ 0 := by rw [hbase, Pi.single_eq_same]; exact one_ne_zero
  have hnear : ∀ᶠ t in nhds (base i), (e.symm (W t)) i ≠ 0 :=
    hc.continuousAt.eventually ((isClosed_singleton (x := (0 : ℝ))).isOpen_compl.mem_nhds hn)
  by_contra hex
  apply hline i
  filter_upwards [hnear] with t ht
  let c := e.symm (W t)
  have hr : A c = W t := e.apply_symm_apply _
  have hzero (j : Fin 3) (hji : j ≠ i) : c j = 0 := by
    by_contra hnz
    exact hex ⟨W t, hmem t, c, hr, ht, j, hji, hnz⟩
  refine ⟨c i, ?_⟩
  have hsingle : c = Pi.single i (c i) := by
    funext j
    by_cases h : j = i
    · subst j
      simp
    · simp [Pi.single_eq_of_ne h, hzero j h]
  rw [← hr, hsingle, Fintype.linearCombination_apply_single, Pi.single_eq_same]
  rfl

/-- A real chart containing its opposite wrenches gives four fingers
under the same local noncollinearity condition. -/
theorem exists_planar_formClosure_of_signed_chart_without_local_lines
    (W : ℝ → PlanarWrench) (hcont : Continuous W)
    (hOpp : ∀ t, ∃ s, W s = -W t)
    (base : Fin 3 → ℝ)
    (hspan : Function.Surjective (Fintype.linearCombination ℝ (W ∘ base)))
    (hline : ∀ i, ¬ ∀ᶠ t in nhds (base i), ∃ c : ℝ, W t = c • W (base i)) :
    ∃ wrench : Fin 4 → PlanarWrench,
      (∀ i, wrench i ∈ Set.range W) ∧ IsFormClosure wrench := by
  apply exists_planar_formClosure_of_signed_wrenches_without_local_lines (Set.range W) W hcont
    (fun t => mem_range_self t) _ base hspan hline
  rintro _ ⟨s, rfl⟩
  exact hOpp s

/-- A regular unit normal turning at unit angular speed cannot stay on
one normal line near any parameter. -/
theorem planar_normal_not_locally_collinear
    (normal : ℝ → Vector 2)
    (hn₀ : ∀ t, HasDerivAt (fun s => normal s 0) (normal t 1) t)
    (hn₁ : ∀ t, HasDerivAt (fun s => normal s 1) (-normal t 0) t)
    (hunit : ∀ t, ‖(EuclideanSpace.equiv (Fin 2) ℝ).symm (normal t)‖ = 1)
    (t : ℝ) :
    ¬ ∀ᶠ s in nhds t, ∃ c : ℝ, normal s = c • normal t := by
  intro h
  let e := (EuclideanSpace.equiv (Fin 2) ℝ).symm
  have hn : normal t ≠ 0 := by
    intro hz
    have hu := hunit t
    rw [hz, map_zero, norm_zero] at hu
    exact zero_ne_one hu
  have hne : normal t ≠ -normal t := by
    intro he
    have hx : (2 : ℝ) • normal t = 0 := by
      rw [two_smul]
      exact add_eq_zero_iff_eq_neg.mpr he
    exact smul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hn hx
  have hc : Continuous normal := by
    apply continuous_pi
    intro j
    apply continuous_iff_continuousAt.mpr
    intro s
    fin_cases j
    · exact (hn₀ s).continuousAt
    · exact (hn₁ s).continuousAt
  have hnear : ∀ᶠ s in nhds t, normal s ≠ -normal t :=
    hc.continuousAt.eventually ((isClosed_singleton (x := -normal t)).isOpen_compl.mem_nhds hne)
  have heq : normal =ᶠ[nhds t] fun _ => normal t := by
    filter_upwards [h, hnear] with s hs hup
    obtain ⟨c, he⟩ := hs
    have hu := hunit s
    change ‖e (normal s)‖ = 1 at hu
    rw [he, map_smul, norm_smul, Real.norm_eq_abs] at hu
    have ht : ‖e (normal t)‖ = 1 := hunit t
    rw [ht, mul_one] at hu
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hu with h₁ | h₂
    · simpa [h₁] using he
    · exact (hup (by simpa [h₂] using he)).elim
  have hg₀ := (hn₀ t).congr_of_eventuallyEq (heq.mono fun s h => congrFun h.symm (0 : Fin 2))
  have hg₁ := (hn₁ t).congr_of_eventuallyEq (heq.mono fun s h => congrFun h.symm (1 : Fin 2))
  have hz₁ := hg₀.unique (hasDerivAt_const t (normal t 0))
  have hz₀ := hg₁.unique (hasDerivAt_const t (normal t 1))
  apply hn
  funext i
  fin_cases i
  · exact neg_eq_zero.mp hz₀
  · exact hz₁

/-- For a regular unit normal-angle chart of constant width, any spanning triple suffices. -/
theorem exists_planar_formClosure_of_constant_width_spanning_chart
    (center : Vector 2) (point normal : ℝ → Vector 2) (speed : ℝ → ℝ) (half : ℝ)
    (h₀ : ∀ t, HasDerivAt (fun s => point s 0) (speed t * normal t 1) t)
    (h₁ : ∀ t, HasDerivAt (fun s => point s 1) (-(speed t * normal t 0)) t)
    (hn₀ : ∀ t, HasDerivAt (fun s => normal s 0) (normal t 1) t)
    (hn₁ : ∀ t, HasDerivAt (fun s => normal s 1) (-normal t 0) t)
    (hOpp : ∀ t, normal (t + half) = -normal t)
    (width : ℝ) (hwidth : ∀ t, normal t ⬝ᵥ (point t - point (t + half)) = width)
    (hunit : ∀ t, ‖(EuclideanSpace.equiv (Fin 2) ℝ).symm (normal t)‖ = 1)
    (base : Fin 3 → ℝ)
    (hspan : Function.Surjective (Fintype.linearCombination ℝ
      (fun i => planarFinger center (point (base i)) (normal (base i))))) :
    ∃ wrench : Fin 4 → PlanarWrench,
      (∀ i, ∃ t, wrench i = planarFinger center (point t) (normal t)) ∧
      IsFormClosure wrench := by
  let W (t : ℝ) := planarFinger center (point t) (normal t)
  have hp (j : Fin 2) : Continuous (fun t : ℝ => point t j) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    fin_cases j
    · exact (h₀ t).continuousAt
    · exact (h₁ t).continuousAt
  have hn (j : Fin 2) : Continuous (fun t : ℝ => normal t j) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    fin_cases j
    · exact (hn₀ t).continuousAt
    · exact (hn₁ t).continuousAt
  have hc : Continuous W := (continuous_pi hn).prodMk
    ((((hp 0).sub continuous_const).mul (hn 1)).sub
      (((hp 1).sub continuous_const).mul (hn 0)))
  have hop (t : ℝ) : ∃ s, W s = -W t := ⟨t + half,
    planar_opposite_wrench_eq_neg_of_constant_support_width center point normal speed half
      h₀ h₁ hn₀ hn₁ hOpp width hwidth t⟩
  have hline (i : Fin 3) : ¬ ∀ᶠ t in nhds (base i), ∃ c : ℝ, W t = c • W (base i) := by
    intro h
    apply planar_normal_not_locally_collinear normal hn₀ hn₁ hunit (base i)
    filter_upwards [h] with t ht
    obtain ⟨c, he⟩ := ht
    exact ⟨c, congrArg Prod.fst he⟩
  obtain ⟨wrench, hw, hclose⟩ :=
    exists_planar_formClosure_of_signed_chart_without_local_lines W hc hop base hspan hline
  refine ⟨wrench, fun i => ?_, hclose⟩
  obtain ⟨t, ht⟩ := hw i
  exact ⟨t, ht.symm⟩

/-- If planar contact forces span the plane but their full wrenches
do not span, there is a common center about which every moment is zero. -/
theorem exists_zero_moment_center_of_proper_planar_wrench_span {ι : Type*}
    (origin : Vector 2) (point inward : ι → Vector 2)
    (hforce : Submodule.span ℝ (Set.range inward) = ⊤)
    (hproper : Submodule.span ℝ (Set.range (fun i => planarFinger origin (point i) (inward i))) ≠ ⊤) :
    ∃ center : Vector 2, ∀ i, (planarFinger center (point i) (inward i)).2 = 0 := by
  let W (i : ι) := planarFinger origin (point i) (inward i)
  obtain ⟨L, hL, hk⟩ := (Submodule.span ℝ (Set.range W)).exists_le_ker_of_lt_top
    (lt_top_iff_ne_top.mpr hproper)
  have hzero (i : ι) : L (W i) = 0 :=
    LinearMap.mem_ker.mp (hk (Submodule.subset_span (mem_range_self i)))
  let c := L ((0 : Vector 2), (1 : ℝ))
  let force : Vector 2 →ₗ[ℝ] PlanarWrench :=
    (LinearMap.id : Vector 2 →ₗ[ℝ] Vector 2).prod 0
  let F := L.comp force
  have hEval (f : Vector 2) (m : ℝ) : L (f, m) = F f + m * c := by
    have he : (f, m) = force f + m • ((0 : Vector 2), (1 : ℝ)) := by
      apply Prod.ext <;> simp [force, Prod.smul_mk]
    rw [he, map_add, map_smul, smul_eq_mul]
    rfl
  have hc : c ≠ 0 := by
    intro hz
    have hker : Submodule.span ℝ (Set.range inward) ≤ LinearMap.ker F := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      apply LinearMap.mem_ker.mpr
      have he := hzero i
      change L (inward i, (W i).2) = 0 at he
      rw [hEval, hz, mul_zero, add_zero] at he
      exact he
    rw [hforce] at hker
    apply hL
    apply LinearMap.ext
    intro z
    have hf : F z.1 = 0 := LinearMap.mem_ker.mp (hker Submodule.mem_top)
    change L (z.1, z.2) = 0
    rw [hEval, hf, hz, mul_zero, add_zero]
  let a := F (![1, 0] : Vector 2)
  let b := F (![0, 1] : Vector 2)
  have hF (n : Vector 2) : F n = n 0 * a + n 1 * b := by
    have he : n = n 0 • (![1, 0] : Vector 2) + n 1 • (![0, 1] : Vector 2) := by
      funext j
      fin_cases j <;> simp
    conv_lhs => rw [he]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  let center := origin + ![-b / c, a / c]
  refine ⟨center, fun i => ?_⟩
  have h := hzero i
  change L (inward i, (W i).2) = 0 at h
  rw [hEval, hF] at h
  have hM : (planarFinger center (point i) (inward i)).2 =
      (W i).2 + (b / c) * inward i 1 + (a / c) * inward i 0 := by
    have h0 : center 0 = origin 0 + -b / c := rfl
    have h1 : center 1 = origin 1 + a / c := rfl
    simp only [W, planarFinger, h0, h1]
    ring
  rw [hM]
  apply (mul_eq_zero.mp (show c * ((W i).2 + b / c * inward i 1 +
      a / c * inward i 0) = 0 by
    calc
      _ = inward i 0 * a + inward i 1 * b + (W i).2 * c := by field_simp [hc]; ring
      _ = 0 := h)).resolve_left hc

/-- A rotating unit normal chart whose contact positions do not all stay
at constant distance from any center contains a spanning wrench triple. -/
theorem exists_planar_chart_wrench_basis_of_no_circle
    (origin : Vector 2) (point normal : ℝ → Vector 2) (speed : ℝ → ℝ)
    (h₀ : ∀ t, HasDerivAt (fun s => point s 0) (speed t * normal t 1) t)
    (h₁ : ∀ t, HasDerivAt (fun s => point s 1) (-(speed t * normal t 0)) t)
    (hn₀ : ∀ t, HasDerivAt (fun s => normal s 0) (normal t 1) t)
    (hn₁ : ∀ t, HasDerivAt (fun s => normal s 1) (-normal t 0) t)
    (hunit : ∀ t, ‖(EuclideanSpace.equiv (Fin 2) ℝ).symm (normal t)‖ = 1)
    (hNoCircle : ∀ center : Vector 2, ∃ a b : ℝ, a < b ∧
      (point a 0 - center 0) ^ 2 + (point a 1 - center 1) ^ 2 ≠
        (point b 0 - center 0) ^ 2 + (point b 1 - center 1) ^ 2) :
    ∃ base : Fin 3 → ℝ, Function.Surjective (Fintype.linearCombination ℝ
      (fun i => planarFinger origin (point (base i)) (normal (base i)))) := by
  classical
  have hnormal : ∃ t, normal t ≠ normal 0 ∧ normal t ≠ -normal 0 := by
    by_contra! h
    apply planar_normal_not_locally_collinear normal hn₀ hn₁ hunit 0
    apply Eventually.of_forall
    intro t
    by_cases ht : normal t = normal 0
    · exact ⟨1, by rw [one_smul]; exact ht⟩
    · exact ⟨-1, by rw [neg_one_smul]; exact h t ht⟩
  obtain ⟨t, ht, ht'⟩ := hnormal
  have hspan := planar_span_of_unit_ne_and_ne_neg (normal 0) (normal t) (hunit 0)
    (hunit t) ht ht'
  have hforce : Submodule.span ℝ (Set.range normal) = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨a, b, rfl⟩ := hspan x
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self 0)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self t)))
  let W (t : ℝ) := planarFinger origin (point t) (normal t)
  have htop : Submodule.span ℝ (Set.range W) = ⊤ := by
    by_contra hproper
    obtain ⟨center, hz⟩ := exists_zero_moment_center_of_proper_planar_wrench_span
      origin point normal hforce hproper
    let f (t : ℝ) := (point t 0 - center 0) ^ 2 + (point t 1 - center 1) ^ 2
    have hd (t : ℝ) : HasDerivAt f 0 t := by
      have h := planar_distance_sq_hasDerivAt_moment center point normal speed h₀ h₁ t
      rw [hz t, mul_zero] at h
      exact h
    obtain ⟨a, b, hab, hne⟩ := hNoCircle center
    have hc : Continuous f := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
    have hdiff : Differentiable ℝ f := fun t => (hd t).differentiableAt
    obtain ⟨x, _, hx⟩ := exists_deriv_eq_slope f hab hc.continuousOn hdiff.differentiableOn
    rw [(hd x).deriv] at hx
    have he := (div_eq_zero_iff.mp hx.symm).resolve_right (sub_ne_zero.mpr hab.ne')
    exact hne (sub_eq_zero.mp he).symm
  have hdim : Module.finrank ℝ (Submodule.span ℝ (Set.range W)) = 3 := by
    rw [htop, finrank_top]
    simp [PlanarWrench, LeanSolid.Math.Vector, Module.finrank_prod]
  have h := Submodule.exists_fun_fin_finrank_span_eq ℝ (Set.range W)
  rw [hdim] at h
  obtain ⟨basis, hmem, hspan, _⟩ := h
  choose base hbase using hmem
  refine ⟨base, ?_⟩
  change Function.Surjective (Fintype.linearCombination ℝ (W ∘ base))
  have he : W ∘ base = basis := funext hbase
  rw [he, ← span_range_eq_top_iff_surjective_fintypeLinearCombination, hspan, htop]

/-- Noncircular regular constant-width charts admit four-finger closure. -/
theorem exists_planar_formClosure_of_noncircular_constant_width_chart
    (center : Vector 2) (point normal : ℝ → Vector 2) (speed : ℝ → ℝ) (half : ℝ)
    (h₀ : ∀ t, HasDerivAt (fun s => point s 0) (speed t * normal t 1) t)
    (h₁ : ∀ t, HasDerivAt (fun s => point s 1) (-(speed t * normal t 0)) t)
    (hn₀ : ∀ t, HasDerivAt (fun s => normal s 0) (normal t 1) t)
    (hn₁ : ∀ t, HasDerivAt (fun s => normal s 1) (-normal t 0) t)
    (hOpp : ∀ t, normal (t + half) = -normal t)
    (width : ℝ) (hwidth : ∀ t, normal t ⬝ᵥ (point t - point (t + half)) = width)
    (hunit : ∀ t, ‖(EuclideanSpace.equiv (Fin 2) ℝ).symm (normal t)‖ = 1)
    (hNoCircle : ∀ c : Vector 2, ∃ a b : ℝ, a < b ∧
      (point a 0 - c 0) ^ 2 + (point a 1 - c 1) ^ 2 ≠
        (point b 0 - c 0) ^ 2 + (point b 1 - c 1) ^ 2) :
    ∃ wrench : Fin 4 → PlanarWrench,
      (∀ i, ∃ t, wrench i = planarFinger center (point t) (normal t)) ∧
      IsFormClosure wrench := by
  obtain ⟨base, hspan⟩ := exists_planar_chart_wrench_basis_of_no_circle center
    point normal speed h₀ h₁ hn₀ hn₁ hunit hNoCircle
  exact exists_planar_formClosure_of_constant_width_spanning_chart center point normal speed half
    h₀ h₁ hn₀ hn₁ hOpp width hwidth hunit base hspan

/-- Every noncircular periodic normal-angle chart with strict support
has a four-finger frictionless grasp. Varying width gives two couples;
constant width gives a positive dependence after choosing opposite fingers. -/
theorem exists_planar_formClosure_of_noncircular_strict_support_chart
    (center : Vector 2) (point normal : ℝ → Vector 2) (speed : ℝ → ℝ)
    (period half : ℝ) (hp : 0 < period)
    (hpointPer : Function.Periodic point period) (hnormalPer : Function.Periodic normal period)
    (h₀ : ∀ t, HasDerivAt (fun s => point s 0) (speed t * normal t 1) t)
    (h₁ : ∀ t, HasDerivAt (fun s => point s 1) (-(speed t * normal t 0)) t)
    (hn₀ : ∀ t, HasDerivAt (fun s => normal s 0) (normal t 1) t)
    (hn₁ : ∀ t, HasDerivAt (fun s => normal s 1) (-normal t 0) t)
    (hOpp : ∀ t, normal (t + half) = -normal t)
    (hunit : ∀ t, ‖(EuclideanSpace.equiv (Fin 2) ℝ).symm (normal t)‖ = 1)
    (hsupport : ∀ a b, point b ≠ point a → 0 < normal a ⬝ᵥ (point b - point a))
    (hNoCircle : ∀ c : Vector 2, ∃ a b : ℝ, a < b ∧
      (point a 0 - c 0) ^ 2 + (point a 1 - c 1) ^ 2 ≠
        (point b 0 - c 0) ^ 2 + (point b 1 - c 1) ^ 2) :
    ∃ wrench : Fin 4 → PlanarWrench,
      (∀ i, ∃ t, wrench i = planarFinger center (point t) (normal t)) ∧
      IsFormClosure wrench := by
  let W (t : ℝ) := planarFinger center (point t) (normal t)
  let width (t : ℝ) := normal t ⬝ᵥ (point t - point (t + half))
  have hper : Function.Periodic width period := by
    intro t
    change normal (t + period) ⬝ᵥ (point (t + period) - point (t + period + half)) = width t
    rw [show t + period + half = (t + half) + period by ring,
      hnormalPer t, hpointPer t, hpointPer (t + half)]
  have hunique (a b : ℝ) (he : normal b = normal a) : point b = point a := by
    by_contra hne
    have hpos := hsupport a b hne
    have hneg := hsupport b a (Ne.symm hne)
    rw [he, ← neg_sub, dotProduct_neg] at hneg
    linarith
  by_cases hconst : ∀ t, width t = width 0
  · exact exists_planar_formClosure_of_noncircular_constant_width_chart
      center point normal speed half h₀ h₁ hn₀ hn₁ hOpp (width 0) hconst hunit hNoCircle
  · push Not at hconst
    obtain ⟨t, ht⟩ := hconst
    have hvary : ∃ low high : ℝ, width low < width high := by
      rcases lt_or_gt_of_ne ht with h | h
      · exact ⟨t, 0, h⟩
      · exact ⟨0, t, h⟩
    obtain ⟨low, high, hval⟩ := hvary
    obtain ⟨wrench, hmem, hclose⟩ := exists_planar_formClosure_of_varying_support_width
      (Set.range W) center point normal speed period half low high hp
      h₀ h₁ hn₀ hn₁ hOpp hunit hunique (fun t => mem_range_self t) ⟨hper, hval⟩
    exact ⟨wrench, fun i => by
      obtain ⟨t, he⟩ := hmem i
      exact ⟨t, he.symm⟩, hclose⟩

/-- Strict convexity and global supporting normals supply the strict-support chart conditions. -/
theorem exists_planar_formClosure_of_noncircular_strictly_convex_chart
    (body : Set (EuclideanSpace ℝ (Fin 2))) (hconvex : StrictConvex ℝ body)
    (center : Vector 2) (point normal : ℝ → Vector 2) (speed : ℝ → ℝ)
    (period half : ℝ) (hp : 0 < period)
    (hpointPer : Function.Periodic point period) (hnormalPer : Function.Periodic normal period)
    (h₀ : ∀ t, HasDerivAt (fun s => point s 0) (speed t * normal t 1) t)
    (h₁ : ∀ t, HasDerivAt (fun s => point s 1) (-(speed t * normal t 0)) t)
    (hn₀ : ∀ t, HasDerivAt (fun s => normal s 0) (normal t 1) t)
    (hn₁ : ∀ t, HasDerivAt (fun s => normal s 1) (-normal t 0) t)
    (hOpp : ∀ t, normal (t + half) = -normal t)
    (hunit : ∀ t, ‖(EuclideanSpace.equiv (Fin 2) ℝ).symm (normal t)‖ = 1)
    (hsupport : let e := (EuclideanSpace.equiv (Fin 2) ℝ).symm
      ∀ t, IsInwardSupport body (e (point t)) (e (normal t)))
    (hNoCircle : ∀ c : Vector 2, ∃ a b : ℝ, a < b ∧
      (point a 0 - c 0) ^ 2 + (point a 1 - c 1) ^ 2 ≠
        (point b 0 - c 0) ^ 2 + (point b 1 - c 1) ^ 2) :
    ∃ wrench : Fin 4 → PlanarWrench,
      (∀ i, ∃ t, wrench i = planarFinger center (point t) (normal t)) ∧
      IsFormClosure wrench := by
  let e := (EuclideanSpace.equiv (Fin 2) ℝ).symm
  apply exists_planar_formClosure_of_noncircular_strict_support_chart center point normal speed
    period half hp hpointPer hnormalPer h₀ h₁ hn₀ hn₁ hOpp hunit ?_ hNoCircle
  intro a b hne
  have h := (hsupport a).inner_pos_of_strictConvex hconvex (hsupport b).1
    (fun he => hne (e.injective he))
  change 0 < inner ℝ (e (normal a)) (e (point b) - e (point a)) at h
  rw [← map_sub e] at h
  have he (x y : Vector 2) : inner ℝ (e x) (e y) = x ⬝ᵥ y := by
    simp [e, PiLp.inner_apply, dotProduct, mul_comm]
  rwa [he] at h

/-- The velocity of a differentiable supported point is tangent to its
support line. Its signed tangential speed gives both coordinate rates. -/
theorem planar_tangent_rate_of_differentiable_support
    (point normal : ℝ → Vector 2) (hpoint : Differentiable ℝ point)
    (hunit : ∀ t, ‖(EuclideanSpace.equiv (Fin 2) ℝ).symm (normal t)‖ = 1)
    (hsupport : ∀ t s, 0 ≤ normal t ⬝ᵥ (point s - point t)) :
    ∃ speed : ℝ → ℝ,
      (∀ t, HasDerivAt (fun s => point s 0) (speed t * normal t 1) t) ∧
      (∀ t, HasDerivAt (fun s => point s 1) (-(speed t * normal t 0)) t) := by
  let speed (t : ℝ) := deriv point t 0 * normal t 1 - deriv point t 1 * normal t 0
  refine ⟨speed, ?_⟩
  have rates (t : ℝ) :
      HasDerivAt (fun s => point s 0) (speed t * normal t 1) t ∧
      HasDerivAt (fun s => point s 1) (-(speed t * normal t 0)) t := by
    have hD := hasDerivAt_pi.mp ((hpoint t).hasDerivAt)
    let f (s : ℝ) := normal t ⬝ᵥ (point s - point t)
    have he : f = fun s => normal t 0 * (point s 0 - point t 0) +
        normal t 1 * (point s 1 - point t 1) := by
      funext s
      simp [f, dotProduct, Fin.sum_univ_two, Pi.sub_apply]
    have hd : HasDerivAt f (normal t 0 * deriv point t 0 + normal t 1 * deriv point t 1) t := by
      rw [he]
      exact (((hD 0).sub_const (point t 0)).const_mul (normal t 0)).add
        (((hD 1).sub_const (point t 1)).const_mul (normal t 1))
    have hfmin : IsLocalMin f t := by
      apply Eventually.of_forall
      intro s
      change f t ≤ f s
      have hz : f t = 0 := by simp [f]
      rw [hz]
      exact hsupport t s
    have ht := hfmin.hasDerivAt_eq_zero hd
    let e := (EuclideanSpace.equiv (Fin 2) ℝ).symm
    have hinner (x y : Vector 2) : inner ℝ (e x) (e y) = x ⬝ᵥ y := by
      simp [e, PiLp.inner_apply, dotProduct, mul_comm]
    have hlen : normal t 0 ^ 2 + normal t 1 ^ 2 = 1 := by
      have hh : normal t ⬝ᵥ normal t = 1 := by
        rw [← hinner, real_inner_self_eq_norm_sq, hunit t, one_pow]
      simpa [dotProduct, Fin.sum_univ_two, pow_two] using hh
    constructor
    · apply (hD 0).congr_deriv
      change deriv point t 0 =
        (deriv point t 0 * normal t 1 - deriv point t 1 * normal t 0) * normal t 1
      linear_combination deriv point t 0 * (-hlen) + normal t 0 * ht
    · apply (hD 1).congr_deriv
      change deriv point t 1 =
        -((deriv point t 0 * normal t 1 - deriv point t 1 * normal t 0) * normal t 0)
      linear_combination deriv point t 1 * (-hlen) + normal t 1 * ht
  exact ⟨fun t => (rates t).1, fun t => (rates t).2⟩

/-- The clockwise planar unit normal at angle `t`. -/
def planarAngleNormal (t : ℝ) : Vector 2 := ![Real.cos t, -Real.sin t]

/-- A strictly convex body's differentiable support-point map suffices
for four-finger closure when its trace is noncircular. Regularity and
periodicity of the angle normals follow from their explicit formula;
strict convexity gives periodicity of the supporting points. -/
theorem exists_planar_formClosure_of_differentiable_support_map
    (body : Set (EuclideanSpace ℝ (Fin 2))) (hconvex : StrictConvex ℝ body)
    (center : Vector 2) (point : ℝ → Vector 2) (hpoint : Differentiable ℝ point)
    (hsupport : let e := (EuclideanSpace.equiv (Fin 2) ℝ).symm
      ∀ t, IsInwardSupport body (e (point t)) (e (planarAngleNormal t)))
    (hNoCircle : ∀ c : Vector 2, ∃ a b : ℝ, a < b ∧
      (point a 0 - c 0) ^ 2 + (point a 1 - c 1) ^ 2 ≠
        (point b 0 - c 0) ^ 2 + (point b 1 - c 1) ^ 2) :
    ∃ wrench : Fin 4 → PlanarWrench,
      (∀ i, ∃ t, wrench i = planarFinger center (point t) (planarAngleNormal t)) ∧
      IsFormClosure wrench := by
  let e := (EuclideanSpace.equiv (Fin 2) ℝ).symm
  have he (x y : Vector 2) : inner ℝ (e x) (e y) = x ⬝ᵥ y := by
    simp [e, PiLp.inner_apply, dotProduct, mul_comm]
  have hunit (t : ℝ) : ‖e (planarAngleNormal t)‖ = 1 := by
    have hn : ‖e (planarAngleNormal t)‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, he]
      simp [planarAngleNormal, dotProduct, Fin.sum_univ_two, ← pow_two, Real.cos_sq_add_sin_sq]
    nlinarith [norm_nonneg (e (planarAngleNormal t))]
  have hperiod : Function.Periodic planarAngleNormal (2 * Real.pi) := by
    intro t
    simp [planarAngleNormal, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hopp (t : ℝ) : planarAngleNormal (t + Real.pi) = -planarAngleNormal t := by
    funext j
    fin_cases j <;> simp [planarAngleNormal, Real.cos_add_pi, Real.sin_add_pi]
  have hpointPer : Function.Periodic point (2 * Real.pi) := by
    intro t
    by_contra hne
    have h := (hsupport t).inner_pos_of_strictConvex hconvex (hsupport (t + 2 * Real.pi)).1
      (fun hz => hne (e.injective hz))
    have hb := (hsupport (t + 2 * Real.pi)).2.2 (e (point t)) (hsupport t).1
    change 0 ≤ inner ℝ (e (planarAngleNormal (t + 2 * Real.pi)))
      (e (point t) - e (point (t + 2 * Real.pi))) at hb
    rw [hperiod t, ← neg_sub, inner_neg_right] at hb
    linarith
  have hside (t s : ℝ) : 0 ≤ planarAngleNormal t ⬝ᵥ (point s - point t) := by
    rw [← he, map_sub]
    exact (hsupport t).2.2 (e (point s)) (hsupport s).1
  obtain ⟨speed, h₀, h₁⟩ := planar_tangent_rate_of_differentiable_support point planarAngleNormal
    hpoint hunit hside
  exact exists_planar_formClosure_of_noncircular_strictly_convex_chart body hconvex
    center point planarAngleNormal speed (2 * Real.pi) Real.pi (mul_pos zero_lt_two Real.pi_pos)
    hpointPer hperiod h₀ h₁ (fun t => Real.hasDerivAt_cos t) (fun t => (Real.hasDerivAt_sin t).neg)
    hopp hunit hsupport hNoCircle

/-- The support-position chart for the explicit angle normals exists and
is continuous for every nonempty compact strictly convex planar body. -/
theorem exists_continuous_planarAngle_support_map
    (body : Set (EuclideanSpace ℝ (Fin 2))) (hcompact : IsCompact body)
    (hne : body.Nonempty) (hconvex : StrictConvex ℝ body) :
    ∃ point : ℝ → Vector 2, Continuous point ∧
      let e := (EuclideanSpace.equiv (Fin 2) ℝ).symm
      ∀ t, IsInwardSupport body (e (point t)) (e (planarAngleNormal t)) := by
  let e := (EuclideanSpace.equiv (Fin 2) ℝ).symm
  have hcont : Continuous planarAngleNormal := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact Real.continuous_cos
    · exact Real.continuous_sin.neg
  have hn (t : ℝ) : e (planarAngleNormal t) ≠ 0 := by
    intro hz
    have hz' : planarAngleNormal t = 0 := e.injective (by rw [hz, map_zero])
    have hx := congrFun hz' (0 : Fin 2)
    have hy := congrFun hz' (1 : Fin 2)
    change Real.cos t = 0 at hx
    change -Real.sin t = 0 at hy
    have h := Real.cos_sq_add_sin_sq t
    rw [hx, neg_eq_zero.mp hy] at h
    norm_num at h
  obtain ⟨q, hq, hs⟩ := exists_continuous_support_points_of_strictConvex body
    hcompact hne hconvex (e ∘ planarAngleNormal) (e.continuous.comp hcont) hn
  refine ⟨e.symm ∘ q, e.symm.continuous.comp hq, ?_⟩
  change ∀ t, IsInwardSupport body (e (e.symm (q t))) (e (planarAngleNormal t))
  intro t
  rw [e.apply_symm_apply]
  exact hs t

/-- A continuous support chart has the same width derivative as a
differentiable chart, because both support values are stationary in
the choice of their supporting points. -/
theorem planar_support_width_hasDerivAt_of_continuous_support_map
    (body : Set (EuclideanSpace ℝ (Fin 2))) (center : Vector 2)
    (point normal : ℝ → Vector 2) (half : ℝ) (hp : Continuous point)
    (hn₀ : ∀ t, HasDerivAt (fun s => normal s 0) (normal t 1) t)
    (hn₁ : ∀ t, HasDerivAt (fun s => normal s 1) (-normal t 0) t)
    (hOpp : ∀ t, normal (t + half) = -normal t)
    (hsupport : let e := (EuclideanSpace.equiv (Fin 2) ℝ).symm
      ∀ t, IsInwardSupport body (e (point t)) (e (normal t))) (t : ℝ) :
    HasDerivAt (fun s => normal s ⬝ᵥ (point s - point (s + half)))
      ((planarFinger center (point t) (normal t)).2 +
        (planarFinger center (point (t + half)) (normal (t + half))).2) t := by
  let e := (EuclideanSpace.equiv (Fin 2) ℝ).symm
  let d : Vector 2 := ![normal t 1, -normal t 0]
  have hdn : HasDerivAt normal d t := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · exact hn₀ t
    · exact hn₁ t
  have hde : HasDerivAt (fun s => e (normal s)) (e d) t :=
    e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hdn
  have hA := supportValue_hasDerivAt_of_continuous_support body
    (fun s => e (point s)) (fun s => e (normal s)) (e d) t hsupport
    (e.continuous.comp hp).continuousAt hde
  have hsupportB (s : ℝ) : IsInwardSupport body (e (point (s + half))) (-e (normal s)) := by
    have h := hsupport (s + half)
    change IsInwardSupport body (e (point (s + half))) (e (normal (s + half))) at h
    rwa [hOpp, map_neg] at h
  have hpc : Continuous (fun s => e (point (s + half))) :=
    e.continuous.comp (hp.comp (continuous_id.add continuous_const))
  have hB := supportValue_hasDerivAt_of_continuous_support body
    (fun s => e (point (s + half))) (fun s => -e (normal s)) (-e d) t
    hsupportB hpc.continuousAt hde.neg
  have he (x y : Vector 2) : inner ℝ (e x) (e y) = x ⬝ᵥ y := by
    simp [e, PiLp.inner_apply, dotProduct, mul_comm]
  have hf : (fun s => normal s ⬝ᵥ (point s - point (s + half))) =
      (fun s => inner ℝ (e (normal s)) (e (point s))) +
      (fun s => inner ℝ (-e (normal s)) (e (point (s + half)))) := by
    funext s
    simp only [Pi.add_apply, inner_neg_left, he, dotProduct_sub]
    rw [sub_eq_add_neg]
  rw [hf]
  apply (hA.add hB).congr_deriv
  simp only [inner_neg_left, he, planarFinger, hOpp, Pi.neg_apply, dotProduct, Fin.sum_univ_two]
  change (normal t 1 * point t 0 + -normal t 0 * point t 1) +
    -(normal t 1 * point (t + half) 0 + -normal t 0 * point (t + half) 1) = _
  ring

/-- The varying-width four-finger construction only requires continuity
of the supporting points in a regular unit normal-angle chart. -/
theorem exists_planar_formClosure_of_varying_width_continuous_support
    (body : Set (EuclideanSpace ℝ (Fin 2))) (hconvex : StrictConvex ℝ body)
    (center : Vector 2) (point normal : ℝ → Vector 2) (hp : Continuous point)
    (period half low high : ℝ) (hperiod : 0 < period)
    (hn₀ : ∀ t, HasDerivAt (fun s => normal s 0) (normal t 1) t)
    (hn₁ : ∀ t, HasDerivAt (fun s => normal s 1) (-normal t 0) t)
    (hOpp : ∀ t, normal (t + half) = -normal t)
    (hunit : ∀ t, ‖(EuclideanSpace.equiv (Fin 2) ℝ).symm (normal t)‖ = 1)
    (hsupport : let e := (EuclideanSpace.equiv (Fin 2) ℝ).symm
      ∀ t, IsInwardSupport body (e (point t)) (e (normal t)))
    (hprofile : let width := fun s => normal s ⬝ᵥ (point s - point (s + half))
      Function.Periodic width period ∧ width low < width high) :
    ∃ wrench : Fin 4 → PlanarWrench,
      (∀ i, ∃ t, wrench i = planarFinger center (point t) (normal t)) ∧
      IsFormClosure wrench := by
  let e := (EuclideanSpace.equiv (Fin 2) ℝ).symm
  have hunique (a b : ℝ) (hn : normal b = normal a) : point b = point a := by
    by_contra hp'
    have hx := (hsupport a).inner_pos_of_strictConvex hconvex (hsupport b).1
      (fun he => hp' (e.injective he))
    have hy := (hsupport b).2.2 (e (point a)) (hsupport a).1
    change 0 ≤ inner ℝ (e (normal b)) (e (point a) - e (point b)) at hy
    rw [hn, ← neg_sub, inner_neg_right] at hy
    linarith
  let W (t : ℝ) := planarFinger center (point t) (normal t)
  obtain ⟨wrench, hw, hclose⟩ := exists_planar_formClosure_of_varying_support_width_of_deriv
    (Set.range W) center point normal period half low high hperiod
    (planar_support_width_hasDerivAt_of_continuous_support_map body center point normal half hp
      hn₀ hn₁ hOpp hsupport)
    hOpp hunit hunique (fun t => mem_range_self t) hprofile
  exact ⟨wrench, fun i => by
    obtain ⟨t, ht⟩ := hw i
    exact ⟨t, ht.symm⟩, hclose⟩

/-- The derivative of the centered support value is the contact moment,
even when the support-point map is only continuous. -/
theorem planar_centered_support_hasDerivAt_moment
    (body : Set (EuclideanSpace ℝ (Fin 2))) (center : Vector 2)
    (point normal : ℝ → Vector 2) (hp : Continuous point)
    (hn₀ : ∀ t, HasDerivAt (fun s => normal s 0) (normal t 1) t)
    (hn₁ : ∀ t, HasDerivAt (fun s => normal s 1) (-normal t 0) t)
    (hsupport : let e := (EuclideanSpace.equiv (Fin 2) ℝ).symm
      ∀ t, IsInwardSupport body (e (point t)) (e (normal t))) (t : ℝ) :
    HasDerivAt (fun s => normal s ⬝ᵥ (point s - center))
      (planarFinger center (point t) (normal t)).2 t := by
  let e := (EuclideanSpace.equiv (Fin 2) ℝ).symm
  let d : Vector 2 := ![normal t 1, -normal t 0]
  have hdn : HasDerivAt normal d t := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · exact hn₀ t
    · exact hn₁ t
  have hde : HasDerivAt (fun s => e (normal s)) (e d) t :=
    e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hdn
  let shifted := (fun x => x - e center) '' body
  have hs (s : ℝ) : IsInwardSupport shifted (e (point s) - e center) (e (normal s)) := by
    refine ⟨⟨e (point s), (hsupport s).1, rfl⟩, (hsupport s).2.1, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    rw [sub_sub_sub_cancel_right]
    exact (hsupport s).2.2 x hx
  have h := supportValue_hasDerivAt_of_continuous_support shifted
    (fun s => e (point s) - e center) (fun s => e (normal s)) (e d) t hs
    ((e.continuous.comp hp).sub continuous_const).continuousAt hde
  have he (x y : Vector 2) : inner ℝ (e x) (e y) = x ⬝ᵥ y := by
    simp [e, PiLp.inner_apply, dotProduct, mul_comm]
  have hs' (s : ℝ) : inner ℝ (e (normal s)) (e (point s) - e center) =
      normal s ⬝ᵥ (point s - center) := by rw [← map_sub e, he]
  simp only [hs'] at h
  apply h.congr_deriv
  rw [← map_sub e, he]
  simp only [dotProduct, Fin.sum_univ_two, Pi.sub_apply, planarFinger]
  change normal t 1 * (point t 0 - center 0) + -normal t 0 * (point t 1 - center 1) = _
  ring

/-- If the centered support values vary about every center, the
continuous contact chart contains a spanning triple of wrenches. -/
theorem exists_planar_chart_basis_of_varying_centered_support
    (body : Set (EuclideanSpace ℝ (Fin 2))) (origin : Vector 2)
    (point normal : ℝ → Vector 2) (hp : Continuous point)
    (hn₀ : ∀ t, HasDerivAt (fun s => normal s 0) (normal t 1) t)
    (hn₁ : ∀ t, HasDerivAt (fun s => normal s 1) (-normal t 0) t)
    (hunit : ∀ t, ‖(EuclideanSpace.equiv (Fin 2) ℝ).symm (normal t)‖ = 1)
    (hsupport : let e := (EuclideanSpace.equiv (Fin 2) ℝ).symm
      ∀ t, IsInwardSupport body (e (point t)) (e (normal t)))
    (hvary : ∀ center : Vector 2, ∃ a b : ℝ, a < b ∧
      normal a ⬝ᵥ (point a - center) ≠ normal b ⬝ᵥ (point b - center)) :
    ∃ base : Fin 3 → ℝ, Function.Surjective (Fintype.linearCombination ℝ
      (fun i => planarFinger origin (point (base i)) (normal (base i)))) := by
  classical
  have hnormal : ∃ t, normal t ≠ normal 0 ∧ normal t ≠ -normal 0 := by
    by_contra! h
    apply planar_normal_not_locally_collinear normal hn₀ hn₁ hunit 0
    apply Eventually.of_forall
    intro t
    by_cases ht : normal t = normal 0
    · exact ⟨1, by rw [one_smul]; exact ht⟩
    · exact ⟨-1, by rw [neg_one_smul]; exact h t ht⟩
  obtain ⟨t, ht, ht'⟩ := hnormal
  have hnspan := planar_span_of_unit_ne_and_ne_neg (normal 0) (normal t) (hunit 0)
    (hunit t) ht ht'
  have hforce : Submodule.span ℝ (Set.range normal) = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨a, b, rfl⟩ := hnspan x
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self 0)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self t)))
  let W (t : ℝ) := planarFinger origin (point t) (normal t)
  have htop : Submodule.span ℝ (Set.range W) = ⊤ := by
    by_contra hproper
    obtain ⟨center, hz⟩ := exists_zero_moment_center_of_proper_planar_wrench_span
      origin point normal hforce hproper
    let f (t : ℝ) := normal t ⬝ᵥ (point t - center)
    have hd (t : ℝ) : HasDerivAt f 0 t := by
      have h := planar_centered_support_hasDerivAt_moment body center point normal hp hn₀ hn₁ hsupport t
      rwa [hz t] at h
    obtain ⟨a, b, hab, hne⟩ := hvary center
    have hc : Continuous f := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
    have hdiff : Differentiable ℝ f := fun t => (hd t).differentiableAt
    obtain ⟨x, _, hx⟩ := exists_deriv_eq_slope f hab hc.continuousOn hdiff.differentiableOn
    rw [(hd x).deriv] at hx
    exact hne (sub_eq_zero.mp ((div_eq_zero_iff.mp hx.symm).resolve_right
      (sub_ne_zero.mpr hab.ne'))).symm
  have hdim : Module.finrank ℝ (Submodule.span ℝ (Set.range W)) = 3 := by
    rw [htop, finrank_top]
    simp [PlanarWrench, LeanSolid.Math.Vector, Module.finrank_prod]
  have h := Submodule.exists_fun_fin_finrank_span_eq ℝ (Set.range W)
  rw [hdim] at h
  obtain ⟨basis, hmem, hspan, _⟩ := h
  choose base hbase using hmem
  refine ⟨base, ?_⟩
  change Function.Surjective (Fintype.linearCombination ℝ (W ∘ base))
  have he : W ∘ base = basis := funext hbase
  rw [he, ← span_range_eq_top_iff_surjective_fintypeLinearCombination, hspan, htop]

/-- Constant-width support charts give four fingers using continuity
of the supporting points. The wrench span follows from variation of
the centered supporting values about every possible center. -/
theorem exists_planar_formClosure_of_constant_width_continuous_support
    (body : Set (EuclideanSpace ℝ (Fin 2))) (center : Vector 2)
    (point normal : ℝ → Vector 2) (half : ℝ) (hp : Continuous point)
    (hn₀ : ∀ t, HasDerivAt (fun s => normal s 0) (normal t 1) t)
    (hn₁ : ∀ t, HasDerivAt (fun s => normal s 1) (-normal t 0) t)
    (hOpp : ∀ t, normal (t + half) = -normal t)
    (hunit : ∀ t, ‖(EuclideanSpace.equiv (Fin 2) ℝ).symm (normal t)‖ = 1)
    (hsupport : let e := (EuclideanSpace.equiv (Fin 2) ℝ).symm
      ∀ t, IsInwardSupport body (e (point t)) (e (normal t)))
    (width : ℝ) (hwidth : ∀ t, normal t ⬝ᵥ (point t - point (t + half)) = width)
    (hvary : ∀ c : Vector 2, ∃ a b : ℝ, a < b ∧
      normal a ⬝ᵥ (point a - c) ≠ normal b ⬝ᵥ (point b - c)) :
    ∃ wrench : Fin 4 → PlanarWrench,
      (∀ i, ∃ t, wrench i = planarFinger center (point t) (normal t)) ∧
      IsFormClosure wrench := by
  let W (t : ℝ) := planarFinger center (point t) (normal t)
  obtain ⟨base, hspan⟩ := exists_planar_chart_basis_of_varying_centered_support body center
    point normal hp hn₀ hn₁ hunit hsupport hvary
  have hpoint (j : Fin 2) : Continuous (fun t : ℝ => point t j) := (continuous_apply j).comp hp
  have hn (j : Fin 2) : Continuous (fun t : ℝ => normal t j) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    fin_cases j
    · exact (hn₀ t).continuousAt
    · exact (hn₁ t).continuousAt
  have hc : Continuous W := (continuous_pi hn).prodMk
    ((((hpoint 0).sub continuous_const).mul (hn 1)).sub
      (((hpoint 1).sub continuous_const).mul (hn 0)))
  have hop (t : ℝ) : ∃ s, W s = -W t := by
    refine ⟨t + half, Prod.ext (hOpp t) ?_⟩
    have hd := planar_support_width_hasDerivAt_of_continuous_support_map
      body center point normal half hp hn₀ hn₁ hOpp hsupport t
    rw [funext hwidth] at hd
    have hzero := hd.unique (hasDerivAt_const t width)
    exact eq_neg_of_add_eq_zero_right hzero
  have hline (i : Fin 3) : ¬ ∀ᶠ t in nhds (base i), ∃ c : ℝ, W t = c • W (base i) := by
    intro h
    apply planar_normal_not_locally_collinear normal hn₀ hn₁ hunit (base i)
    filter_upwards [h] with t ht
    obtain ⟨c, he⟩ := ht
    exact ⟨c, congrArg Prod.fst he⟩
  obtain ⟨wrench, hw, hclose⟩ :=
    exists_planar_formClosure_of_signed_chart_without_local_lines W hc hop base hspan hline
  refine ⟨wrench, fun i => ?_, hclose⟩
  obtain ⟨t, ht⟩ := hw i
  exact ⟨t, ht.symm⟩

/-- The explicit angle normal attains every Euclidean unit direction. -/
theorem exists_planarAngleNormal_eq_unit (n : EuclideanSpace ℝ (Fin 2)) (hn : ‖n‖ = 1) :
    ∃ t, (EuclideanSpace.equiv (Fin 2) ℝ).symm (planarAngleNormal t) = n := by
  let e := EuclideanSpace.equiv (Fin 2) ℝ
  let x := e n 0
  let y := e n 1
  have hxy : x ^ 2 + y ^ 2 = 1 := by
    have he : inner ℝ n n = e n ⬝ᵥ e n := by
      rw [PiLp.inner_apply]
      simp [e, dotProduct, pow_two]
    rw [real_inner_self_eq_norm_sq, hn, one_pow] at he
    simpa [x, y, dotProduct, Fin.sum_univ_two, pow_two] using he.symm
  have hxl : -1 ≤ x := by nlinarith [sq_nonneg y]
  have hxr : x ≤ 1 := by nlinarith [sq_nonneg y]
  have hs : Real.sin (Real.arccos x) = |y| := by
    rw [Real.sin_arccos, show 1 - x ^ 2 = y ^ 2 by linarith, Real.sqrt_sq_eq_abs]
  have hc := Real.cos_arccos hxl hxr
  by_cases hy : y ≤ 0
  · refine ⟨Real.arccos x, e.injective ?_⟩
    rw [e.apply_symm_apply]
    funext j
    fin_cases j
    · exact hc
    · change -Real.sin (Real.arccos x) = y
      rw [hs, abs_of_nonpos hy, neg_neg]
  · refine ⟨-Real.arccos x, e.injective ?_⟩
    rw [e.apply_symm_apply]
    funext j
    fin_cases j
    · change Real.cos (-Real.arccos x) = x
      rw [Real.cos_neg, hc]
    · change -Real.sin (-Real.arccos x) = y
      rw [Real.sin_neg, neg_neg, hs, abs_of_pos (lt_of_not_ge hy)]

/-- A nonempty compact strictly convex planar body that is not a disk
admits four frictionless supporting fingers. No differentiability of
its boundary or of its support-position map is required. -/
theorem exists_planar_formClosure_of_compact_strictConvex_not_disk
    (body : Set (EuclideanSpace ℝ (Fin 2))) (hcompact : IsCompact body)
    (hne : body.Nonempty) (hconvex : StrictConvex ℝ body)
    (hNoDisk : ∀ c : EuclideanSpace ℝ (Fin 2), ∀ r ≥ (0 : ℝ),
      body ≠ Metric.closedBall c r)
    (center : Vector 2) :
    ∃ wrench : Fin 4 → PlanarWrench, IsFormClosure wrench ∧
      ∀ i, ∃ p n : Vector 2,
        IsInwardSupport body ((EuclideanSpace.equiv (Fin 2) ℝ).symm p)
          ((EuclideanSpace.equiv (Fin 2) ℝ).symm n) ∧
        ‖(EuclideanSpace.equiv (Fin 2) ℝ).symm n‖ = 1 ∧
        wrench i = planarFinger center p n := by
  let e := (EuclideanSpace.equiv (Fin 2) ℝ).symm
  let n := planarAngleNormal
  obtain ⟨point, hp, hsupport⟩ := exists_continuous_planarAngle_support_map body hcompact hne hconvex
  have he (x y : Vector 2) : inner ℝ (e x) (e y) = x ⬝ᵥ y := by
    simp [e, PiLp.inner_apply, dotProduct, mul_comm]
  have hunit (t : ℝ) : ‖e (n t)‖ = 1 := by
    have h : ‖e (n t)‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, he]
      simp [n, planarAngleNormal, dotProduct, Fin.sum_univ_two, ← pow_two, Real.cos_sq_add_sin_sq]
    nlinarith [norm_nonneg (e (n t))]
  have h₀ (t : ℝ) : HasDerivAt (fun s => n s 0) (n t 1) t := Real.hasDerivAt_cos t
  have h₁ (t : ℝ) : HasDerivAt (fun s => n s 1) (-n t 0) t := (Real.hasDerivAt_sin t).neg
  have hOpp (t : ℝ) : n (t + Real.pi) = -n t := by
    funext i
    fin_cases i <;> simp [n, planarAngleNormal, Real.cos_add_pi, Real.sin_add_pi]
  have hnper : Function.Periodic n (2 * Real.pi) := by
    intro t
    simp [n, planarAngleNormal, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hpper : Function.Periodic point (2 * Real.pi) := by
    intro t
    by_contra hne'
    have hpos := (hsupport t).inner_pos_of_strictConvex hconvex (hsupport (t + 2 * Real.pi)).1
      (fun hz => hne' (e.injective hz))
    have hneg := (hsupport (t + 2 * Real.pi)).2.2 (e (point t)) (hsupport t).1
    change 0 ≤ inner ℝ (e (n (t + 2 * Real.pi))) (e (point t) - e (point (t + 2 * Real.pi))) at hneg
    rw [hnper t, ← neg_sub, inner_neg_right] at hneg
    linarith
  have hvary (c : Vector 2) : ∃ a b : ℝ, a < b ∧
      n a ⬝ᵥ (point a - c) ≠ n b ⬝ᵥ (point b - c) := by
    by_contra! h
    have hconst (t : ℝ) : n t ⬝ᵥ (point t - c) = n 0 ⬝ᵥ (point 0 - c) := by
      rcases lt_trichotomy t 0 with ht | ht | ht
      · exact h t 0 ht
      · rw [ht]
      · exact (h 0 t ht).symm
    have hsupport' (axis : EuclideanSpace ℝ (Fin 2)) (ha : ‖axis‖ = 1) :
        ∃ p, IsInwardSupport body p axis ∧
          inner ℝ axis (p - e c) = n 0 ⬝ᵥ (point 0 - c) := by
      obtain ⟨t, ht⟩ := exists_planarAngleNormal_eq_unit axis ha
      change e (n t) = axis at ht
      refine ⟨e (point t), ht ▸ hsupport t, ?_⟩
      rw [← ht, ← map_sub e, he, hconst]
    obtain ⟨r, hr, hball⟩ := eq_closedBall_of_constant_centered_support body hcompact.isClosed
      hconvex.convex (e c) (e (n 0)) (hunit 0) _ hsupport'
    exact hNoDisk (e c) r hr hball
  let width (t : ℝ) := n t ⬝ᵥ (point t - point (t + Real.pi))
  have hper : Function.Periodic width (2 * Real.pi) := by
    intro t
    change n (t + 2 * Real.pi) ⬝ᵥ (point (t + 2 * Real.pi) -
      point (t + 2 * Real.pi + Real.pi)) = width t
    rw [show t + 2 * Real.pi + Real.pi = (t + Real.pi) + 2 * Real.pi by ring,
      hnper t, hpper t, hpper (t + Real.pi)]
  have hresult : ∃ wrench : Fin 4 → PlanarWrench,
      (∀ i, ∃ t, wrench i = planarFinger center (point t) (n t)) ∧ IsFormClosure wrench := by
    by_cases hconst : ∀ t, width t = width 0
    · exact exists_planar_formClosure_of_constant_width_continuous_support
        body center point n Real.pi hp h₀ h₁ hOpp hunit hsupport (width 0) hconst hvary
    · push Not at hconst
      obtain ⟨t, ht⟩ := hconst
      have hdiff : ∃ a b, width a < width b := by
        rcases lt_or_gt_of_ne ht with h | h
        · exact ⟨t, 0, h⟩
        · exact ⟨0, t, h⟩
      obtain ⟨a, b, hab⟩ := hdiff
      exact exists_planar_formClosure_of_varying_width_continuous_support
        body hconvex center point n hp (2 * Real.pi) Real.pi a b
        (mul_pos zero_lt_two Real.pi_pos) h₀ h₁ hOpp hunit hsupport ⟨hper, hab⟩
  obtain ⟨wrench, hw, hc⟩ := hresult
  refine ⟨wrench, hc, fun i => ?_⟩
  obtain ⟨t, ht⟩ := hw i
  exact ⟨point t, n t, hsupport t, hunit t, ht⟩

/-- With three fixed basis wrenches, a fourth wrench closes the grasp
exactly when its three basis coordinates are strictly negative. -/
theorem planar_formClosure_append_iff_negative
    (basis : Fin 3 → PlanarWrench)
    (hspan : Function.Surjective (Fintype.linearCombination ℝ basis))
    (w : PlanarWrench) (c : Fin 3 → ℝ)
    (hc : Fintype.linearCombination ℝ basis c = w) :
    IsFormClosure (![basis 0, basis 1, basis 2, w] : Fin 4 → PlanarWrench) ↔
      ∀ i, c i < 0 := by
  let L := Fintype.linearCombination ℝ basis
  let fingers : Fin 4 → PlanarWrench := ![basis 0, basis 1, basis 2, w]
  have hdim : Module.finrank ℝ (Fin 3 → ℝ) = Module.finrank ℝ PlanarWrench := by
    simp [PlanarWrench, LeanSolid.Math.Vector, Module.finrank_prod]
  have hinj : Function.Injective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr hspan
  have eval (q : Fin 4 → ℝ) :
      Fintype.linearCombination ℝ fingers q =
        L (![q 0, q 1, q 2] : Fin 3 → ℝ) + q 3 • w := by
    simp [fingers, L, Fintype.linearCombination_apply, Fin.sum_univ_four, Fin.sum_univ_three]
  change IsFormClosure fingers ↔ _
  constructor
  · intro h i
    obtain ⟨q, hq, he⟩ := h 0
    rw [eval, neg_zero, ← hc, ← map_smul, ← map_add] at he
    have hvec : (![q 0, q 1, q 2] : Fin 3 → ℝ) + q 3 • c = 0 :=
      hinj (he.trans (map_zero L).symm)
    have hi := congrFun hvec i
    have hfirst : 0 < (![q 0, q 1, q 2] : Fin 3 → ℝ) i := by
      fin_cases i
      · exact hq 0
      · exact hq 1
      · exact hq 2
    change (![q 0, q 1, q 2] : Fin 3 → ℝ) i + q 3 * c i = 0 at hi
    by_contra! hn
    linarith [mul_nonneg (hq 3).le hn]
  · intro h
    apply (isFormClosure_iff fingers).mpr
    refine ⟨?_, ![-c 0, -c 1, -c 2, 1], ?_, ?_⟩
    · intro x
      obtain ⟨q, hq⟩ := hspan x
      refine ⟨![q 0, q 1, q 2, 0], ?_⟩
      rw [eval]
      have he : (![q 0, q 1, q 2] : Fin 3 → ℝ) = q := by
        funext i
        fin_cases i <;> rfl
      change L (![q 0, q 1, q 2] : Fin 3 → ℝ) + 0 • w = x
      rw [he, zero_smul, add_zero]
      exact hq
    · intro i
      fin_cases i
      · exact neg_pos.mpr (h 0)
      · exact neg_pos.mpr (h 1)
      · exact neg_pos.mpr (h 2)
      · exact zero_lt_one
    · rw [eval]
      have he : (![-c 0, -c 1, -c 2] : Fin 3 → ℝ) = -c := by
        funext i
        fin_cases i <;> rfl
      change L (![-c 0, -c 1, -c 2] : Fin 3 → ℝ) + 1 • w = 0
      rw [he, map_neg, one_smul, hc, neg_add_cancel]

/-- If only one coordinate can fail strict negativity at the two
endpoints, a successful convex combination guarantees a successful
endpoint. This replaces a single finger without increasing the count. -/
theorem planar_formClosure_replace_by_endpoint_of_one_varying_sign
    (basis : Fin 3 → PlanarWrench)
    (hspan : Function.Surjective (Fintype.linearCombination ℝ basis))
    (a b : PlanarWrench) (x y : Fin 3 → ℝ)
    (ha : Fintype.linearCombination ℝ basis x = a)
    (hb : Fintype.linearCombination ℝ basis y = b)
    (j : Fin 3) (hother : ∀ i ≠ j, x i < 0 ∧ y i < 0)
    (s : ℝ) (hs : 0 ≤ s) (hs₁ : s ≤ 1)
    (hclose : IsFormClosure (![basis 0, basis 1, basis 2, (1 - s) • a + s • b] :
      Fin 4 → PlanarWrench)) :
    IsFormClosure (![basis 0, basis 1, basis 2, a] : Fin 4 → PlanarWrench) ∨
      IsFormClosure (![basis 0, basis 1, basis 2, b] : Fin 4 → PlanarWrench) := by
  have he : Fintype.linearCombination ℝ basis ((1 - s) • x + s • y) =
      (1 - s) • a + s • b := by rw [map_add, map_smul, map_smul, ha, hb]
  have hneg := (planar_formClosure_append_iff_negative basis hspan _ _ he).mp hclose j
  change (1 - s) * x j + s * y j < 0 at hneg
  by_cases hxj : x j < 0
  · left
    apply (planar_formClosure_append_iff_negative basis hspan a x ha).mpr
    intro i
    by_cases hi : i = j
    · rwa [hi]
    · exact (hother i hi).1
  · have hyj : y j < 0 := by
      by_contra! hy
      linarith [mul_nonneg (sub_nonneg.mpr hs₁) (le_of_not_gt hxj), mul_nonneg hs hy]
    right
    apply (planar_formClosure_append_iff_negative basis hspan b y hb).mpr
    intro i
    by_cases hi : i = j
    · rwa [hi]
    · exact (hother i hi).2

/-- An algebraic obstruction to replacing a single contact by an
endpoint of its normal segment while keeping the other three fixed.
Both endpoint forces act at the same point. -/
theorem exists_planar_same_point_endpoint_replacement_failure :
    ∃ (basis : Fin 3 → PlanarWrench) (p n₁ n₂ : Vector 2),
      let a := planarFinger 0 p n₁
      let b := planarFinger 0 p n₂
      IsFormClosure (![basis 0, basis 1, basis 2, (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b] :
        Fin 4 → PlanarWrench) ∧
      (¬ IsFormClosure (![basis 0, basis 1, basis 2, a] : Fin 4 → PlanarWrench)) ∧
      (¬ IsFormClosure (![basis 0, basis 1, basis 2, b] : Fin 4 → PlanarWrench)) := by
  let basis : Fin 3 → PlanarWrench := ![(![1, 0], 0), (![0, 1], 0), (![1, 0], 1)]
  let p : Vector 2 := ![1 / 2, -(1 / 2)]
  let n₁ : Vector 2 := ![-3, 1]
  let n₂ : Vector 2 := ![0, -2]
  let a := planarFinger 0 p n₁
  let b := planarFinger 0 p n₂
  let x : Fin 3 → ℝ := ![-2, 1, -1]
  let y : Fin 3 → ℝ := ![1, -2, -1]
  have hspan : Function.Surjective (Fintype.linearCombination ℝ basis) := by
    intro z
    refine ⟨![z.1 0 - z.2, z.1 1, z.2], ?_⟩
    apply Prod.ext
    · funext j
      fin_cases j <;> simp [basis, Fintype.linearCombination_apply, Fin.sum_univ_three]
    · simp [basis, Fintype.linearCombination_apply, Fin.sum_univ_three]
  have hx : Fintype.linearCombination ℝ basis x = a := by
    apply Prod.ext
    · funext j
      fin_cases j <;> norm_num [basis, x, a, p, n₁, planarFinger,
        Fintype.linearCombination_apply, Fin.sum_univ_three]
    · norm_num [basis, x, a, p, n₁, planarFinger, Fintype.linearCombination_apply, Fin.sum_univ_three]
  have hy : Fintype.linearCombination ℝ basis y = b := by
    apply Prod.ext
    · funext j
      fin_cases j <;> norm_num [basis, y, b, p, n₂, planarFinger,
        Fintype.linearCombination_apply, Fin.sum_univ_three]
    · norm_num [basis, y, b, p, n₂, planarFinger, Fintype.linearCombination_apply, Fin.sum_univ_three]
  have hmid : Fintype.linearCombination ℝ basis ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) =
      (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b := by rw [map_add, map_smul, map_smul, hx, hy]
  refine ⟨basis, p, n₁, n₂, ?_, ?_, ?_⟩
  · apply (planar_formClosure_append_iff_negative basis hspan _ _ hmid).mpr
    intro j
    fin_cases j <;> norm_num [x, y]
  · intro h
    have he := (planar_formClosure_append_iff_negative basis hspan a x hx).mp h 1
    norm_num [x] at he
  · intro h
    have he := (planar_formClosure_append_iff_negative basis hspan b y hy).mp h 0
    norm_num [y] at he

/-- Each finger may be approximated independently by admissible wrenches
without losing four-finger closure. -/
theorem exists_planar_four_formClosure_of_mem_closure
    (admissible : Set PlanarWrench) (w : Fin 4 → PlanarWrench)
    (hw : IsFormClosure w) (happrox : ∀ i, w i ∈ closure admissible) :
    ∃ v : Fin 4 → PlanarWrench, IsFormClosure v ∧ ∀ i, v i ∈ admissible := by
  let choices := Set.pi (Set.univ : Set (Fin 4)) (fun _ => admissible)
  have hwmem : w ∈ closure choices :=
    mem_closure_pi.mpr (fun i _ => happrox i)
  obtain ⟨v, hvclose, hvchoices⟩ :=
    mem_closure_iff.mp hwmem _ (isOpen_setOf_formClosure (ι := Fin 4) (E := PlanarWrench)) hw
  exact ⟨v, hvclose, fun i => hvchoices i (Set.mem_univ i)⟩

/-- If each supporting wrench of a closing four-finger grasp splits into a
nonnegative combination of two admissible wrenches, at most six admissible
fingers suffice. The two terms may coincide at a regular contact. -/
theorem exists_planar_formClosure_card_le_six_of_split
    (admissible : Set PlanarWrench) (w : Fin 4 → PlanarWrench)
    (hw : IsFormClosure w)
    (hsplit : ∀ i, ∃ a ∈ admissible, ∃ b ∈ admissible, ∃ s t : ℝ,
      0 ≤ s ∧ 0 ≤ t ∧ w i = s • a + t • b) :
    ∃ contacts : Finset admissible, contacts.card ≤ 6 ∧
      IsFormClosure (fun i : contacts => i.val.val) := by
  classical
  let wrench : admissible → PlanarWrench := Subtype.val
  have hspan : IsPositiveSpanning wrench := by
    by_contra h
    obtain ⟨f, hf, hneg⟩ := (not_positiveSpanning_iff_separator wrench).mp h
    have honeSided (i : Fin 4) : f (w i) ≤ 0 := by
      obtain ⟨a, ha, b, hb, s, t, hs, ht, he⟩ := hsplit i
      rw [he, map_add, map_smul, map_smul]
      exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hs (hneg ⟨a, ha⟩))
        (mul_nonpos_of_nonneg_of_nonpos ht (hneg ⟨b, hb⟩))
    have hwspan : IsPositiveSpanning w :=
      isPositiveSpanning_of_formClosure_subfamily w Finset.univ (by
        intro x
        obtain ⟨q, hq, he⟩ := hw x
        refine ⟨fun i => q i.val, fun i => hq i.val, ?_⟩
        simp only [Fintype.linearCombination_apply] at he ⊢
        rwa [← Finset.sum_coe_sort])
    exact (not_positiveSpanning_iff_separator w).mpr ⟨f, hf, honeSided⟩ hwspan
  obtain ⟨contacts, hcard, hclose⟩ := exists_formClosure_card_le wrench hspan
  have hdim : Module.finrank ℝ PlanarWrench = 3 := by
    norm_num [PlanarWrench, LeanSolid.Math.Vector, Module.finrank_prod, Module.finrank_pi]
  exact ⟨contacts, by simpa [hdim] using hcard, hclose⟩

/-- For a strictly convex nondisk, a face-normal decomposition of unit
supporting normals gives a six-finger bound for the specified contacts. -/
theorem exists_planar_formClosure_card_le_six_of_normal_split
    (body : Set (EuclideanSpace ℝ (Fin 2))) (hcompact : IsCompact body)
    (hne : body.Nonempty) (hconvex : StrictConvex ℝ body)
    (hNoDisk : ∀ c : EuclideanSpace ℝ (Fin 2), ∀ r ≥ (0 : ℝ),
      body ≠ Metric.closedBall c r)
    (center : Vector 2) (allowed : Vector 2 → Vector 2 → Prop)
    (hsplit : ∀ p n : Vector 2,
      IsInwardSupport body ((EuclideanSpace.equiv (Fin 2) ℝ).symm p)
        ((EuclideanSpace.equiv (Fin 2) ℝ).symm n) →
      ‖(EuclideanSpace.equiv (Fin 2) ℝ).symm n‖ = 1 →
      ∃ a b : Vector 2, ∃ s t : ℝ,
        allowed p a ∧ allowed p b ∧ 0 ≤ s ∧ 0 ≤ t ∧ n = s • a + t • b) :
    ∃ contacts : Finset {w : PlanarWrench | ∃ p n, allowed p n ∧ w = planarFinger center p n},
      contacts.card ≤ 6 ∧ IsFormClosure (fun i : contacts => i.val.val) := by
  obtain ⟨w, hw, hsupport⟩ :=
    exists_planar_formClosure_of_compact_strictConvex_not_disk body hcompact hne
      hconvex hNoDisk center
  apply exists_planar_formClosure_card_le_six_of_split _ w hw
  intro i
  obtain ⟨p, n, hp, hn, hwi⟩ := hsupport i
  obtain ⟨a, b, s, t, ha, hb, hs, ht, he⟩ := hsplit p n hp hn
  refine ⟨planarFinger center p a, ⟨p, a, ha, rfl⟩,
    planarFinger center p b, ⟨p, b, hb, rfl⟩, s, t, hs, ht, ?_⟩
  rw [hwi, he]
  apply Prod.ext
  · rfl
  · simp only [planarFinger, Prod.smul_mk, Prod.mk_add_mk, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    ring

/-- The first three wrenches of a closing four-finger grasp give unique
signed coordinates. A positive preload eliminates the fourth coefficient. -/
theorem planar_four_formClosure_first_three_bijective
    (w : Fin 4 → PlanarWrench) (hw : IsFormClosure w) :
    Function.Bijective
      (Fintype.linearCombination ℝ (![w 0, w 1, w 2] : Fin 3 → PlanarWrench)) := by
  obtain ⟨hspan, q, hq, hzero⟩ := (isFormClosure_iff w).mp hw
  have hsurj : Function.Surjective
      (Fintype.linearCombination ℝ (![w 0, w 1, w 2] : Fin 3 → PlanarWrench)) := by
    intro target
    obtain ⟨a, ha⟩ := hspan target
    let b := a - (a 3 / q 3) • q
    have hb : Fintype.linearCombination ℝ w b = target := by
      simp [b, map_sub, map_smul, ha, hzero]
    have hb3 : b 3 = 0 := by
      change a 3 - (a 3 / q 3) * q 3 = 0
      rw [div_mul_cancel₀ _ (hq 3).ne', sub_self]
    refine ⟨![b 0, b 1, b 2], ?_⟩
    simpa [Fintype.linearCombination_apply, Fin.sum_univ_four, Fin.sum_univ_three, hb3]
      using hb
  have hdim : Module.finrank ℝ (Fin 3 → ℝ) = Module.finrank ℝ PlanarWrench := by
    simp [PlanarWrench, LeanSolid.Math.Vector, Module.finrank_prod]
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr hsurj, hsurj⟩

/-- A radial antipodal pair contributes opposite wrenches. Keeping both
members of the pair cannot yield a closing grasp with only two extra fingers. -/
theorem not_planar_formClosure_of_opposite_pair
    (u v z : PlanarWrench) :
    ¬ IsFormClosure (![u, -u, v, z] : Fin 4 → PlanarWrench) := by
  intro h
  let w : Fin 4 → PlanarWrench := ![u, -u, v, z]
  have hinj := (planar_four_formClosure_first_three_bijective w h).1
  have he : (![1, 1, 0] : Fin 3 → ℝ) = 0 := by
    apply hinj
    simp [w, Fintype.linearCombination_apply, Fin.sum_univ_three]
  have hone := congrFun he (0 : Fin 3)
  norm_num at hone

/-- In the maximal-disk antipodal case, the two exact radial contacts
cannot both be retained in this four-finger construction. -/
theorem not_planar_formClosure_of_radial_antipodal_fingers
    (center axis : Vector 2) (radius : ℝ) (v z : PlanarWrench) :
    ¬ IsFormClosure
      (![planarFinger center (center - radius • axis) axis,
         planarFinger center (center + radius • axis) (-axis), v, z] :
        Fin 4 → PlanarWrench) := by
  have h₁ : planarFinger center (center - radius • axis) axis = (axis, 0) := by
    apply Prod.ext
    · rfl
    · simp [planarFinger, Pi.sub_apply, Pi.smul_apply]
      ring
  have h₂ : planarFinger center (center + radius • axis) (-axis) =
      -((axis, 0) : PlanarWrench) := by
    apply Prod.ext
    · rfl
    · simp [planarFinger, Pi.add_apply, Pi.neg_apply, Pi.smul_apply]
      ring
  rw [h₁, h₂]
  exact not_planar_formClosure_of_opposite_pair _ v z

/-- With one radial finger along the first coordinate axis, balancing
transverse force and moment determines the loads of the next two fingers
relative to the fourth. The remaining load balances axial force. -/
theorem planar_four_formClosure_radial_iff
    (v w z : PlanarWrench)
    (hdet : v.1 1 * w.2 - w.1 1 * v.2 ≠ 0) :
    let d := v.1 1 * w.2 - w.1 1 * v.2
    let b := (w.1 1 * z.2 - z.1 1 * w.2) / d
    let c := (z.1 1 * v.2 - v.1 1 * z.2) / d
    IsFormClosure (![(![1, 0], 0), v, w, z] : Fin 4 → PlanarWrench) ↔
      0 < b ∧ 0 < c ∧ z.1 0 + b * v.1 0 + c * w.1 0 < 0 := by
  let d := v.1 1 * w.2 - w.1 1 * v.2
  let radial : PlanarWrench := (![1, 0], 0)
  let basis : Fin 3 → PlanarWrench := ![radial, v, w]
  let B (x : PlanarWrench) := (w.1 1 * x.2 - x.1 1 * w.2) / d
  let C (x : PlanarWrench) := (x.1 1 * v.2 - v.1 1 * x.2) / d
  let A (x : PlanarWrench) := x.1 0 + B x * v.1 0 + C x * w.1 0
  let coord (x : PlanarWrench) : Fin 3 → ℝ := ![A x, -B x, -C x]
  have hd : d ≠ 0 := hdet
  have hcoords (x : PlanarWrench) :
      Fintype.linearCombination ℝ basis (coord x) = x := by
    have hb : B x * d = w.1 1 * x.2 - x.1 1 * w.2 := div_mul_cancel₀ _ hd
    have hc : C x * d = x.1 1 * v.2 - v.1 1 * x.2 := div_mul_cancel₀ _ hd
    apply Prod.ext
    · funext i
      fin_cases i
      · simp [basis, radial, coord, A, Fintype.linearCombination_apply, Fin.sum_univ_three,
          Matrix.vecHead, Matrix.vecTail, Pi.smul_apply]
        ring
      · simp [basis, radial, coord, Fintype.linearCombination_apply, Fin.sum_univ_three,
          Matrix.vecHead, Matrix.vecTail, Pi.smul_apply]
        apply (mul_left_injective₀ hd)
        linear_combination -v.1 1 * hb - w.1 1 * hc
    · simp [basis, radial, coord, Fintype.linearCombination_apply, Fin.sum_univ_three]
      apply (mul_left_injective₀ hd)
      linear_combination -v.2 * hb - w.2 * hc
  have hspan : Function.Surjective (Fintype.linearCombination ℝ basis) :=
    fun x => ⟨coord x, hcoords x⟩
  change IsFormClosure (![basis 0, basis 1, basis 2, z] : Fin 4 → PlanarWrench) ↔
    0 < B z ∧ 0 < C z ∧ A z < 0
  rw [planar_formClosure_append_iff_negative basis hspan z (coord z) (hcoords z)]
  constructor
  · intro h
    exact ⟨neg_lt_zero.mp (h 1), neg_lt_zero.mp (h 2), h 0⟩
  · rintro ⟨hb, hc, ha⟩ i
    fin_cases i
    · exact ha
    · exact neg_lt_zero.mpr hb
    · exact neg_lt_zero.mpr hc

/-- Two inward forces lying on opposite sides of the antipodal direction
can be paired with a nonradial axial finger. Their transverse force balance
must produce a moment opposite to that axial finger's moment. -/
theorem planar_four_formClosure_of_axial_finger_and_flanking_contacts
    (v w : PlanarWrench) (moment : ℝ)
    (hv : 0 < v.1 1) (hw : w.1 1 < 0)
    (hvx : v.1 0 ≤ 0) (hwx : w.1 0 ≤ 0)
    (hturn : moment * (v.1 1 * w.2 - w.1 1 * v.2) < 0) :
    IsFormClosure (![(![1, 0], 0), v, w, (![-1, 0], moment)] :
      Fin 4 → PlanarWrench) := by
  let d := v.1 1 * w.2 - w.1 1 * v.2
  have hd : d ≠ 0 := by
    intro he
    have h : moment * d < 0 := hturn
    simp [he] at h
  apply (planar_four_formClosure_radial_iff v w (![-1, 0], moment) hd).mpr
  change 0 < (w.1 1 * moment - 0 * w.2) / d ∧
    0 < (0 * v.2 - v.1 1 * moment) / d ∧
    -1 + (w.1 1 * moment - 0 * w.2) / d * v.1 0 +
      (0 * v.2 - v.1 1 * moment) / d * w.1 0 < 0
  have hratio : moment / d < 0 := by
    have he : moment / d = moment * d / d ^ 2 := by
      field_simp [hd]
    rw [he]
    exact div_neg_of_neg_of_pos hturn (sq_pos_of_ne_zero hd)
  simp only [zero_mul, sub_zero, zero_sub, mul_div_assoc, neg_div]
  have hb := mul_pos_of_neg_of_neg hw hratio
  have hc := neg_pos.mpr (mul_neg_of_pos_of_neg hv hratio)
  exact ⟨hb, hc, by
    linarith [mul_nonpos_of_nonneg_of_nonpos hb.le hvx,
      mul_nonpos_of_nonneg_of_nonpos hc.le hwx]⟩

/-- In a closing four-finger family with a fixed axial radial finger,
any two of the remaining fingers must be independent after projecting
their wrenches onto transverse force and moment. -/
theorem planar_four_formClosure_radial_det_ne
    (v w z : PlanarWrench)
    (h : IsFormClosure (![(![1, 0], 0), v, w, z] : Fin 4 → PlanarWrench)) :
    v.1 1 * w.2 - w.1 1 * v.2 ≠ 0 := by
  let fingers : Fin 4 → PlanarWrench := ![(![1, 0], 0), v, w, z]
  have hspan := (planar_four_formClosure_first_three_bijective fingers h).2
  have project (y m : ℝ) :
      ∃ b c : ℝ, b * v.1 1 + c * w.1 1 = y ∧ b * v.2 + c * w.2 = m := by
    obtain ⟨a, ha⟩ := hspan ((![0, y], m) : PlanarWrench)
    refine ⟨a 1, a 2, ?_, ?_⟩
    · have hy := congrFun (congrArg Prod.fst ha) (1 : Fin 2)
      simpa [fingers, Fintype.linearCombination_apply, Fin.sum_univ_three,
        Matrix.vecHead, Matrix.vecTail, Pi.smul_apply] using hy
    · have hm := congrArg Prod.snd ha
      simpa [fingers, Fintype.linearCombination_apply, Fin.sum_univ_three] using hm
  intro hdet
  obtain ⟨b, c, hy, hm⟩ := project 0 1
  have hv : v.1 1 = 0 := by
    linear_combination -v.1 1 * hm + v.2 * hy + c * hdet
  have hw : w.1 1 = 0 := by
    linear_combination -w.1 1 * hm + w.2 * hy - b * hdet
  obtain ⟨r, s, hrs, _⟩ := project 1 0
  simp [hv, hw] at hrs

/-- A division-free selection criterion. The three products compare
oriented determinants, including for degenerate candidate triples. -/
theorem planar_four_formClosure_radial_iff_determinant_products
    (v w z : PlanarWrench) :
    let d := v.1 1 * w.2 - w.1 1 * v.2
    let b := w.1 1 * z.2 - z.1 1 * w.2
    let c := z.1 1 * v.2 - v.1 1 * z.2
    let a := d * z.1 0 + b * v.1 0 + c * w.1 0
    IsFormClosure (![(![1, 0], 0), v, w, z] : Fin 4 → PlanarWrench) ↔
      0 < b * d ∧ 0 < c * d ∧ a * d < 0 := by
  let d := v.1 1 * w.2 - w.1 1 * v.2
  let b := w.1 1 * z.2 - z.1 1 * w.2
  let c := z.1 1 * v.2 - v.1 1 * z.2
  let a := d * z.1 0 + b * v.1 0 + c * w.1 0
  change _ ↔ 0 < b * d ∧ 0 < c * d ∧ a * d < 0
  by_cases hd : d = 0
  · simp only [hd, mul_zero, lt_self_iff_false, false_and]
    exact iff_false_intro (fun h => planar_four_formClosure_radial_det_ne v w z h hd)
  have hd₂ : 0 < d ^ 2 := sq_pos_of_ne_zero hd
  have scale (x : ℝ) : (x / d) * d ^ 2 = x * d := by
    rw [pow_two, ← mul_assoc, div_mul_cancel₀ _ hd]
  have axial : (z.1 0 + b / d * v.1 0 + c / d * w.1 0) * d ^ 2 = a * d := by
    calc
      _ = z.1 0 * d ^ 2 + ((b / d) * d ^ 2) * v.1 0 +
          ((c / d) * d ^ 2) * w.1 0 := by ring
      _ = _ := by rw [scale, scale]; dsimp [a]; ring
  have criterion :
      IsFormClosure (![(![1, 0], 0), v, w, z] : Fin 4 → PlanarWrench) ↔
        0 < b / d ∧ 0 < c / d ∧ z.1 0 + b / d * v.1 0 + c / d * w.1 0 < 0 :=
    planar_four_formClosure_radial_iff v w z hd
  rw [criterion]
  rw [← scale b, ← scale c, ← axial]
  have negative (x : ℝ) : x * d ^ 2 < 0 ↔ x < 0 := by
    refine ⟨fun h => lt_of_mul_lt_mul_right ?_ hd₂.le,
      fun h => mul_neg_of_neg_of_pos h hd₂⟩
    simpa only [zero_mul] using h
  simp only [mul_pos_iff_of_pos_right hd₂, negative]

/-- Across an angular interval where both opposite supporting points
stay fixed, the couple moment is monotone for the inward signed width. -/
theorem planar_coupleMoment_monotoneOn_of_fixed_points
    (center p q : Vector 2) (l r : ℝ)
    (hwidth : ∀ t ∈ Icc l r, planarAngleNormal t ⬝ᵥ (p - q) ≤ 0) :
    MonotoneOn (fun t => (planarFinger center p (planarAngleNormal t)).2 +
      (planarFinger center q (-planarAngleNormal t)).2) (Icc l r) := by
  let M : ℝ → ℝ := fun t => (planarFinger center p (planarAngleNormal t)).2 +
    (planarFinger center q (-planarAngleNormal t)).2
  have hM (t : ℝ) :
      HasDerivAt M (-(planarAngleNormal t ⬝ᵥ (p - q))) t := by
    have h := ((Real.hasDerivAt_sin t).neg.const_mul (p 0 - q 0)).sub
      ((Real.hasDerivAt_cos t).const_mul (p 1 - q 1))
    have he : M = fun t => (p 0 - q 0) * -Real.sin t - (p 1 - q 1) * Real.cos t := by
      funext t
      simp [M, planarFinger, planarAngleNormal, Pi.neg_apply]
      ring
    rw [he]
    apply h.congr_deriv
    simp [planarAngleNormal, dotProduct, Fin.sum_univ_two, Pi.sub_apply]
    ring
  apply monotoneOn_of_deriv_nonneg (convex_Icc l r)
    (fun t _ => (hM t).continuousAt.continuousWithinAt)
    (fun t _ => (hM t).differentiableAt.differentiableWithinAt)
  intro t ht
  rw [(hM t).deriv]
  exact neg_nonneg.mpr (hwidth t (interior_subset ht))

/-- A varying-width chart gives four admissible fingers if at each
excluded angle the couple moment is bracketed by admissible pairs. -/
theorem exists_planar_formClosure_of_varying_width_with_bracketed_moments
    (available : Set PlanarWrench) (center : Vector 2) (point normal : ℝ → Vector 2)
    (period half low high : ℝ) (hperiod : 0 < period)
    (hOpp : ∀ t, normal (t + half) = -normal t)
    (hunit : ∀ t, ‖(EuclideanSpace.equiv (Fin 2) ℝ).symm (normal t)‖ = 1)
    (hunique : ∀ a b, normal b = normal a → point b = point a) :
    let W := fun t => planarFinger center (point t) (normal t)
    let M := fun t => (W t).2 + (W (t + half)).2
    let width := fun t => normal t ⬝ᵥ (point t - point (t + half))
    (∀ t, HasDerivAt width (M t) t) →
    Function.Periodic width period → width low < width high →
    (∀ t, ∃ a b, W a ∈ available ∧ W (a + half) ∈ available ∧
      W b ∈ available ∧ W (b + half) ∈ available ∧ M a ≤ M t ∧ M t ≤ M b) →
    ∃ w : Fin 4 → PlanarWrench, (∀ i, w i ∈ available) ∧ IsFormClosure w := by
  dsimp only
  intro hd hper hval hbracket
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ :=
    exists_opposite_derivatives_of_periodic _ _ hd period low high hperiod hper hval
  obtain ⟨_, a', _, _, ha₀, ha₁, _, ha'⟩ := hbracket a
  obtain ⟨b', _, hb₀, hb₁, _, _, hb', _⟩ := hbracket b
  exact exists_planar_formClosure_of_opposite_couple_signs available center point normal
    half hOpp hunit hunique ⟨a', ha₀, ha₁, ha.trans_le ha'⟩
    ⟨b', hb₀, hb₁, hb'.trans_lt hb⟩

/-- Endpoint selection works in either direction of monotonicity. -/
theorem exists_planar_formClosure_of_varying_width_with_monotone_gaps
    (available : Set PlanarWrench) (center : Vector 2) (point normal : ℝ → Vector 2)
    (period half low high : ℝ) (hperiod : 0 < period)
    (hOpp : ∀ t, normal (t + half) = -normal t)
    (hunit : ∀ t, ‖(EuclideanSpace.equiv (Fin 2) ℝ).symm (normal t)‖ = 1)
    (hunique : ∀ a b, normal b = normal a → point b = point a) :
    let W := fun t => planarFinger center (point t) (normal t)
    let M := fun t => (W t).2 + (W (t + half)).2
    let width := fun t => normal t ⬝ᵥ (point t - point (t + half))
    (∀ t, HasDerivAt width (M t) t) →
    Function.Periodic width period → width low < width high →
    (∀ t, (W t ∈ available ∧ W (t + half) ∈ available) ∨
      ∃ l r, t ∈ Icc l r ∧
        (W l ∈ available ∧ W (l + half) ∈ available) ∧
        (W r ∈ available ∧ W (r + half) ∈ available) ∧
        (MonotoneOn M (Icc l r) ∨ AntitoneOn M (Icc l r))) →
    ∃ w : Fin 4 → PlanarWrench, (∀ i, w i ∈ available) ∧ IsFormClosure w := by
  dsimp only
  intro hd hper hval hcover
  apply exists_planar_formClosure_of_varying_width_with_bracketed_moments available center
    point normal period half low high hperiod hOpp hunit hunique hd hper hval
  intro t
  rcases hcover t with h | ⟨l, r, ht, hl, hr, hmono | hanti⟩
  · exact ⟨t, t, h.1, h.2, h.1, h.2, le_rfl, le_rfl⟩
  · have hl' : l ∈ Icc l r := ⟨le_rfl, ht.1.trans ht.2⟩
    have hr' : r ∈ Icc l r := ⟨ht.1.trans ht.2, le_rfl⟩
    exact ⟨l, r, hl.1, hl.2, hr.1, hr.2, hmono hl' ht ht.1, hmono ht hr' ht.2⟩
  · have hl' : l ∈ Icc l r := ⟨le_rfl, ht.1.trans ht.2⟩
    have hr' : r ∈ Icc l r := ⟨ht.1.trans ht.2, le_rfl⟩
    exact ⟨r, l, hr.1, hr.2, hl.1, hl.2, hanti ht hr' ht.2, hanti hl' ht ht.1⟩

/-- A varying-width chart still gives four admissible fingers if every
excluded angle lies in a fixed-point interval with admissible opposite
pairs at both endpoints. -/
theorem exists_planar_formClosure_of_varying_width_with_fixed_point_gaps
    (available : Set PlanarWrench) (center : Vector 2) (point : ℝ → Vector 2)
    (period half low high : ℝ) (hperiod : 0 < period)
    (hOpp : ∀ t, planarAngleNormal (t + half) = -planarAngleNormal t)
    (hunit : ∀ t, ‖(EuclideanSpace.equiv (Fin 2) ℝ).symm (planarAngleNormal t)‖ = 1)
    (hunique : ∀ a b, planarAngleNormal b = planarAngleNormal a → point b = point a) :
    let W := fun t => planarFinger center (point t) (planarAngleNormal t)
    let width := fun t => planarAngleNormal t ⬝ᵥ (point t - point (t + half))
    (∀ t, HasDerivAt width ((W t).2 + (W (t + half)).2) t) →
    (∀ t, width t ≤ 0) →
    Function.Periodic width period → width low < width high →
    (∀ t, (W t ∈ available ∧ W (t + half) ∈ available) ∨
      ∃ l r, t ∈ Icc l r ∧
        (W l ∈ available ∧ W (l + half) ∈ available) ∧
        (W r ∈ available ∧ W (r + half) ∈ available) ∧
        ∀ s ∈ Icc l r, point s = point t ∧ point (s + half) = point (t + half)) →
    ∃ w : Fin 4 → PlanarWrench, (∀ i, w i ∈ available) ∧ IsFormClosure w := by
  dsimp only
  intro hd hwidth hper hval hcover
  let W (t : ℝ) := planarFinger center (point t) (planarAngleNormal t)
  let M (t : ℝ) := (W t).2 + (W (t + half)).2
  have monotoneGap (t l r : ℝ)
      (hfixed : ∀ s ∈ Icc l r, point s = point t ∧ point (s + half) = point (t + half)) :
      MonotoneOn M (Icc l r) := by
    have hlocal (s : ℝ) (hs : s ∈ Icc l r) :
        M s = (planarFinger center (point t) (planarAngleNormal s)).2 +
          (planarFinger center (point (t + half)) (-planarAngleNormal s)).2 := by
      simp only [M, W, (hfixed s hs).1, (hfixed s hs).2, hOpp s]
    have hwidth' (s : ℝ) (hs : s ∈ Icc l r) :
        planarAngleNormal s ⬝ᵥ (point t - point (t + half)) ≤ 0 := by
      simpa only [(hfixed s hs).1, (hfixed s hs).2] using hwidth s
    have hmono := planar_coupleMoment_monotoneOn_of_fixed_points center (point t)
      (point (t + half)) l r hwidth'
    intro a ha b hb hab
    rw [hlocal a ha, hlocal b hb]
    exact hmono ha hb hab
  apply exists_planar_formClosure_of_varying_width_with_monotone_gaps available center
    point planarAngleNormal period half low high hperiod hOpp hunit hunique hd hper hval
  intro t
  rcases hcover t with h | ⟨l, r, ht, hl, hr, hfixed⟩
  · exact Or.inl h
  · exact Or.inr ⟨l, r, ht, hl, hr, Or.inl (monotoneGap t l r hfixed)⟩

/-- Four admissible contacts for a continuous strictly convex supporting
chart with varying width and fixed-point gaps with admissible endpoints. -/
theorem exists_planar_formClosure_of_strictConvex_support_with_fixed_point_gaps
    (body : Set (EuclideanSpace ℝ (Fin 2))) (hconvex : StrictConvex ℝ body)
    (available : Set PlanarWrench) (center : Vector 2)
    (point : ℝ → Vector 2) (hp : Continuous point)
    (hsupport : let e := (EuclideanSpace.equiv (Fin 2) ℝ).symm
      ∀ t, IsInwardSupport body (e (point t)) (e (planarAngleNormal t)))
    (low high : ℝ) :
    let W := fun t => planarFinger center (point t) (planarAngleNormal t)
    let width := fun t => planarAngleNormal t ⬝ᵥ (point t - point (t + Real.pi))
    Function.Periodic width (2 * Real.pi) → width low < width high →
    (∀ t, (W t ∈ available ∧ W (t + Real.pi) ∈ available) ∨
      ∃ l r, t ∈ Icc l r ∧
        (W l ∈ available ∧ W (l + Real.pi) ∈ available) ∧
        (W r ∈ available ∧ W (r + Real.pi) ∈ available) ∧
        ∀ s ∈ Icc l r, point s = point t ∧ point (s + Real.pi) = point (t + Real.pi)) →
    ∃ w : Fin 4 → PlanarWrench, (∀ i, w i ∈ available) ∧ IsFormClosure w := by
  dsimp only
  intro hper hval hcover
  let e := (EuclideanSpace.equiv (Fin 2) ℝ).symm
  have he (x y : Vector 2) : inner ℝ (e x) (e y) = x ⬝ᵥ y := by
    simp [e, PiLp.inner_apply, dotProduct, mul_comm]
  have hOpp (t : ℝ) : planarAngleNormal (t + Real.pi) = -planarAngleNormal t := by
    funext j
    fin_cases j <;> simp [planarAngleNormal, Real.cos_add_pi, Real.sin_add_pi]
  have hunit (t : ℝ) : ‖e (planarAngleNormal t)‖ = 1 := by
    have hsquare : ‖e (planarAngleNormal t)‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, he]
      simp [planarAngleNormal, dotProduct, Fin.sum_univ_two, ← pow_two,
        Real.cos_sq_add_sin_sq]
    nlinarith [norm_nonneg (e (planarAngleNormal t))]
  have hunique (a b : ℝ) (hn : planarAngleNormal b = planarAngleNormal a) :
      point b = point a := by
    by_contra hne
    have hx := (hsupport a).inner_pos_of_strictConvex hconvex (hsupport b).1
      (fun he => hne (e.injective he))
    have hy := (hsupport b).2.2 (e (point a)) (hsupport a).1
    change 0 ≤ inner ℝ (e (planarAngleNormal b)) (e (point a) - e (point b)) at hy
    rw [hn, ← neg_sub, inner_neg_right] at hy
    linarith
  apply exists_planar_formClosure_of_varying_width_with_fixed_point_gaps available center
    point (2 * Real.pi) Real.pi low high (mul_pos zero_lt_two Real.pi_pos)
    hOpp hunit hunique _ _ hper hval hcover
  · exact planar_support_width_hasDerivAt_of_continuous_support_map body center point
      planarAngleNormal Real.pi hp (fun t => Real.hasDerivAt_cos t)
      (fun t => (Real.hasDerivAt_sin t).neg) hOpp hsupport
  · intro t
    have hs := (hsupport t).2.2 (e (point (t + Real.pi))) (hsupport (t + Real.pi)).1
    change 0 ≤ inner ℝ (e (planarAngleNormal t)) (e (point (t + Real.pi)) - e (point t)) at hs
    rw [inner_sub_right, he, he] at hs
    change planarAngleNormal t ⬝ᵥ (point t - point (t + Real.pi)) ≤ 0
    rw [dotProduct_sub]
    linarith

/-- The derivative of the opposite couple includes the tangential
rate of change of the chord joining the supporting points. -/
theorem planar_coupleMoment_hasDerivAt_of_chord_rate
    (center : Vector 2) (p q : ℝ → Vector 2) (t rate : ℝ)
    (h₀ : HasDerivAt (fun s => p s 0 - q s 0) (rate * -Real.sin t) t)
    (h₁ : HasDerivAt (fun s => p s 1 - q s 1) (rate * -Real.cos t) t) :
    HasDerivAt (fun s => (planarFinger center (p s) (planarAngleNormal s)).2 +
      (planarFinger center (q s) (-planarAngleNormal s)).2)
      (rate - planarAngleNormal t ⬝ᵥ (p t - q t)) t := by
  have he : (fun s => (planarFinger center (p s) (planarAngleNormal s)).2 +
      (planarFinger center (q s) (-planarAngleNormal s)).2) =
      fun s => (p s 0 - q s 0) * -Real.sin s - (p s 1 - q s 1) * Real.cos s := by
    funext s
    simp [planarFinger, planarAngleNormal, Pi.neg_apply]
    ring
  rw [he]
  apply ((h₀.mul (Real.hasDerivAt_sin t).neg).sub (h₁.mul (Real.hasDerivAt_cos t))).congr_deriv
  simp only [planarAngleNormal, dotProduct, Fin.sum_univ_two, Pi.sub_apply, Pi.neg_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination rate * (Real.cos_sq_add_sin_sq t)

/-- Comparing the opposite tangential speed with the unsigned width
determines the direction of monotonicity on a one-sided gap. -/
theorem planar_coupleMoment_monotonicity_of_one_fixed_point
    (center p : Vector 2) (q : ℝ → Vector 2) (speed : ℝ → ℝ) (l r : ℝ)
    (hq : ContinuousOn q (Icc l r))
    (h₀ : ∀ t ∈ interior (Icc l r),
      HasDerivAt (fun s => q s 0) (speed t * -Real.sin t) t)
    (h₁ : ∀ t ∈ interior (Icc l r),
      HasDerivAt (fun s => q s 1) (speed t * -Real.cos t) t) :
    let M := fun t => (planarFinger center p (planarAngleNormal t)).2 +
      (planarFinger center (q t) (-planarAngleNormal t)).2
    let width := fun t => -(planarAngleNormal t ⬝ᵥ (p - q t))
    ((∀ t ∈ interior (Icc l r), speed t ≤ width t) → MonotoneOn M (Icc l r)) ∧
    ((∀ t ∈ interior (Icc l r), width t ≤ speed t) → AntitoneOn M (Icc l r)) := by
  let M := fun t => (planarFinger center p (planarAngleNormal t)).2 +
    (planarFinger center (q t) (-planarAngleNormal t)).2
  have hM (t : ℝ) (ht : t ∈ interior (Icc l r)) :
      HasDerivAt M (-speed t - planarAngleNormal t ⬝ᵥ (p - q t)) t := by
    apply planar_coupleMoment_hasDerivAt_of_chord_rate center (fun _ => p) q t (-speed t)
    · simpa only [neg_mul] using (h₀ t ht).const_sub (p 0)
    · simpa only [neg_mul] using (h₁ t ht).const_sub (p 1)
  have he : M = fun t => (p 0 - q t 0) * -Real.sin t - (p 1 - q t 1) * Real.cos t := by
    funext t
    simp [M, planarFinger, planarAngleNormal, Pi.neg_apply]
    ring
  have hcont (i : Fin 2) : ContinuousOn (fun t => q t i) (Icc l r) :=
    (continuous_apply i).comp_continuousOn hq
  have hc : ContinuousOn M (Icc l r) := by
    rw [he]
    exact ((continuousOn_const.sub (hcont 0)).mul Real.continuous_sin.neg.continuousOn).sub
      ((continuousOn_const.sub (hcont 1)).mul Real.continuous_cos.continuousOn)
  have hdiff : DifferentiableOn ℝ M (interior (Icc l r)) :=
    fun t ht => (hM t ht).differentiableAt.differentiableWithinAt
  constructor
  · intro hbound
    apply monotoneOn_of_deriv_nonneg (convex_Icc l r) hc hdiff
    intro t ht
    rw [(hM t ht).deriv]
    linarith [hbound t ht]
  · intro hbound
    apply antitoneOn_of_deriv_nonpos (convex_Icc l r) hc hdiff
    intro t ht
    rw [(hM t ht).deriv]
    linarith [hbound t ht]

/-- A varying-width chart permits a moving opposite point on a gap
when its tangential speed does not exceed the unsigned support width. -/
theorem exists_planar_formClosure_of_varying_width_with_one_fixed_point_gaps
    (available : Set PlanarWrench) (center : Vector 2) (point : ℝ → Vector 2)
    (hp : Continuous point) (period half low high : ℝ) (hperiod : 0 < period)
    (hOpp : ∀ t, planarAngleNormal (t + half) = -planarAngleNormal t)
    (hunit : ∀ t, ‖(EuclideanSpace.equiv (Fin 2) ℝ).symm (planarAngleNormal t)‖ = 1)
    (hunique : ∀ a b, planarAngleNormal b = planarAngleNormal a → point b = point a) :
    let W := fun t => planarFinger center (point t) (planarAngleNormal t)
    let width := fun t => planarAngleNormal t ⬝ᵥ (point t - point (t + half))
    (∀ t, HasDerivAt width ((W t).2 + (W (t + half)).2) t) →
    Function.Periodic width period → width low < width high →
    (∀ t, (W t ∈ available ∧ W (t + half) ∈ available) ∨
      ∃ (l r : ℝ) (speed : ℝ → ℝ), t ∈ Icc l r ∧
        (W l ∈ available ∧ W (l + half) ∈ available) ∧
        (W r ∈ available ∧ W (r + half) ∈ available) ∧
        (∀ s ∈ Icc l r, point s = point t) ∧
        (∀ s ∈ interior (Icc l r),
          HasDerivAt (fun x => point (x + half) 0) (speed s * -Real.sin s) s ∧
          HasDerivAt (fun x => point (x + half) 1) (speed s * -Real.cos s) s ∧
          speed s ≤ -width s)) →
    ∃ w : Fin 4 → PlanarWrench, (∀ i, w i ∈ available) ∧ IsFormClosure w := by
  dsimp only
  intro hd hper hval hcover
  apply exists_planar_formClosure_of_varying_width_with_monotone_gaps available center
    point planarAngleNormal period half low high hperiod hOpp hunit hunique hd hper hval
  intro t
  rcases hcover t with h | ⟨l, r, speed, ht, hl, hr, hfixed, hrates⟩
  · exact Or.inl h
  · let q := fun s => point (s + half)
    have hmono := (planar_coupleMoment_monotonicity_of_one_fixed_point center (point t)
      q speed l r (hp.comp (continuous_id.add continuous_const)).continuousOn
      (fun s hs => (hrates s hs).1) (fun s hs => (hrates s hs).2.1)).1
      (fun s hs => by simpa only [hfixed s (interior_subset hs)] using (hrates s hs).2.2)
    have hlocal (s : ℝ) (hs : s ∈ Icc l r) :
        (planarFinger center (point s) (planarAngleNormal s)).2 +
          (planarFinger center (point (s + half)) (planarAngleNormal (s + half))).2 =
        (planarFinger center (point t) (planarAngleNormal s)).2 +
          (planarFinger center (q s) (-planarAngleNormal s)).2 := by
      simp only [q, hOpp s, hfixed s hs]
    refine Or.inr ⟨l, r, ht, hl, hr, Or.inl ?_⟩
    intro a ha b hb hab
    dsimp only
    rw [hlocal a ha, hlocal b hb]
    exact hmono ha hb hab

/-- If the opposite support moves along a circular arc whose center
belongs to the body, the fixed supporting point forces the moment to
be nondecreasing. No speed comparison is needed as a separate hypothesis. -/
theorem planar_coupleMoment_monotoneOn_of_opposite_circular_arc
    (body : Set (EuclideanSpace ℝ (Fin 2))) (center p c : Vector 2)
    (radius l r : ℝ)
    (hc : (EuclideanSpace.equiv (Fin 2) ℝ).symm c ∈ body)
    (hsupport : let e := (EuclideanSpace.equiv (Fin 2) ℝ).symm
      ∀ t ∈ Icc l r, IsInwardSupport body (e p) (e (planarAngleNormal t))) :
    MonotoneOn (fun t => (planarFinger center p (planarAngleNormal t)).2 +
      (planarFinger center (c + radius • planarAngleNormal t)
        (-planarAngleNormal t)).2) (Icc l r) := by
  have hprojection (t : ℝ) (ht : t ∈ Icc l r) :
      planarAngleNormal t ⬝ᵥ (p - c) ≤ 0 := by
    let e := (EuclideanSpace.equiv (Fin 2) ℝ).symm
    have he (x y : Vector 2) : inner ℝ (e x) (e y) = x ⬝ᵥ y := by
      simp [e, PiLp.inner_apply, dotProduct, mul_comm]
    have hs := (hsupport t ht).2.2 (e c) hc
    change 0 ≤ inner ℝ (e (planarAngleNormal t)) (e c - e p) at hs
    rw [inner_sub_right, he, he] at hs
    rw [dotProduct_sub]
    linarith
  have hmono := planar_coupleMoment_monotoneOn_of_fixed_points center p c l r hprojection
  -- The offset from the arc center is parallel to the force and adds no moment.
  have moment_eq (t : ℝ) :
      (planarFinger center (c + radius • planarAngleNormal t) (-planarAngleNormal t)).2 =
        (planarFinger center c (-planarAngleNormal t)).2 := by
    simp only [planarFinger, Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
    ring
  intro a ha b hb hab
  dsimp only
  rw [moment_eq, moment_eq]
  exact hmono ha hb hab

/-- Four admissible fingers for a varying-width support chart whose
excluded pairs have a fixed first point and a circular opposite arc
with center in the body and admissible endpoint pairs. -/
theorem exists_planar_formClosure_of_varying_width_with_circular_gaps
    (body : Set (EuclideanSpace ℝ (Fin 2))) (available : Set PlanarWrench)
    (center : Vector 2) (point : ℝ → Vector 2)
    (period half low high : ℝ) (hperiod : 0 < period)
    (hOpp : ∀ t, planarAngleNormal (t + half) = -planarAngleNormal t)
    (hunit : ∀ t, ‖(EuclideanSpace.equiv (Fin 2) ℝ).symm (planarAngleNormal t)‖ = 1)
    (hunique : ∀ a b, planarAngleNormal b = planarAngleNormal a → point b = point a)
    (hsupport : let e := (EuclideanSpace.equiv (Fin 2) ℝ).symm
      ∀ t, IsInwardSupport body (e (point t)) (e (planarAngleNormal t))) :
    let W := fun t => planarFinger center (point t) (planarAngleNormal t)
    let width := fun t => planarAngleNormal t ⬝ᵥ (point t - point (t + half))
    (∀ t, HasDerivAt width ((W t).2 + (W (t + half)).2) t) →
    Function.Periodic width period → width low < width high →
    (∀ t, (W t ∈ available ∧ W (t + half) ∈ available) ∨
      ∃ (l r radius : ℝ) (c : Vector 2), t ∈ Icc l r ∧
        (W l ∈ available ∧ W (l + half) ∈ available) ∧
        (W r ∈ available ∧ W (r + half) ∈ available) ∧
        (EuclideanSpace.equiv (Fin 2) ℝ).symm c ∈ body ∧
        (∀ s ∈ Icc l r, point s = point t ∧
          point (s + half) = c + radius • planarAngleNormal s)) →
    ∃ w : Fin 4 → PlanarWrench, (∀ i, w i ∈ available) ∧ IsFormClosure w := by
  dsimp only
  intro hd hper hval hcover
  apply exists_planar_formClosure_of_varying_width_with_monotone_gaps available center
    point planarAngleNormal period half low high hperiod hOpp hunit hunique hd hper hval
  intro t
  rcases hcover t with h | ⟨l, r, radius, c, ht, hl, hr, hc, hfixed⟩
  · exact Or.inl h
  · have hmono := planar_coupleMoment_monotoneOn_of_opposite_circular_arc
      body center (point t) c radius l r hc (fun s hs => by
        simpa only [(hfixed s hs).1] using hsupport s)
    have hlocal (s : ℝ) (hs : s ∈ Icc l r) :
        (planarFinger center (point s) (planarAngleNormal s)).2 +
          (planarFinger center (point (s + half)) (planarAngleNormal (s + half))).2 =
        (planarFinger center (point t) (planarAngleNormal s)).2 +
          (planarFinger center (c + radius • planarAngleNormal s) (-planarAngleNormal s)).2 := by
      simp only [hOpp s, (hfixed s hs).1, (hfixed s hs).2]
    refine Or.inr ⟨l, r, ht, hl, hr, Or.inl ?_⟩
    intro a ha b hb hab
    dsimp only
    rw [hlocal a ha, hlocal b hb]
    exact hmono ha hb hab

/-- One strict gap at the abscissa selected by the tangent comparison
suffices. The centers on that side need not all be blocked. -/
theorem exists_planar_negative_couple_of_one_offset_gap
    (width moment : ℝ → ℝ) (a : ℝ) (ha : 0 < a)
    (hd : ∀ θ ∈ Icc 0 a, HasDerivAt width (moment θ) θ)
    (upper lower : ℝ → ℝ) (x y slope : ℝ)
    (hsep : width 0 ≤ width a →
      0 ≤ upper x - lower y - slope * (x - y))
    (hgap : (upper x < lower x ∧ lower x ≤ lower y + slope * (x - y)) ∨
      (upper y < lower y ∧ upper x + slope * (y - x) ≤ upper y)) :
    ∃ θ ∈ Ioo 0 a, moment θ < 0 := by
  have hdrop : width a < width 0 := by
    by_contra! h
    have hproj := hsep h
    rcases hgap with ⟨hg, ht⟩ | ⟨hg, ht⟩ <;> linarith
  have hcont : ContinuousOn width (Icc 0 a) := fun θ hθ =>
    (hd θ hθ).continuousAt.continuousWithinAt
  have hdif : DifferentiableOn ℝ width (Ioo 0 a) := fun θ hθ =>
    (hd θ ⟨hθ.1.le, hθ.2.le⟩).differentiableAt.differentiableWithinAt
  obtain ⟨θ, hθ, hm⟩ := exists_deriv_eq_slope width ha hcont hdif
  rw [(hd θ ⟨hθ.1.le, hθ.2.le⟩).deriv] at hm
  refine ⟨θ, hθ, ?_⟩
  rw [hm, sub_zero]
  exact div_neg_of_neg_of_pos (sub_neg.mpr hdrop) ha

/-- The graph comparison and mean-value step of the same-side
opposite contact construction. A strict gap between the feasible
offset sides forces a strictly negative couple moment nearby. -/
theorem exists_planar_negative_couple_of_blocked_offset_graphs
    (width moment upper lower x y slope : ℝ → ℝ) (ε : ℝ) (hε : 0 < ε)
    (hd : ∀ θ ∈ Icc 0 ε, HasDerivAt width (moment θ) θ)
    (hblocked : ∀ θ ∈ Ioo 0 ε, upper (x θ) < lower (x θ) ∧ upper (y θ) < lower (y θ))
    (hsep : ∀ θ ∈ Ioo 0 ε, width 0 ≤ width θ →
      0 ≤ upper (x θ) - lower (y θ) - slope θ * (x θ - y θ))
    (htangent : ∀ θ ∈ Ioo 0 ε,
      lower (x θ) ≤ lower (y θ) + slope θ * (x θ - y θ) ∨
      upper (x θ) + slope θ * (y θ - x θ) ≤ upper (y θ)) :
    ∃ θ ∈ Ioo 0 ε, moment θ < 0 := by
  let a := ε / 2
  have ha : a ∈ Ioo 0 ε := ⟨by dsimp [a]; linarith, by dsimp [a]; linarith⟩
  have hgap := hblocked a ha
  have hselect :
      (upper (x a) < lower (x a) ∧ lower (x a) ≤ lower (y a) + slope a * (x a - y a)) ∨
      (upper (y a) < lower (y a) ∧ upper (x a) + slope a * (y a - x a) ≤ upper (y a)) :=
    (htangent a ha).imp (fun h => ⟨hgap.1, h⟩) (fun h => ⟨hgap.2, h⟩)
  obtain ⟨θ, hθ, hm⟩ := exists_planar_negative_couple_of_one_offset_gap
    width moment a ha.1 (fun θ hθ => hd θ ⟨hθ.1, hθ.2.trans ha.2.le⟩)
    upper lower (x a) (y a) (slope a) (hsep a ha) hselect
  exact ⟨θ, ⟨hθ.1, hθ.2.trans ha.2⟩, hm⟩

/-- A stationary squared distance to a boundary graph is minimal
throughout the patch if its explicit second derivative is nonnegative.
The expression at a horizontal tangency at signed vertical distance
`r` is `1 - r * curvature`. -/
theorem planar_graph_dist_sq_min_of_stationary_of_second_nonneg
    (f df ddf : ℝ → ℝ) (a b l r s : ℝ)
    (hs : s ∈ Icc l r)
    (h₁ : ∀ x ∈ Icc l r, HasDerivAt f (df x) x)
    (h₂ : ∀ x ∈ Icc l r, HasDerivAt df (ddf x) x)
    (hstationary : (s - a) + (f s - b) * df s = 0)
    (hconvex : ∀ x ∈ interior (Icc l r), 0 ≤ 1 + (df x) ^ 2 + (f x - b) * ddf x) :
    ∀ x ∈ Icc l r, (s - a) ^ 2 + (f s - b) ^ 2 ≤ (x - a) ^ 2 + (f x - b) ^ 2 := by
  let distance (x : ℝ) := (x - a) ^ 2 + (f x - b) ^ 2
  let rate (x : ℝ) := (x - a) + (f x - b) * df x
  have hdist (x : ℝ) (hx : x ∈ Icc l r) :
      HasDerivAt distance (2 * rate x) x := by
    apply (((hasDerivAt_id x).sub_const a).pow 2 |>.add (((h₁ x hx).sub_const b).pow 2)).congr_deriv
    simp [rate]
    ring
  have hrate (x : ℝ) (hx : x ∈ Icc l r) :
      HasDerivAt rate (1 + (df x) ^ 2 + (f x - b) * ddf x) x := by
    apply (((hasDerivAt_id x).sub_const a).add
      (((h₁ x hx).sub_const b).mul (h₂ x hx))).congr_deriv
    ring
  have hmono : MonotoneOn rate (Icc l r) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc l r)
      (fun x hx => (hrate x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hrate x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    intro x hx
    rw [(hrate x (interior_subset hx)).deriv]
    exact hconvex x hx
  have hzero : rate s = 0 := hstationary
  intro x hx
  change distance s ≤ distance x
  rcases lt_trichotomy x s with hxs | he | hsx
  · have hsubset : Icc x s ⊆ Icc l r := fun y hy =>
      ⟨hx.1.trans hy.1, hy.2.trans hs.2⟩
    have hanti : AntitoneOn distance (Icc x s) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc x s)
        (fun y hy => (hdist y (hsubset hy)).continuousAt.continuousWithinAt)
        (fun y hy => (hdist y (hsubset (interior_subset hy))).differentiableAt.differentiableWithinAt)
      intro y hy
      have hy' := interior_subset hy
      rw [(hdist y (hsubset hy')).deriv]
      linarith [hmono (hsubset hy') hs hy'.2]
    exact hanti ⟨le_rfl, hxs.le⟩ ⟨hxs.le, le_rfl⟩ hxs.le
  · rw [he]
  · have hsubset : Icc s x ⊆ Icc l r := fun y hy =>
      ⟨hs.1.trans hy.1, hy.2.trans hx.2⟩
    have hinc : MonotoneOn distance (Icc s x) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc s x)
        (fun y hy => (hdist y (hsubset hy)).continuousAt.continuousWithinAt)
        (fun y hy => (hdist y (hsubset (interior_subset hy))).differentiableAt.differentiableWithinAt)
      intro y hy
      have hy' := interior_subset hy
      rw [(hdist y (hsubset hy')).deriv]
      linarith [hmono hs (hsubset hy') hy'.1]
    exact hinc ⟨le_rfl, hsx.le⟩ ⟨hsx.le, le_rfl⟩ hsx.le

/-- The strict second-derivative inequality at tangency persists
uniformly for nearby graph parameters and center heights. -/
theorem planar_graph_dist_sq_second_pos_near
    (f df ddf : ℝ → ℝ) (s b : ℝ)
    (hf : ContinuousAt f s) (hdf : ContinuousAt df s) (hddf : ContinuousAt ddf s)
    (hpos : 0 < 1 + (df s) ^ 2 + (f s - b) * ddf s) :
    ∃ ε > (0 : ℝ), ∀ x z : ℝ, dist x s ≤ ε → dist z b ≤ ε →
      0 < 1 + (df x) ^ 2 + (f x - z) * ddf x := by
  let Q (y : ℝ × ℝ) := 1 + (df y.1) ^ 2 + (f y.1 - y.2) * ddf y.1
  have hQ : ContinuousAt Q (s, b) :=
    (continuousAt_const.add ((hdf.comp continuousAt_fst).pow 2)).add
      (((hf.comp continuousAt_fst).sub continuousAt_snd).mul (hddf.comp continuousAt_fst))
  have hnhds : {y : ℝ × ℝ | 0 < Q y} ∈ 𝓝 (s, b) :=
    hQ.preimage_mem_nhds (isOpen_Ioi.mem_nhds (show Q (s, b) ∈ Ioi 0 from hpos))
  obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  refine ⟨η / 2, by linarith, fun x z hx hz => ?_⟩
  apply hball (show (x, z) ∈ Metric.ball (s, b) η from ?_)
  change max (dist x s) (dist z b) < η
  exact max_lt (hx.trans_lt (by linarith)) (hz.trans_lt (by linarith))

/-- The horizontal coordinate of a signed normal offset of a graph.
The derivative at a horizontal tangency is one minus the signed
offset distance times the graph curvature. -/
theorem planar_graph_normal_offset_abscissa_hasDerivAt
    (slope : ℝ → ℝ) (s slopeRate offset : ℝ)
    (h : HasDerivAt slope slopeRate s) :
    HasDerivAt (fun x => x - offset * (slope x / Real.sqrt (1 + (slope x) ^ 2)))
      (1 - offset * (slopeRate / (Real.sqrt (1 + (slope s) ^ 2)) ^ 3)) s := by
  let u := slope s
  let S := Real.sqrt (1 + u ^ 2)
  have harg : 0 < 1 + u ^ 2 := by positivity
  have hS : 0 < S := Real.sqrt_pos.2 harg
  have hSsq : S ^ 2 = 1 + u ^ 2 := Real.sq_sqrt harg.le
  have hsqrt : HasDerivAt (fun x => Real.sqrt (1 + (slope x) ^ 2))
      ((2 * u * slopeRate) / (2 * S)) s := by
    have hd := (h.pow 2).const_add 1
    convert hd.sqrt harg.ne' using 1
    simp [u, S]
  apply ((hasDerivAt_id s).sub ((h.div hsqrt hS.ne').const_mul offset)).congr_deriv
  change 1 - offset * ((slopeRate * S - u * (2 * u * slopeRate / (2 * S))) / S ^ 2) =
    1 - offset * (slopeRate / S ^ 3)
  have he : (slopeRate * S - u * (2 * u * slopeRate / (2 * S))) / S ^ 2 =
      slopeRate / S ^ 3 := by
    field_simp [hS.ne']
    linear_combination slopeRate * hSsq
  rw [he]

/-- Near a nonfocal horizontal contact, the normal-offset curve has a
unique graph parameter at each sufficiently close horizontal coordinate. -/
theorem planar_graph_normal_offset_has_unique_abscissa_near
    (slope rate : ℝ → ℝ) (s offset : ℝ)
    (hslope : ContinuousAt slope s) (hrate : ContinuousAt rate s)
    (hderiv : ∀ᶠ x in 𝓝 s, HasDerivAt slope (rate x) x)
    (hflat : slope s = 0) (hpos : 0 < 1 - offset * rate s) :
    let X := fun x => x - offset * (slope x / Real.sqrt (1 + (slope x) ^ 2))
    ∃ e > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ a ∈ Ioo (s - δ) (s + δ),
      ∃! x, x ∈ Icc (s - e) (s + e) ∧ X x = a := by
  let X := fun x => x - offset * (slope x / Real.sqrt (1 + (slope x) ^ 2))
  let D := fun x => 1 - offset * (rate x / (Real.sqrt (1 + (slope x) ^ 2)) ^ 3)
  have hX (x : ℝ) (hx : HasDerivAt slope (rate x) x) : HasDerivAt X (D x) x :=
    planar_graph_normal_offset_abscissa_hasDerivAt slope x (rate x) offset hx
  have hS : ContinuousAt (fun x => Real.sqrt (1 + (slope x) ^ 2)) s :=
    Real.continuous_sqrt.continuousAt.comp (continuousAt_const.add (hslope.pow 2))
  have hD : ContinuousAt D s :=
    continuousAt_const.sub ((hrate.div (hS.pow 3) (by simp [hflat])).const_mul offset)
  have hDs : 0 < D s := by simpa [D, hflat] using hpos
  have hpositive : ∀ᶠ x in 𝓝 s, 0 < D x :=
    hD.preimage_mem_nhds (isOpen_Ioi.mem_nhds (show D s ∈ Ioi 0 from hDs))
  obtain ⟨η, hη, hnear⟩ := Metric.mem_nhds_iff.mp (hderiv.and hpositive)
  let e := η / 2
  have he : 0 < e := by dsimp [e]; linarith
  have hdata (x : ℝ) (hx : x ∈ Icc (s - e) (s + e)) :
      HasDerivAt X (D x) x ∧ 0 < D x := by
    have hball : x ∈ Metric.ball s η := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      dsimp [e] at hx
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    exact ⟨hX x (hnear hball).1, (hnear hball).2⟩
  have hcont : ContinuousOn X (Icc (s - e) (s + e)) :=
    fun x hx => (hdata x hx).1.continuousAt.continuousWithinAt
  have hmono : StrictMonoOn X (Icc (s - e) (s + e)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hcont
    intro x hx
    obtain ⟨hd, hp⟩ := hdata x (interior_subset hx)
    rwa [hd.deriv]
  have hs : s ∈ Icc (s - e) (s + e) := ⟨by linarith, by linarith⟩
  have hlr : s - e ≤ s + e := by linarith
  have hleft := hmono (left_mem_Icc.mpr hlr) hs (show s - e < s by linarith)
  have hright := hmono hs (right_mem_Icc.mpr hlr) (show s < s + e by linarith)
  have hcenter : X s = s := by simp [X, hflat]
  rw [hcenter] at hleft hright
  let δ := min (s - X (s - e)) (X (s + e) - s)
  refine ⟨e, he, δ, lt_min (sub_pos.mpr hleft) (sub_pos.mpr hright), ?_⟩
  intro a ha
  have ha' : a ∈ Icc (X (s - e)) (X (s + e)) := by
    have hl : δ ≤ s - X (s - e) := min_le_left _ _
    have hr : δ ≤ X (s + e) - s := min_le_right _ _
    exact ⟨by linarith [ha.1], by linarith [ha.2]⟩
  obtain ⟨x, hx, hxa⟩ := intermediate_value_Icc hlr hcont ha'
  exact ⟨x, ⟨hx, hxa⟩, fun y hy => hmono.injOn hy.1 hx (hy.2.trans hxa.symm)⟩

/-- The signed normal offset lies exactly one offset length from its
foot and makes the squared distance stationary along the graph. -/
theorem planar_graph_normal_offset_stationary_at_radius
    (x height slope offset : ℝ) :
    let a := x - offset * (slope / Real.sqrt (1 + slope ^ 2))
    let b := height + offset / Real.sqrt (1 + slope ^ 2)
    (x - a) + (height - b) * slope = 0 ∧
      (x - a) ^ 2 + (height - b) ^ 2 = offset ^ 2 := by
  let S := Real.sqrt (1 + slope ^ 2)
  have harg : 0 < 1 + slope ^ 2 := by positivity
  have hS : S ≠ 0 := (Real.sqrt_pos.2 harg).ne'
  have hSq : S ^ 2 = 1 + slope ^ 2 := Real.sq_sqrt harg.le
  change x - (x - offset * (slope / S)) + (height - (height + offset / S)) * slope = 0 ∧
    (x - (x - offset * (slope / S))) ^ 2 +
      (height - (height + offset / S)) ^ 2 = offset ^ 2
  constructor
  · ring
  · have hx : x - (x - offset * (slope / S)) = offset * slope / S := by ring
    have hy : height - (height + offset / S) = -offset / S := by ring
    rw [hx, hy, div_pow, div_pow, ← add_div, hSq]
    field_simp
    ring

/-- The local radial bound at a normal-offset center, and after a
vertical move away from the boundary graph. -/
theorem planar_graph_radius_bound_of_normal_offset
    (f df ddf : ℝ → ℝ) (l r s offset c : ℝ)
    (hs : s ∈ Icc l r)
    (h₁ : ∀ x ∈ Icc l r, HasDerivAt f (df x) x)
    (h₂ : ∀ x ∈ Icc l r, HasDerivAt df (ddf x) x) :
    let a := s - offset * (df s / Real.sqrt (1 + (df s) ^ 2))
    let b := f s + offset / Real.sqrt (1 + (df s) ^ 2)
    (∀ x ∈ interior (Icc l r), 0 ≤ 1 + (df x) ^ 2 + (f x - b) * ddf x) →
    (∀ x ∈ Icc l r, (f x ≤ b ∧ b ≤ c) ∨ (c ≤ b ∧ b ≤ f x)) →
    ∀ x ∈ Icc l r, offset ^ 2 ≤ (x - a) ^ 2 + (f x - c) ^ 2 := by
  intro a b hconvex hside
  obtain ⟨hstationary, hradius⟩ :=
    planar_graph_normal_offset_stationary_at_radius s (f s) (df s) offset
  intro x hx
  calc
    offset ^ 2 = (s - a) ^ 2 + (f s - b) ^ 2 := hradius.symm
    _ ≤ (x - a) ^ 2 + (f x - b) ^ 2 :=
      planar_graph_dist_sq_min_of_stationary_of_second_nonneg
        f df ddf a b l r s hs h₁ h₂ hstationary hconvex x hx
    _ ≤ (x - a) ^ 2 + (f x - c) ^ 2 := by
      rcases hside x hx with ⟨hxb, hbc⟩ | ⟨hcb, hbx⟩
      · nlinarith [mul_nonneg (sub_nonneg.mpr hbc) (sub_nonneg.mpr hxb), sq_nonneg (c - b)]
      · nlinarith [mul_nonneg (sub_nonneg.mpr hcb) (sub_nonneg.mpr hbx), sq_nonneg (c - b)]

private theorem planar_dist_sq_cartesian (a b x y : ℝ) :
    let e := (EuclideanSpace.equiv (Fin 2) ℝ).symm
    dist (e ![a, b]) (e ![x, y]) ^ 2 = (x - a) ^ 2 + (y - b) ^ 2 := by
  dsimp only
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  change dist a x ^ 2 + dist b y ^ 2 = _
  simp only [Real.dist_eq, sq_abs]
  ring

/-- A vertical overlap produces a shared center satisfying the local
radius bounds on both graph patches. The upper offset center itself
serves as the candidate. -/
theorem planar_dist_frontier_patch_of_offset_overlap
    (patch : Set (EuclideanSpace ℝ (Fin 2)))
    (top bottom : ℝ → ℝ) (a upper lower radius : ℝ)
    (topL topR bottomL bottomR : ℝ)
    (hr : 0 ≤ radius) (hoverlap : lower ≤ upper)
    (htop : ∀ x ∈ Icc topL topR,
      radius ^ 2 ≤ (x - a) ^ 2 + (top x - upper) ^ 2)
    (hbottom : ∀ x ∈ Icc bottomL bottomR,
      radius ^ 2 ≤ (x - a) ^ 2 + (bottom x - lower) ^ 2)
    (hheight : ∀ x ∈ Icc bottomL bottomR, bottom x ≤ lower) :
    let e := (EuclideanSpace.equiv (Fin 2) ℝ).symm
    (∀ p ∈ patch, (∃ x ∈ Icc topL topR, p = e ![x, top x]) ∨
      (∃ x ∈ Icc bottomL bottomR, p = e ![x, bottom x])) →
    ∀ p ∈ patch, radius ≤ dist (e ![a, upper]) p := by
  intro e hpatch p hp
  rcases hpatch p hp with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
  · apply (sq_le_sq₀ hr dist_nonneg).mp
    rw [show dist (e ![a, upper]) (e ![x, top x]) ^ 2 = _ from
      planar_dist_sq_cartesian a upper x (top x)]
    exact htop x hx
  · apply (sq_le_sq₀ hr dist_nonneg).mp
    rw [show dist (e ![a, upper]) (e ![x, bottom x]) ^ 2 = _ from
      planar_dist_sq_cartesian a upper x (bottom x)]
    have hshift : (x - a) ^ 2 + (bottom x - lower) ^ 2 ≤
        (x - a) ^ 2 + (bottom x - upper) ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hoverlap) (sub_nonneg.mpr (hheight x hx)),
        sq_nonneg (upper - lower)]
    exact (hbottom x hx).trans hshift

/-- A radius-maximal disk forbids strict overlap of the nearby offset
graphs. Between strictly separated offset heights, every point of both
boundary patches would be strictly farther than the radius. -/
theorem planar_offset_graph_no_strict_overlap_near_maximal_disk
    (body patch : Set (EuclideanSpace ℝ (Fin 2)))
    (hbody : IsCompact body) (hpatch : IsOpen patch)
    {center : EuclideanSpace ℝ (Fin 2)} {radius : ℝ}
    (hc : center ∈ interior body) (hr : 0 ≤ radius)
    (hne : (frontier body).Nonempty)
    (hmax : ∀ z ∈ body, Metric.infDist z (frontier body) ≤ radius)
    (hdist : ∀ p ∈ frontier body, radius ≤ dist center p)
    (hcontact : ∀ p ∈ frontier body, dist center p = radius → p ∈ patch)
    (top bottom : ℝ → ℝ) (topL topR bottomL bottomR : ℝ) :
    let e := (EuclideanSpace.equiv (Fin 2) ℝ).symm
    (∀ p ∈ frontier body ∩ patch,
      (∃ x ∈ Icc topL topR, p = e ![x, top x]) ∨
      (∃ x ∈ Icc bottomL bottomR, p = e ![x, bottom x])) →
    ∃ ε > (0 : ℝ), ∀ a upper lower : ℝ,
      e ![a, (upper + lower) / 2] ∈ Metric.ball center ε →
      (∀ x ∈ Icc topL topR, upper ≤ top x ∧
        radius ^ 2 ≤ (x - a) ^ 2 + (top x - upper) ^ 2) →
      (∀ x ∈ Icc bottomL bottomR, bottom x ≤ lower ∧
        radius ^ 2 ≤ (x - a) ^ 2 + (bottom x - lower) ^ 2) →
      upper ≤ lower := by
  intro e hgraphs
  obtain ⟨ε, hε, hnear⟩ := exists_frontier_point_le_radius_near_maximal_center
    body patch hbody hpatch hc hne hmax hdist hcontact
  refine ⟨ε, hε, fun a upper lower hab htop hbottom => ?_⟩
  by_contra! hlt
  let mid := (upper + lower) / 2
  obtain ⟨p, hp, hclose⟩ := hnear (e ![a, mid]) hab
  have hsq := (sq_le_sq₀ dist_nonneg hr).mpr hclose
  rcases hgraphs p hp with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
  · have he : dist (e ![a, mid]) (e ![x, top x]) ^ 2 =
        (x - a) ^ 2 + (top x - mid) ^ 2 := planar_dist_sq_cartesian a mid x (top x)
    rw [he] at hsq
    obtain ⟨hheight, hbound⟩ := htop x hx
    have hstep : 0 < upper - mid := by dsimp [mid]; linarith
    nlinarith [sq_pos_of_ne_zero hstep.ne',
      mul_nonneg hstep.le (sub_nonneg.mpr hheight)]
  · have he : dist (e ![a, mid]) (e ![x, bottom x]) ^ 2 =
        (x - a) ^ 2 + (bottom x - mid) ^ 2 := planar_dist_sq_cartesian a mid x (bottom x)
    rw [he] at hsq
    obtain ⟨hheight, hbound⟩ := hbottom x hx
    have hstep : 0 < mid - lower := by dsimp [mid]; linarith
    nlinarith [sq_pos_of_ne_zero hstep.ne',
      mul_nonneg hstep.le (sub_nonneg.mpr hheight)]

/-- Moving the center strictly toward a tangent contact at fixed
horizontal coordinate puts that contact inside the disk. -/
theorem planar_ball_contains_contact_of_vertical_move_toward
    (a b c x y radius : ℝ) (hr : 0 < radius)
    (htangent : (x - a) ^ 2 + (y - b) ^ 2 = radius ^ 2)
    (hside : (y ≤ c ∧ c < b) ∨ (b < c ∧ c ≤ y)) :
    let e := (EuclideanSpace.equiv (Fin 2) ℝ).symm
    e ![x, y] ∈ Metric.ball (e ![a, c]) radius := by
  intro e
  change dist (e ![x, y]) (e ![a, c]) < radius
  rw [dist_comm]
  apply (sq_lt_sq₀ dist_nonneg hr.le).mp
  rw [show dist (e ![a, c]) (e ![x, y]) ^ 2 = _ from planar_dist_sq_cartesian a c x y]
  rcases hside with ⟨hyc, hcb⟩ | ⟨hbc, hcy⟩
  · nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hcb.ne),
      mul_nonneg (sub_nonneg.mpr hcb.le) (sub_nonneg.mpr hyc)]
  · nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hbc.ne'),
      mul_nonneg (sub_nonneg.mpr hbc.le) (sub_nonneg.mpr hcy)]

/-- The same-side construction yields a negative couple moment
arbitrarily close to a blocked center. The local bound is checked on
the two graph patches; compactness handles the rest of the frontier. -/
theorem exists_planar_negative_couple_near_blocked_disk
    (body patch : Set (EuclideanSpace ℝ (Fin 2)))
    (hbody : IsCompact body) (hpatch : IsOpen patch)
    {center : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    (hc : center ∈ interior body) (hr : 0 < r)
    (hdist : ∀ p ∈ frontier body, r ≤ dist center p)
    (hcontact : ∀ p ∈ frontier body, dist center p = r → p ∈ patch)
    (width moment upper lower x y slope : ℝ → ℝ)
    (candidate : ℝ → EuclideanSpace ℝ (Fin 2))
    (stopRadius : ℝ) (hstop : 0 < stopRadius)
    (hblocked : ∀ a > 0, candidate a ∈ Metric.ball center stopRadius →
      ¬ Metric.ball (candidate a) r ⊆ interior body)
    (hlocal : ∀ a > 0, lower a ≤ upper a →
      ∀ p ∈ frontier body ∩ patch, r ≤ dist (candidate a) p)
    (hx : ContinuousAt (candidate ∘ x) 0) (hy : ContinuousAt (candidate ∘ y) 0)
    (hx₀ : candidate (x 0) = center) (hy₀ : candidate (y 0) = center)
    (ε : ℝ) (hε : 0 < ε)
    (hside : ∀ θ ∈ Ioo 0 ε, 0 < x θ ∧ 0 < y θ)
    (hd : ∀ θ ∈ Icc 0 ε, HasDerivAt width (moment θ) θ)
    (hsep : ∀ θ ∈ Ioo 0 ε, width 0 ≤ width θ →
      0 ≤ upper (x θ) - lower (y θ) - slope θ * (x θ - y θ))
    (htangent : ∀ θ ∈ Ioo 0 ε,
      lower (x θ) ≤ lower (y θ) + slope θ * (x θ - y θ) ∨
      upper (x θ) + slope θ * (y θ - x θ) ≤ upper (y θ)) :
    ∃ θ ∈ Ioo 0 ε, moment θ < 0 := by
  obtain ⟨radius, hradius, hfeasible⟩ :=
    exists_ball_feasible_near_of_contact_patch body patch hbody hpatch hc hr hdist hcontact
  let δ := min radius stopRadius
  have hδ : 0 < δ := lt_min hradius hstop
  have hgap (a : ℝ) (ha : 0 < a) (hnear : candidate a ∈ Metric.ball center δ) :
      upper a < lower a := by
    by_contra! hoverlap
    exact hblocked a ha (Metric.ball_subset_ball (min_le_right _ _) hnear)
      (hfeasible (candidate a) (Metric.ball_subset_ball (min_le_left _ _) hnear)
        (hlocal a ha hoverlap))
  have hxnear : ∀ᶠ θ in 𝓝 (0 : ℝ), candidate (x θ) ∈ Metric.ball center δ := by
    apply hx.preimage_mem_nhds
    rw [Function.comp_apply, hx₀]
    exact Metric.ball_mem_nhds _ hδ
  have hynear : ∀ᶠ θ in 𝓝 (0 : ℝ), candidate (y θ) ∈ Metric.ball center δ := by
    apply hy.preimage_mem_nhds
    rw [Function.comp_apply, hy₀]
    exact Metric.ball_mem_nhds _ hδ
  obtain ⟨η, hη, hnear⟩ := Metric.mem_nhds_iff.mp (hxnear.and hynear)
  let e := min ε η
  have he : 0 < e := lt_min hε hη
  have heε : e ≤ ε := min_le_left _ _
  have heη : e ≤ η := min_le_right _ _
  have hsub : Ioo 0 e ⊆ Ioo 0 ε := fun θ hθ => ⟨hθ.1, hθ.2.trans_le heε⟩
  obtain ⟨θ, hθ, hm⟩ := exists_planar_negative_couple_of_blocked_offset_graphs
    width moment upper lower x y slope e he
    (fun θ hθ => hd θ ⟨hθ.1, hθ.2.trans heε⟩)
    (fun θ hθ => by
      have hθnear : θ ∈ Metric.ball (0 : ℝ) η := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hθ.1]
        exact hθ.2.trans_le heη
      have hpair := hnear hθnear
      exact ⟨hgap _ (hside θ (hsub hθ)).1 hpair.1, hgap _ (hside θ (hsub hθ)).2 hpair.2⟩)
    (fun θ hθ => hsep θ (hsub hθ)) (fun θ hθ => htangent θ (hsub hθ))
  exact ⟨θ, hsub hθ, hm⟩

/-- In a chart where maximum radius rules out strict overlap, the
component of equal offset heights is an interval. If both chart ends
have strict gaps, the component has gaps arbitrarily close outside
its two endpoints. -/
theorem exists_planar_offset_contact_interval_with_gaps
    (upper lower : ℝ → ℝ) (hupper : Continuous upper) (hlower : Continuous lower)
    (a t₀ b : ℝ) (ha : a < t₀) (hb : t₀ < b)
    (horder : ∀ t ∈ Icc a b, upper t ≤ lower t)
    (hzero : upper t₀ = lower t₀) (haGap : upper a < lower a) (hbGap : upper b < lower b) :
    ∃ left right : ℝ, a < left ∧ left ≤ t₀ ∧ t₀ ≤ right ∧ right < b ∧
      (∀ t ∈ Icc left right, upper t = lower t) ∧
      ∀ δ > (0 : ℝ),
        (∃ x ∈ Ioo a left, left - δ < x ∧ upper x < lower x) ∧
        (∃ y ∈ Ioo right b, y < right + δ ∧ upper y < lower y) := by
  let f (t : ℝ) := max 0 (lower t - upper t)
  have hf : Continuous f := continuous_const.max (hlower.sub hupper)
  have hmin (t : ℝ) : 0 ≤ f t := le_max_left _ _
  have hstrict (t : ℝ) (ht : upper t < lower t) : 0 < f t :=
    (sub_pos.mpr ht).trans_le (le_max_right _ _)
  obtain ⟨left, right, hleft, hLt, htR, hright, hflat, hleast, hgreatest⟩ :=
    exists_maximal_contact_interval f hf 0 a t₀ b ha hb
      (by simp [f, hzero]) (hstrict a haGap).ne' (hstrict b hbGap).ne'
  refine ⟨left, right, hleft, hLt, htR, hright, ?_, ?_⟩
  · intro t ht
    have hnonneg := horder t ⟨hleft.le.trans ht.1, ht.2.trans hright.le⟩
    have hle : lower t - upper t ≤ 0 :=
      (le_max_right 0 (lower t - upper t)).trans_eq (hflat t ht)
    linarith
  · intro δ hδ
    let e := min δ (min (left - a) (b - right))
    have he : 0 < e := lt_min hδ (lt_min (sub_pos.mpr hleft) (sub_pos.mpr hright))
    have heδ : e ≤ δ := min_le_left _ _
    have heal : e ≤ left - a := (min_le_right _ _).trans (min_le_left _ _)
    have herb : e ≤ b - right := (min_le_right _ _).trans (min_le_right _ _)
    obtain ⟨⟨x, hx₁, hx₂, hxgap⟩, ⟨y, hy₁, hy₂, hygap⟩⟩ :=
      escape_of_maximal_minimum_interval f 0 left right hmin hflat hleast hgreatest e he
    have gap (z : ℝ) (hz : 0 < f z) : upper z < lower z := by
      have h : 0 < lower z - upper z := by simpa [f] using hz
      exact sub_pos.mp h
    exact ⟨⟨x, ⟨by linarith, hx₂⟩, by linarith, gap x hxgap⟩,
      ⟨y, ⟨hy₁, by linarith⟩, by linarith, gap y hygap⟩⟩

/-- Gaps accumulating at an endpoint give a negative couple when the
abscissa selected by the tangent comparison moves into that side.
Continuity transfers an abscissa gap to a small pairing parameter. -/
theorem exists_planar_negative_couple_of_accumulating_offset_gaps
    (width moment upper lower x y slope selected : ℝ → ℝ)
    (ε : ℝ) (hcontinuous : ContinuousOn selected (Icc 0 ε))
    (hmove : ∃ t ∈ Ioo 0 ε, selected 0 < selected t)
    (hgaps : ∀ δ > (0 : ℝ), ∃ a ∈ Ioo (selected 0) (selected 0 + δ), upper a < lower a)
    (hd : ∀ t ∈ Icc 0 ε, HasDerivAt width (moment t) t)
    (hsep : ∀ t ∈ Ioo 0 ε, width 0 ≤ width t →
      0 ≤ upper (x t) - lower (y t) - slope t * (x t - y t))
    (hselect : ∀ t ∈ Ioo 0 ε,
      (selected t = x t ∧ lower (x t) ≤ lower (y t) + slope t * (x t - y t)) ∨
      (selected t = y t ∧ upper (x t) + slope t * (y t - x t) ≤ upper (y t))) :
    ∃ t ∈ Ioo 0 ε, moment t < 0 := by
  obtain ⟨t, ht, hforward⟩ := hmove
  obtain ⟨a, ha, hgap⟩ := hgaps (selected t - selected 0) (sub_pos.mpr hforward)
  have ha' : a ∈ Icc (selected 0) (selected t) :=
    ⟨ha.1.le, by linarith [ha.2]⟩
  have hcont : ContinuousOn selected (Icc 0 t) :=
    hcontinuous.mono (fun q hq => ⟨hq.1, hq.2.trans ht.2.le⟩)
  obtain ⟨b, hb, hba⟩ :=
    intermediate_value_Icc ht.1.le hcont ha'
  have hb' : b ∈ Ioo 0 ε := by
    refine ⟨?_, hb.2.trans_lt ht.2⟩
    refine lt_of_le_of_ne hb.1 fun he => ?_
    exact ha.1.ne (by simpa only [← he] using hba)
  rw [← hba] at hgap
  have hgap' :
      (upper (x b) < lower (x b) ∧ lower (x b) ≤ lower (y b) + slope b * (x b - y b)) ∨
      (upper (y b) < lower (y b) ∧ upper (x b) + slope b * (y b - x b) ≤ upper (y b)) := by
    rcases hselect b hb' with ⟨he, htangent⟩ | ⟨he, htangent⟩
    · exact Or.inl ⟨he ▸ hgap, htangent⟩
    · exact Or.inr ⟨he ▸ hgap, htangent⟩
  obtain ⟨c, hc, hm⟩ := exists_planar_negative_couple_of_one_offset_gap
    width moment b hb'.1 (fun q hq => hd q ⟨hq.1, hq.2.trans hb'.2.le⟩)
    upper lower (x b) (y b) (slope b) (hsep b hb') hgap'
  exact ⟨c, ⟨hc.1, hc.2.trans hb'.2⟩, hm⟩

/-- Two disks with the same antipodal contact direction yield two
crossed couples. Their moments are opposite and independent of radius. -/
theorem planar_crossed_antipodal_couple_moments
    (origin c d n : Vector 2) (r : ℝ) :
    (planarFinger origin (c - r • n) n).2 +
        (planarFinger origin (d + r • n) (-n)).2 =
      (c 0 - d 0) * n 1 - (c 1 - d 1) * n 0 ∧
    (planarFinger origin (d - r • n) n).2 +
        (planarFinger origin (c + r • n) (-n)).2 =
      -((c 0 - d 0) * n 1 - (c 1 - d 1) * n 0) := by
  constructor <;>
    simp only [planarFinger, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
      Pi.neg_apply, smul_eq_mul] <;> ring

/-- Antipodal tangency bounds the normal component of a chord between
two centers whose second ball contains neither contact in its interior. -/
theorem planar_antipodal_center_chord_bound
    (dx dy nx ny r : ℝ) (hr : 0 < r) (hn : nx ^ 2 + ny ^ 2 = 1)
    (hplus : r ^ 2 ≤ (dx - r * nx) ^ 2 + (dy - r * ny) ^ 2)
    (hminus : r ^ 2 ≤ (dx + r * nx) ^ 2 + (dy + r * ny) ^ 2) :
    |dx * nx + dy * ny| ≤ (dx ^ 2 + dy ^ 2) / (2 * r) := by
  have hs := congrArg (fun x : ℝ => r ^ 2 * x) hn
  have hr₂ : 0 < 2 * r := by positivity
  apply (le_div_iff₀ hr₂).2
  rcases abs_cases (dx * nx + dy * ny) with ⟨h, _⟩ | ⟨h, _⟩
  · rw [h]
    nlinarith [hs]
  · rw [h]
    nlinarith [hs]

/-- A nonzero center chord shorter than the diameter cannot be
parallel to the common antipodal direction. -/
theorem planar_antipodal_center_chord_cross_ne
    (dx dy nx ny r : ℝ) (hr : 0 < r) (hn : nx ^ 2 + ny ^ 2 = 1)
    (hchord : |dx * nx + dy * ny| ≤ (dx ^ 2 + dy ^ 2) / (2 * r))
    (hlen : 0 < dx ^ 2 + dy ^ 2) (hsmall : dx ^ 2 + dy ^ 2 < (2 * r) ^ 2) :
    dx * ny - dy * nx ≠ 0 := by
  intro hcross
  have hsum : (dx * nx + dy * ny) ^ 2 = dx ^ 2 + dy ^ 2 := by
    calc
      _ = (dx * nx + dy * ny) ^ 2 + (dx * ny - dy * nx) ^ 2 := by simp [hcross]
      _ = (dx ^ 2 + dy ^ 2) * (nx ^ 2 + ny ^ 2) := by ring
      _ = _ := by rw [hn, mul_one]
  let d := |dx * nx + dy * ny|
  have hs : d ^ 2 = dx ^ 2 + dy ^ 2 := (sq_abs _).trans hsum
  have hd₀ : 0 ≤ d := abs_nonneg _
  have hd : 0 < d := by
    by_contra! h
    have he := le_antisymm h hd₀
    apply hlen.ne'
    simpa only [he, pow_two, mul_zero] using hs.symm
  have hr₂ : 0 < 2 * r := by positivity
  have hle : d * (2 * r) ≤ d * d := by
    have hm := (le_div_iff₀ hr₂).mp hchord
    change d * (2 * r) ≤ dx ^ 2 + dy ^ 2 at hm
    rw [← hs, pow_two] at hm
    exact hm
  have hdiam : 2 * r ≤ d := le_of_mul_le_mul_left hle hd
  exact hsmall.not_ge (hs ▸ (sq_le_sq₀ hr₂.le hd.le).mpr hdiam)

/-- At a strict reversal of a continuous angle chart, an interval of
angles is attained on both sides. The reversal may have a flat plateau. -/
theorem planar_angle_repetition_of_turn
    (angle : ℝ → ℝ) (left a b right : ℝ)
    (hla : left < a) (hab : a ≤ b) (hbr : b < right)
    (hc : ContinuousOn angle (Icc left right))
    (hpeak : angle a = angle b) :
    ∀ α ∈ Ioo (max (angle left) (angle right)) (angle a),
      ∃ s ∈ Ioo left a, ∃ t ∈ Ioo b right, angle s = α ∧ angle t = α := by
  intro α hα
  have hleft : angle left < α := (le_max_left _ _).trans_lt hα.1
  have hright : angle right < α := (le_max_right _ _).trans_lt hα.1
  have htop : α < angle b := hα.2.trans_eq hpeak
  have hl : ContinuousOn angle (Icc left a) := hc.mono fun _ hs =>
    ⟨hs.1, hs.2.trans (hab.trans hbr.le)⟩
  have hr : ContinuousOn angle (Icc b right) := hc.mono fun _ ht =>
    ⟨(hla.le.trans hab).trans ht.1, ht.2⟩
  obtain ⟨s, hs, hsa⟩ := intermediate_value_Icc hla.le hl ⟨hleft.le, hα.2.le⟩
  obtain ⟨t, ht, hta⟩ := intermediate_value_Icc' hbr.le hr ⟨hright.le, htop.le⟩
  exact ⟨s, ⟨lt_of_le_of_ne hs.1 (fun he => hleft.ne (by simpa only [← he] using hsa)),
      lt_of_le_of_ne hs.2 (fun he => hα.2.ne (by simpa only [he] using hsa.symm))⟩,
    t, ⟨lt_of_le_of_ne ht.1 (fun he => htop.ne (by simpa only [← he] using hta.symm)),
      lt_of_le_of_ne ht.2 (fun he => hright.ne (by simpa only [he] using hta))⟩, hsa, hta⟩

/-- A repeated antipodal direction provides either moment sign. Hence
one nonzero couple in any independent direction completes four-finger
closure. This includes an antipodal straight band ending at such a pair. -/
theorem exists_planar_formClosure_of_repeated_antipodal_and_couple
    (available : Set PlanarWrench) (origin c d u v : Vector 2) (r mv nv : ℝ)
    (hspan : ∀ f : Vector 2, ∃ a b : ℝ, a • u + b • v = f)
    (hu : (c 0 - d 0) * u 1 - (c 1 - d 1) * u 0 ≠ 0)
    (hv : mv + nv ≠ 0)
    (hc : planarFinger origin (c - r • u) u ∈ available ∧
      planarFinger origin (c + r • u) (-u) ∈ available)
    (hd : planarFinger origin (d - r • u) u ∈ available ∧
      planarFinger origin (d + r • u) (-u) ∈ available)
    (hmv : (v, mv) ∈ available) (hnv : (-v, nv) ∈ available) :
    ∃ w : Fin 4 → PlanarWrench, (∀ i, w i ∈ available) ∧ IsFormClosure w := by
  let a := (planarFinger origin (c - r • u) u).2
  let b := (planarFinger origin (d + r • u) (-u)).2
  let c' := (planarFinger origin (d - r • u) u).2
  let d' := (planarFinger origin (c + r • u) (-u)).2
  obtain ⟨h₁, h₂⟩ := planar_crossed_antipodal_couple_moments origin c d u r
  have hop : c' + d' = -(a + b) := h₂.trans (congrArg Neg.neg h₁).symm
  have hab : a + b ≠ 0 := fun h => hu (h₁.symm.trans h)
  have assemble (p q : ℝ) (hp : (u, p) ∈ available) (hq : (-u, q) ∈ available)
      (h : (p + q) * (mv + nv) < 0) :
      ∃ w : Fin 4 → PlanarWrench, (∀ i, w i ∈ available) ∧ IsFormClosure w := by
    rcases lt_or_gt_of_ne hv with hv' | hv'
    · have hpos : 0 < p + q := by
        by_contra! hnonpos
        exact h.not_ge (mul_nonneg_of_nonpos_of_nonpos hnonpos hv'.le)
      refine ⟨![(u, p), (-u, q), (v, mv), (-v, nv)], ?_,
        planar_formClosure_of_two_couples u v p q mv nv hspan hpos hv'⟩
      intro i
      fin_cases i
      · exact hp
      · exact hq
      · exact hmv
      · exact hnv
    · have hneg : p + q < 0 := by
        by_contra! hnonneg
        exact h.not_ge (mul_nonneg hnonneg hv'.le)
      have hswap (f : Vector 2) : ∃ a b : ℝ, a • v + b • u = f := by
        obtain ⟨a, b, he⟩ := hspan f
        exact ⟨b, a, (add_comm _ _).trans he⟩
      refine ⟨![(v, mv), (-v, nv), (u, p), (-u, q)], ?_,
        planar_formClosure_of_two_couples v u mv nv p q hswap hv' hneg⟩
      intro i
      fin_cases i
      · exact hmv
      · exact hnv
      · exact hp
      · exact hq
  rcases lt_or_gt_of_ne (mul_ne_zero hab hv) with h | h
  · exact assemble a b hc.1 hd.2 h
  · apply assemble c' d' hd.1 hc.2
    rw [hop, neg_mul]
    exact neg_neg_of_pos h

/-- Repeated antipodal directions at two independent axes give a
four-finger closure by choosing the two crossed couples with opposite signs. -/
theorem exists_planar_formClosure_of_two_repeated_antipodal_directions
    (available : Set PlanarWrench) (origin : Vector 2)
    (c d p q u v : Vector 2) (r : ℝ)
    (hforce : ∀ f : Vector 2, ∃ a b : ℝ, a • u + b • v = f)
    (hu : (c 0 - d 0) * u 1 - (c 1 - d 1) * u 0 ≠ 0)
    (hv : (p 0 - q 0) * v 1 - (p 1 - q 1) * v 0 ≠ 0)
    (havailable : ∀ a ∈ ({c, d} : Set (Vector 2)),
      planarFinger origin (a - r • u) u ∈ available ∧
      planarFinger origin (a + r • u) (-u) ∈ available)
    (havailable' : ∀ a ∈ ({p, q} : Set (Vector 2)),
      planarFinger origin (a - r • v) v ∈ available ∧
      planarFinger origin (a + r • v) (-v) ∈ available) :
    ∃ w : Fin 4 → PlanarWrench, (∀ i, w i ∈ available) ∧ IsFormClosure w := by
  have hp := havailable' p (by simp)
  have hq := havailable' q (by simp)
  obtain ⟨hvp, _⟩ := planar_crossed_antipodal_couple_moments origin p q v r
  exact exists_planar_formClosure_of_repeated_antipodal_and_couple available origin c d u v r
    _ _ hforce hu (fun h => hv (hvp.symm.trans h))
    (havailable c (by simp)) (havailable d (by simp)) hp.1 hq.2

/-- On an oriented boundary chart, positive velocity projected onto a
fixed tangent gives strictly positive forward displacement. -/
theorem planar_forward_displacement_of_positive_tangent_rate
    (point velocity : ℝ → Vector 2) (n : Vector 2) (a b : ℝ) (hab : a < b)
    (hp : ContinuousOn point (Icc a b))
    (hvel : ∀ t ∈ Ioo a b, HasDerivAt point (velocity t) t)
    (hpos : ∀ t ∈ Ioo a b, 0 < -(velocity t 0) * n 1 + velocity t 1 * n 0) :
    0 < -(point b 0 - point a 0) * n 1 + (point b 1 - point a 1) * n 0 := by
  let projection (t : ℝ) := -(point t 0) * n 1 + point t 1 * n 0
  have hcont (i : Fin 2) : ContinuousOn (fun t => point t i) (Icc a b) :=
    (continuous_apply i).comp_continuousOn hp
  have hc : ContinuousOn projection (Icc a b) :=
    (((hcont 0).neg.mul continuousOn_const).add ((hcont 1).mul continuousOn_const))
  have hd (t : ℝ) (ht : t ∈ Ioo a b) :
      HasDerivAt projection (-(velocity t 0) * n 1 + velocity t 1 * n 0) t := by
    have h := hasDerivAt_pi.mp (hvel t ht)
    exact (((h 0).neg.mul_const (n 1)).add ((h 1).mul_const (n 0)))
  have hmono : StrictMonoOn projection (Icc a b) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc a b) hc
    intro t ht
    rw [interior_Icc] at ht
    rw [(hd t ht).deriv]
    exact hpos t ht
  have hforward := hmono (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab
  dsimp [projection] at hforward
  linarith

/-- Replacing the outer-normal-side contact gives the tangential
displacement as couple moment. Replacing the opposite-side contact
gives its negative. The unchanged contacts are antipodal on each disk. -/
theorem exists_planar_formClosure_of_two_outside_cross_pairs
    (available : Set PlanarWrench) (origin c d u v top bottom : Vector 2) (r : ℝ)
    (hspan : ∀ f : Vector 2, ∃ a b : ℝ, a • u + b • v = f)
    (htop : 0 < -(top 0 - (c + r • u) 0) * u 1 +
      (top 1 - (c + r • u) 1) * u 0)
    (hbottom : 0 < -(bottom 0 - (d - r • v) 0) * v 1 +
      (bottom 1 - (d - r • v) 1) * v 0)
    (hc : planarFinger origin (c - r • u) u ∈ available)
    (ht : planarFinger origin top (-u) ∈ available)
    (hb : planarFinger origin bottom v ∈ available)
    (hd : planarFinger origin (d + r • v) (-v) ∈ available) :
    ∃ w : Fin 4 → PlanarWrench, (∀ i, w i ∈ available) ∧ IsFormClosure w := by
  let w₀ := planarFinger origin (c - r • u) u
  let w₁ := planarFinger origin top (-u)
  let w₂ := planarFinger origin bottom v
  let w₃ := planarFinger origin (d + r • v) (-v)
  have hp : 0 < w₀.2 + w₁.2 := by
    have he : w₀.2 + w₁.2 = -(top 0 - (c + r • u) 0) * u 1 +
        (top 1 - (c + r • u) 1) * u 0 := by
      simp only [w₀, w₁, planarFinger, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
        Pi.neg_apply, smul_eq_mul]
      ring
    rwa [he]
  have hn : w₂.2 + w₃.2 < 0 := by
    have he : w₂.2 + w₃.2 = -(-(bottom 0 - (d - r • v) 0) * v 1 +
        (bottom 1 - (d - r • v) 1) * v 0) := by
      simp only [w₂, w₃, planarFinger, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
        Pi.neg_apply, smul_eq_mul]
      ring
    rw [he]
    exact neg_neg_of_pos hbottom
  refine ⟨![w₀, w₁, w₂, w₃], ?_, ?_⟩
  · intro i
    fin_cases i
    · exact hc
    · exact ht
    · exact hb
    · exact hd
  · exact planar_formClosure_of_two_couples u v w₀.2 w₁.2 w₂.2 w₃.2 hspan hp hn

/-- Starting with a positive couple along the first axis, two contacts
on opposite transverse sides suffice if their force-balanced loading,
including the required axial contact, produces a negative moment. -/
theorem planar_formClosure_of_couple_and_flanking_contacts
    (m₀ m₁ : ℝ) (v w : PlanarWrench)
    (hm : 0 < m₀ + m₁) (hv : 0 < v.1 1) (hw : w.1 1 < 0)
    (hneg :
      let axial := (-w.1 1) * v.1 0 + v.1 1 * w.1 0
      max (-axial) 0 * m₀ + max axial 0 * m₁ + (-w.1 1) * v.2 + v.1 1 * w.2 < 0) :
    IsFormClosure (![(![1, 0], m₀), (![-1, 0], m₁), v, w] : Fin 4 → PlanarWrench) := by
  let fingers : Fin 4 → PlanarWrench := ![(![1, 0], m₀), (![-1, 0], m₁), v, w]
  let x := (-w.1 1) * v.1 0 + v.1 1 * w.1 0
  let moment := max (-x) 0 * m₀ + max x 0 * m₁ + (-w.1 1) * v.2 + v.1 1 * w.2
  let k := -moment / (m₀ + m₁)
  have hmoment : moment < 0 := hneg
  have hk : 0 < k := div_pos (neg_pos.mpr hmoment) hm
  have hk_eq : k * (m₀ + m₁) = -moment :=
    div_mul_cancel₀ _ hm.ne'
  have hmax : max (-x) 0 - max x 0 = -x := by
    simpa only [neg_neg] using max_zero_sub_max_neg_zero_eq_self (-x)
  change IsFormClosure fingers
  apply (isFormClosure_iff fingers).mpr
  refine ⟨?_, ![max (-x) 0 + k, max x 0 + k, -w.1 1, v.1 1], ?_, ?_⟩
  · intro target
    let b := target.1 1 / v.1 1
    let a := target.1 0 - b * v.1 0
    let c := (target.2 - a * m₀ - b * v.2) / (m₀ + m₁)
    have hb : b * v.1 1 = target.1 1 := div_mul_cancel₀ _ hv.ne'
    have hc : c * (m₀ + m₁) = target.2 - a * m₀ - b * v.2 :=
      div_mul_cancel₀ _ hm.ne'
    refine ⟨![a + c, c, b, 0], ?_⟩
    apply Prod.ext
    · funext i
      fin_cases i
      · simp [fingers, Fintype.linearCombination_apply, Fin.sum_univ_four,
          Matrix.vecHead, Pi.smul_apply, a]
      · simpa [fingers, Fintype.linearCombination_apply, Fin.sum_univ_four,
          Matrix.vecHead, Matrix.vecTail, Pi.smul_apply] using hb
    · simp [fingers, Fintype.linearCombination_apply, Fin.sum_univ_four]
      linarith [show (a + c) * m₀ = a * m₀ + c * m₀ by ring, mul_add c m₀ m₁]
  · intro i
    fin_cases i
    · exact add_pos_of_nonneg_of_pos (le_max_right _ _) hk
    · exact add_pos_of_nonneg_of_pos (le_max_right _ _) hk
    · exact neg_pos.mpr hw
    · exact hv
  · apply Prod.ext
    · funext i
      fin_cases i
      · simp [fingers, Fintype.linearCombination_apply, Fin.sum_univ_four,
          Matrix.vecHead, Pi.smul_apply]
        linarith [show x = (-w.1 1) * v.1 0 + v.1 1 * w.1 0 from rfl]
      · simp [fingers, Fintype.linearCombination_apply, Fin.sum_univ_four,
          Matrix.vecHead, Matrix.vecTail, Pi.smul_apply]
        ring
    · simp [fingers, Fintype.linearCombination_apply, Fin.sum_univ_four]
      dsimp [moment] at hk_eq
      linear_combination hk_eq

/-- Positive rescaling of individual contact wrenches preserves form closure. -/
theorem planar_formClosure_of_pos_smul
    (w : Fin 4 → PlanarWrench) (scale : Fin 4 → ℝ)
    (h : IsFormClosure w) (hscale : ∀ i, 0 < scale i) :
    IsFormClosure (fun i => scale i • w i) := by
  intro external
  obtain ⟨q, hq, hbalance⟩ := h external
  refine ⟨fun i => q i / scale i, fun i => div_pos (hq i) (hscale i), ?_⟩
  rw [Fintype.linearCombination_apply] at hbalance ⊢
  rw [← hbalance]
  apply Finset.sum_congr rfl
  intro i _
  rw [smul_smul, div_mul_cancel₀ _ (hscale i).ne']

/-- Noncollinear antipodal line data give four contacts on any
continuous parameter chart that is locally nonconstant at the basis points.
The slope is the horizontal force component divided by the vertical one. -/
theorem exists_planar_formClosure_of_noncollinear_antipodal_lines
    {T : Type*} [TopologicalSpace T] (available : Set PlanarWrench)
    (slope intercept : T → ℝ)
    (hslope : Continuous slope) (hintercept : Continuous intercept)
    (havailable : ∀ s,
      (∃ a > (0 : ℝ), a • ((![slope s, 1], intercept s) : PlanarWrench) ∈ available) ∧
      (∃ b > (0 : ℝ), b • (-((![slope s, 1], intercept s) : PlanarWrench)) ∈ available))
    (base : Fin 3 → T)
    (hdet :
      (slope (base 1) - slope (base 0)) * (intercept (base 2) - intercept (base 0)) -
        (slope (base 2) - slope (base 0)) * (intercept (base 1) - intercept (base 0)) ≠ 0)
    (hvar : ∀ i, ¬ ∀ᶠ s in 𝓝 (base i),
      slope s = slope (base i) ∧ intercept s = intercept (base i)) :
    ∃ w : Fin 4 → PlanarWrench, (∀ i, w i ∈ available) ∧ IsFormClosure w := by
  let W (s : T) : PlanarWrench := (![slope s, 1], intercept s)
  let signed := Set.range W ∪ Set.range (fun s => -W s)
  have hc : Continuous W :=
    (continuous_pi fun i => by
      fin_cases i
      · exact hslope
      · exact continuous_const).prodMk hintercept
  suffices ∃ w : Fin 4 → PlanarWrench, (∀ i, w i ∈ signed) ∧ IsFormClosure w by
    obtain ⟨w, hw, hclose⟩ := this
    have lift (i : Fin 4) : ∃ a > (0 : ℝ), a • w i ∈ available := by
      rcases hw i with ⟨s, hs⟩ | ⟨s, hs⟩
      · exact hs ▸ (havailable s).1
      · exact hs ▸ (havailable s).2
    choose scale hscale hmem using lift
    exact ⟨fun i => scale i • w i, hmem, planar_formClosure_of_pos_smul w scale hclose hscale⟩
  have hsign : ∀ w ∈ signed, -w ∈ signed := by
    rintro w (⟨s, rfl⟩ | ⟨s, rfl⟩)
    · exact Or.inr (mem_range_self s)
    · exact Or.inl ⟨s, (neg_neg (W s)).symm⟩
  apply exists_planar_formClosure_of_signed_wrenches_without_local_lines signed W hc
    (fun s => Or.inl (mem_range_self s)) hsign base
  · intro target
    let x₁ := slope (base 1) - slope (base 0)
    let x₂ := slope (base 2) - slope (base 0)
    let y₁ := intercept (base 1) - intercept (base 0)
    let y₂ := intercept (base 2) - intercept (base 0)
    let d := x₁ * y₂ - x₂ * y₁
    have hd : d ≠ 0 := hdet
    let x := target.1 0 - target.1 1 * slope (base 0)
    let y := target.2 - target.1 1 * intercept (base 0)
    let p := (x * y₂ - x₂ * y) / d
    let q := (x₁ * y - x * y₁) / d
    have hp : p * d = x * y₂ - x₂ * y := div_mul_cancel₀ _ hd
    have hq : q * d = x₁ * y - x * y₁ := div_mul_cancel₀ _ hd
    have hx : p * x₁ + q * x₂ = x := by
      apply mul_left_injective₀ hd
      linear_combination x₁ * hp + x₂ * hq
    have hy : p * y₁ + q * y₂ = y := by
      apply mul_left_injective₀ hd
      linear_combination y₁ * hp + y₂ * hq
    refine ⟨![target.1 1 - p - q, p, q], ?_⟩
    apply Prod.ext
    · funext i
      fin_cases i
      · simp [W, Fintype.linearCombination_apply, Fin.sum_univ_three]
        dsimp [x₁, x₂, x] at hx
        linear_combination hx
      · simp [W, Fintype.linearCombination_apply, Fin.sum_univ_three]
        ring
    · simp [W, Fintype.linearCombination_apply, Fin.sum_univ_three]
      dsimp [y₁, y₂, y] at hy
      linear_combination hy
  · intro i h
    apply hvar i
    filter_upwards [h] with s ⟨k, hk⟩
    have h₁ := congrFun (congrArg Prod.fst hk) (1 : Fin 2)
    change (1 : ℝ) = k * 1 at h₁
    have hk₁ : k = 1 := by simpa using h₁.symm
    rw [hk₁, one_smul] at hk
    exact ⟨congrFun (congrArg Prod.fst hk) 0, congrArg Prod.snd hk⟩

/-- A chart indexed by an open interval of slopes supplies the local
variation required for the antipodal-line construction. -/
theorem exists_planar_formClosure_of_noncollinear_antipodal_line_chart
    (available : Set PlanarWrench) (intercept : ℝ → ℝ) (l r : ℝ)
    (hcont : ContinuousOn intercept (Ioo l r))
    (havailable : ∀ s ∈ Ioo l r,
      (∃ a > (0 : ℝ), a • ((![s, 1], intercept s) : PlanarWrench) ∈ available) ∧
      (∃ b > (0 : ℝ), b • (-((![s, 1], intercept s) : PlanarWrench)) ∈ available))
    (base : Fin 3 → Ioo l r)
    (hdet :
      ((base 1 : ℝ) - base 0) * (intercept (base 2) - intercept (base 0)) -
        ((base 2 : ℝ) - base 0) * (intercept (base 1) - intercept (base 0)) ≠ 0) :
    ∃ w : Fin 4 → PlanarWrench, (∀ i, w i ∈ available) ∧ IsFormClosure w := by
  apply exists_planar_formClosure_of_noncollinear_antipodal_lines available
    (fun s : Ioo l r => s.val) (fun s => intercept s.val) continuous_subtype_val
    (continuousOn_iff_continuous_domRestrict.mp hcont)
    (fun s => havailable s s.property) base hdet
  intro i h
  have he' := (eventually_nhds_subtype_iff (Ioo l r) (base i)
    (fun s => s = (base i).val)).mp (h.mono fun _ hs => hs.1)
  rw [isOpen_Ioo.nhdsWithin_eq (base i).property] at he'
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp he'
  have ht : (base i).val + δ / 2 ∈ Metric.ball (base i).val δ := by
    rw [Metric.mem_ball, Real.dist_eq]
    rw [show (base i).val + δ / 2 - (base i).val = δ / 2 by ring]
    rw [abs_of_pos (by linarith)]
    linarith
  have heq : (base i).val + δ / 2 = (base i).val := hball ht
  linarith

/-- A varying chart of actual antipodal disk centers supplies the local
line variation needed for four fingers. The two inequalities in
`havoid` state that neither antipodal contact lies inside the other disk. -/
theorem exists_planar_formClosure_of_nonconcurrent_antipodal_center_chart
    {T : Type*} [TopologicalSpace T] (available : Set PlanarWrench)
    (center normal : T → Vector 2) (r : ℝ) (hr : 0 < r)
    (hc : Continuous center) (hn : Continuous normal)
    (hunit : ∀ t, (normal t 0) ^ 2 + (normal t 1) ^ 2 = 1)
    (hup : ∀ t, 0 < normal t 1)
    (havoid : ∀ s t,
      r ^ 2 ≤ (center s 0 - center t 0 - r * normal t 0) ^ 2 +
        (center s 1 - center t 1 - r * normal t 1) ^ 2 ∧
      r ^ 2 ≤ (center s 0 - center t 0 + r * normal t 0) ^ 2 +
        (center s 1 - center t 1 + r * normal t 1) ^ 2)
    (havailable : ∀ t, planarFinger 0 (center t - r • normal t) (normal t) ∈ available ∧
      planarFinger 0 (center t + r • normal t) (-normal t) ∈ available)
    (base : Fin 3 → T)
    (hmove : ∀ i, ¬ ∀ᶠ t in 𝓝 (base i), center t = center (base i)) :
    let slope := fun t => normal t 0 / normal t 1
    let intercept := fun t => center t 0 - center t 1 * slope t
    ((slope (base 1) - slope (base 0)) * (intercept (base 2) - intercept (base 0)) -
      (slope (base 2) - slope (base 0)) * (intercept (base 1) - intercept (base 0)) ≠ 0) →
    ∃ w : Fin 4 → PlanarWrench, (∀ i, w i ∈ available) ∧ IsFormClosure w := by
  intro slope intercept hdet
  have hcj (j : Fin 2) : Continuous (fun t => center t j) := (continuous_apply j).comp hc
  have hnj (j : Fin 2) : Continuous (fun t => normal t j) := (continuous_apply j).comp hn
  have hs : Continuous slope := (hnj 0).div (hnj 1) (fun t => (hup t).ne')
  have hi : Continuous intercept := (hcj 0).sub ((hcj 1).mul hs)
  refine exists_planar_formClosure_of_noncollinear_antipodal_lines available
    slope intercept hs hi ?_ base hdet ?_
  · intro t
    let n := normal t
    let normalized : PlanarWrench := (![slope t, 1], intercept t)
    have hscale : slope t * n 1 = n 0 := div_mul_cancel₀ _ (hup t).ne'
    have he₁ : n 1 • normalized = planarFinger 0 (center t - r • n) n := by
      apply Prod.ext
      · funext j
        fin_cases j
        · exact (mul_comm _ _).trans hscale
        · exact mul_one _
      · change n 1 * (center t 0 - center t 1 * slope t) =
          (center t 0 - r * n 0 - 0) * n 1 - (center t 1 - r * n 1 - 0) * n 0
        linear_combination -center t 1 * hscale
    have he₂ : n 1 • (-normalized) = planarFinger 0 (center t + r • n) (-n) := by
      rw [smul_neg, he₁]
      apply Prod.ext
      · rfl
      · simp only [planarFinger, Prod.snd_neg, Pi.neg_apply, Pi.add_apply,
          Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
        ring
    exact ⟨⟨n 1, hup t, he₁.symm ▸ (havailable t).1⟩,
      ⟨n 1, hup t, he₂.symm ▸ (havailable t).2⟩⟩
  · intro i h
    let b := base i
    let chord (t : T) := (center t 0 - center b 0) ^ 2 + (center t 1 - center b 1) ^ 2
    have hchord : Continuous chord :=
      (((hcj 0).sub continuous_const).pow 2).add (((hcj 1).sub continuous_const).pow 2)
    have hshort : ∀ᶠ t in 𝓝 b, chord t < (2 * r) ^ 2 := by
      change chord ⁻¹' Iio ((2 * r) ^ 2) ∈ 𝓝 b
      apply hchord.continuousAt.preimage_mem_nhds
      apply isOpen_Iio.mem_nhds
      change chord b < (2 * r) ^ 2
      simpa [chord] using sq_pos_of_ne_zero (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hr.ne')
    apply hmove i
    filter_upwards [h, hshort] with t ⟨hsl, hit⟩ ht
    have hzero :
        (center t 0 - center b 0) - (center t 1 - center b 1) * slope b = 0 := by
      change center t 0 - center t 1 * slope t = center b 0 - center b 1 * slope b at hit
      rw [hsl] at hit
      linarith
    have hscale : slope b * normal b 1 = normal b 0 := div_mul_cancel₀ _ (hup b).ne'
    have hcross : (center t 0 - center b 0) * normal b 1 -
        (center t 1 - center b 1) * normal b 0 = 0 := by
      linear_combination normal b 1 * hzero + (center t 1 - center b 1) * hscale
    have hnonneg : 0 ≤ chord t := add_nonneg (sq_nonneg _) (sq_nonneg _)
    have hlen : chord t = 0 := by
      by_contra hne
      have hbound := planar_antipodal_center_chord_bound
        (center t 0 - center b 0) (center t 1 - center b 1) (normal b 0) (normal b 1)
        r hr (hunit b) (havoid t b).1 (havoid t b).2
      exact planar_antipodal_center_chord_cross_ne _ _ _ _ r hr
        (hunit b) hbound (lt_of_le_of_ne hnonneg (Ne.symm hne)) ht hcross
    funext j
    dsimp [chord] at hlen
    fin_cases j
    · change center t 0 = center b 0
      by_contra hne
      linarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hne), sq_nonneg (center t 1 - center b 1)]
    · change center t 1 = center b 1
      by_contra hne
      linarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hne), sq_nonneg (center t 0 - center b 0)]

/-- If every triple of slope-intercept values is collinear, either
all diameter lines are parallel or there is one common point. -/
theorem planar_antipodal_lines_parallel_or_concurrent_of_det_zero
    {T : Type*} (slope intercept : T → ℝ)
    (hdet : ∀ a b t,
      (slope b - slope a) * (intercept t - intercept a) -
        (slope t - slope a) * (intercept b - intercept a) = 0) :
    (∀ a b, slope a = slope b) ∨ ∃ x y : ℝ, ∀ t, x - slope t * y = intercept t := by
  by_cases hparallel : ∀ a b, slope a = slope b
  · exact Or.inl hparallel
  push Not at hparallel
  obtain ⟨a, b, hab⟩ := hparallel
  let y := (intercept a - intercept b) / (slope b - slope a)
  have hd : slope b - slope a ≠ 0 := sub_ne_zero.mpr hab.symm
  have hy : y * (slope b - slope a) = intercept a - intercept b :=
    div_mul_cancel₀ _ hd
  refine Or.inr ⟨intercept a + slope a * y, y, fun t => ?_⟩
  apply mul_left_injective₀ hd
  linear_combination -(hdet a b t) - (slope t - slope a) * hy

/-- The center velocity is perpendicular to a radial contact. The
distance to that fixed contact has a local minimum along the center chart. -/
theorem planar_antipodal_center_velocity_dot_normal_eq_zero
    (center normal velocity : ℝ → Vector 2) (radius : ℝ) (hr : 0 < radius)
    (t : ℝ)
    (hx : HasDerivAt (fun s => center s 0) (velocity t 0) t)
    (hy : HasDerivAt (fun s => center s 1) (velocity t 1) t)
    (hunit : (normal t 0) ^ 2 + (normal t 1) ^ 2 = 1)
    (havoid : ∀ᶠ s in 𝓝 t,
      radius ^ 2 ≤ (center s 0 - (center t 0 + radius * normal t 0)) ^ 2 +
        (center s 1 - (center t 1 + radius * normal t 1)) ^ 2) :
    velocity t 0 * normal t 0 + velocity t 1 * normal t 1 = 0 := by
  let px := center t 0 + radius * normal t 0
  let py := center t 1 + radius * normal t 1
  let distance (s : ℝ) := (center s 0 - px) ^ 2 + (center s 1 - py) ^ 2
  have hradius : distance t = radius ^ 2 := by
    dsimp [distance, px, py]
    linear_combination radius ^ 2 * hunit
  have hlocal : IsLocalMin distance t := by
    change ∀ᶠ s in 𝓝 t, distance t ≤ distance s
    rw [hradius]
    exact havoid
  have hd : HasDerivAt distance
      (-2 * radius * (velocity t 0 * normal t 0 + velocity t 1 * normal t 1)) t := by
    apply (((hx.sub_const px).pow 2).add ((hy.sub_const py).pow 2)).congr_deriv
    dsimp [px, py]
    ring
  have he := hlocal.hasDerivAt_eq_zero hd
  exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero (by norm_num) hr.ne')

private theorem planar_chart_value_constant_of_zero_deriv
    (f : ℝ → ℝ) (l r : ℝ) (hc : ContinuousOn f (Icc l r))
    (hzero : ∀ t ∈ Ioo l r, HasDerivAt f 0 t) :
    ∀ a ∈ Icc l r, ∀ b ∈ Icc l r, f a = f b := by
  have same (a b : ℝ) (ha : a ∈ Icc l r) (hb : b ∈ Icc l r) (hab : a < b) :
      f a = f b := by
    obtain ⟨_, _, ht⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) hab
      (hc.mono fun _ hx => ⟨ha.1.trans hx.1, hx.2.trans hb.2⟩)
      (fun t ht => hzero t ⟨ha.1.trans_lt ht.1, ht.2.trans_le hb.2⟩)
    exact (sub_eq_zero.mp ((div_eq_zero_iff.mp ht.symm).resolve_right (sub_ne_zero.mpr hab.ne'))).symm
  intro a ha b hb
  rcases lt_trichotomy a b with hab | he | hba
  · exact same a b ha hb hab
  · rw [he]
  · exact (same b a hb ha hba).symm

/-- In the parallel case the projection of the center onto the common
normal is constant, so the chart lies on one straight line. -/
theorem planar_parallel_center_chart_projection_constant
    (center velocity : ℝ → Vector 2) (normal : Vector 2) (l r : ℝ)
    (hcont : ∀ j : Fin 2, ContinuousOn (fun t => center t j) (Icc l r))
    (hd : ∀ t ∈ Ioo l r, ∀ j : Fin 2,
      HasDerivAt (fun s => center s j) (velocity t j) t)
    (htangent : ∀ t ∈ Ioo l r,
      velocity t 0 * normal 0 + velocity t 1 * normal 1 = 0) :
    ∀ a ∈ Icc l r, ∀ b ∈ Icc l r,
      center a 0 * normal 0 + center a 1 * normal 1 =
        center b 0 * normal 0 + center b 1 * normal 1 := by
  apply planar_chart_value_constant_of_zero_deriv
    (fun t => center t 0 * normal 0 + center t 1 * normal 1) l r
    (((hcont 0).mul continuousOn_const).add ((hcont 1).mul continuousOn_const))
  intro t ht
  exact (((hd t ht 0).mul_const (normal 0)).add ((hd t ht 1).mul_const (normal 1))).congr_deriv
    (htangent t ht)

/-- In the concurrent case the squared distance to the common point
is constant on each differentiable center arc. -/
theorem planar_concurrent_center_chart_dist_sq_constant
    (center normal velocity : ℝ → Vector 2) (common : Vector 2) (l r : ℝ)
    (hcont : ∀ j : Fin 2, ContinuousOn (fun t => center t j) (Icc l r))
    (hd : ∀ t ∈ Ioo l r, ∀ j : Fin 2,
      HasDerivAt (fun s => center s j) (velocity t j) t)
    (htangent : ∀ t ∈ Ioo l r,
      velocity t 0 * normal t 0 + velocity t 1 * normal t 1 = 0)
    (hconcurrent : ∀ t ∈ Ioo l r, ∃ a : ℝ, center t - common = a • normal t) :
    ∀ a ∈ Icc l r, ∀ b ∈ Icc l r,
      (center a 0 - common 0) ^ 2 + (center a 1 - common 1) ^ 2 =
        (center b 0 - common 0) ^ 2 + (center b 1 - common 1) ^ 2 := by
  let distance (t : ℝ) := (center t 0 - common 0) ^ 2 + (center t 1 - common 1) ^ 2
  have hc : ContinuousOn distance (Icc l r) :=
    (((hcont 0).sub continuousOn_const).pow 2).add
      (((hcont 1).sub continuousOn_const).pow 2)
  have hzero (t : ℝ) (ht : t ∈ Ioo l r) : HasDerivAt distance 0 t := by
    obtain ⟨a, ha⟩ := hconcurrent t ht
    have ha₀ : center t 0 - common 0 = a * normal t 0 := congrFun ha 0
    have ha₁ : center t 1 - common 1 = a * normal t 1 := congrFun ha 1
    apply ((((hd t ht 0).sub_const (common 0)).pow 2).add
      (((hd t ht 1).sub_const (common 1)).pow 2)).congr_deriv
    rw [ha₀, ha₁]
    linear_combination 2 * a * htangent t ht
  exact planar_chart_value_constant_of_zero_deriv distance l r hc hzero

/-- The antipodal chord estimate differentiates a local Lipschitz
center graph at a point where the contact normal has positive vertical
component. No boundary curvature is used. -/
theorem planar_center_graph_hasDerivAt_of_antipodal_chord_bound
    (g : ℝ → ℝ) (t nx ny radius K : ℝ)
    (hr : 0 < radius) (hn : 0 < ny) (hK : 0 ≤ K)
    (hLip : ∀ᶠ s in 𝓝 t, |g s - g t| ≤ K * |s - t|)
    (hchord : ∀ᶠ s in 𝓝 t,
      |(s - t) * nx + (g s - g t) * ny| ≤
        ((s - t) ^ 2 + (g s - g t) ^ 2) / (2 * radius)) :
    HasDerivAt g (-nx / ny) t := by
  apply HasDerivAt.of_isLittleO
  apply Asymptotics.isLittleO_iff.mpr
  intro ε hε
  let D := 2 * radius * ny
  let C := 1 + K ^ 2
  have hD : 0 < D := by dsimp [D]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  let δ := ε * D / C
  have hδ : 0 < δ := div_pos (mul_pos hε hD) hC
  have hnear : ∀ᶠ s in 𝓝 t, |s - t| < δ := by
    have hball : ∀ᶠ s in 𝓝 t, s ∈ Metric.ball t δ := Metric.ball_mem_nhds _ hδ
    simpa only [Metric.mem_ball, Real.dist_eq] using hball
  filter_upwards [hLip, hchord, hnear] with s hlip hbound hsmall
  let x := s - t
  let y := g s - g t
  have hsq : y ^ 2 ≤ K ^ 2 * x ^ 2 := by
    have h := (sq_le_sq₀ (abs_nonneg y) (mul_nonneg hK (abs_nonneg x))).mpr hlip
    simpa only [mul_pow, sq_abs] using h
  have hs : x ^ 2 + y ^ 2 ≤ C * x ^ 2 := by
    dsimp [C]
    linarith [show (1 + K ^ 2) * x ^ 2 = x ^ 2 + K ^ 2 * x ^ 2 by ring]
  have hxy : (y - x * (-nx / ny)) * ny = x * nx + y * ny := by
    have hd : (-nx / ny) * ny = -nx := div_mul_cancel₀ _ hn.ne'
    linear_combination -x * hd
  change ‖y - x • (-nx / ny)‖ ≤ ε * ‖x‖
  simp only [smul_eq_mul, Real.norm_eq_abs]
  have hproj : |y - x * (-nx / ny)| * ny = |x * nx + y * ny| := by
    calc
      _ = |y - x * (-nx / ny)| * |ny| := by rw [abs_of_pos hn]
      _ = _ := by rw [← abs_mul, hxy]
  have hbound' : |y - x * (-nx / ny)| * D ≤ C * x ^ 2 := by
    have he := (le_div_iff₀ (by positivity : 0 < 2 * radius)).mp hbound
    calc
      _ = |x * nx + y * ny| * (2 * radius) := by rw [← hproj]; dsimp [D]; ring
      _ ≤ x ^ 2 + y ^ 2 := he
      _ ≤ _ := hs
  have hstep : C * |x| ≤ ε * D := by
    rw [mul_comm C |x|]
    exact (le_div_iff₀ hC).mp hsmall.le
  apply le_of_mul_le_mul_right _ hD
  calc
    _ ≤ C * x ^ 2 := hbound'
    _ = (C * |x|) * |x| := by rw [← sq_abs x, pow_two, mul_assoc]
    _ ≤ (ε * D) * |x| := mul_le_mul_of_nonneg_right hstep (abs_nonneg x)
    _ = _ := by ring

/-- A short antipodal center chord has a uniformly bounded slope
when the vertical normal component has a positive lower bound. -/
theorem planar_center_chord_slope_bound
    (dx dy nx ny radius a : ℝ) (hr : 0 < radius) (ha : 0 < a)
    (hvertical : a ≤ ny) (hhorizontal : |nx| ≤ 1)
    (hshort : |dx| + |dy| ≤ radius * a)
    (hchord : |dx * nx + dy * ny| ≤ (dx ^ 2 + dy ^ 2) / (2 * radius)) :
    |dy| ≤ (1 + 2 / a) * |dx| := by
  have hny : 0 < ny := ha.trans_le hvertical
  have hsum : dx ^ 2 + dy ^ 2 ≤ (radius * a) * (|dx| + |dy|) := by
    rw [← sq_abs dx, ← sq_abs dy]
    calc
      _ ≤ (|dx| + |dy|) * (|dx| + |dy|) := by
        nlinarith [mul_nonneg (abs_nonneg dx) (abs_nonneg dy)]
      _ ≤ _ := mul_le_mul_of_nonneg_right hshort (add_nonneg (abs_nonneg dx) (abs_nonneg dy))
  have hrad : 0 < 2 * radius := by positivity
  have hhalf : |dx * nx + dy * ny| ≤ a / 2 * (|dx| + |dy|) := by
    apply (le_div_iff₀ hrad).mp at hchord
    apply le_of_mul_le_mul_right _ hrad
    calc
      _ ≤ (radius * a) * (|dx| + |dy|) := hchord.trans hsum
      _ = _ := by ring
  have htri : |dy * ny| ≤ |dx * nx + dy * ny| + |dx * nx| := by
    convert abs_sub (dx * nx + dy * ny) (dx * nx) using 1
    ring_nf
  have hx : |dx * nx| ≤ |dx| := by
    rw [abs_mul]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hhorizontal (abs_nonneg dx)
  have hy : a * |dy| ≤ |dy * ny| := by
    rw [abs_mul, abs_of_pos hny, mul_comm a]
    exact mul_le_mul_of_nonneg_left hvertical (abs_nonneg dy)
  have hbound : a * |dy| ≤ (a + 2) * |dx| := by
    have ht := hy.trans (htri.trans (add_le_add hhalf hx))
    linarith [show a / 2 * (|dx| + |dy|) = (a * |dx| + a * |dy|) / 2 by ring,
      show (a + 2) * |dx| = a * |dx| + 2 * |dx| by ring]
  apply le_of_mul_le_mul_left _ ha
  convert hbound using 1
  field_simp [ha.ne']

/-- A compact patch of center points with uniformly short chords and
uniformly oriented antipodal normals is a Lipschitz graph over a
compact set of horizontal coordinates. -/
theorem planar_antipodal_center_patch_is_lipschitz_graph
    (centers : Set (ℝ × ℝ)) (hcompact : IsCompact centers)
    (normal : ℝ × ℝ → ℝ × ℝ) (radius a : ℝ) (hr : 0 < radius) (ha : 0 < a)
    (hvertical : ∀ p ∈ centers, a ≤ (normal p).2)
    (hhorizontal : ∀ p ∈ centers, |(normal p).1| ≤ 1)
    (hshort : ∀ p ∈ centers, ∀ q ∈ centers,
      |p.1 - q.1| + |p.2 - q.2| ≤ radius * a)
    (hchord : ∀ p ∈ centers, ∀ q ∈ centers,
      |(p.1 - q.1) * (normal q).1 + (p.2 - q.2) * (normal q).2| ≤
        ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) / (2 * radius)) :
    let X := Prod.fst '' centers
    IsCompact X ∧ ∃ g : X → ℝ,
      centers = Set.range (fun x : X => (x.val, g x)) ∧
      LipschitzWith ⟨1 + 2 / a, by positivity⟩ g := by
  intro X
  have hLip (p : ℝ × ℝ) (hp : p ∈ centers) (q : ℝ × ℝ) (hq : q ∈ centers) :
      |p.2 - q.2| ≤ (1 + 2 / a) * |p.1 - q.1| :=
    planar_center_chord_slope_bound _ _ _ _ radius a hr ha (hvertical q hq)
      (hhorizontal q hq) (hshort p hp q hq) (hchord p hp q hq)
  classical
  have lift (x : X) : ∃ p ∈ centers, p.1 = x.val := x.property
  choose point hpoint hcoord using lift
  let g (x : X) := (point x).2
  refine ⟨hcompact.image continuous_fst, g, ?_, ?_⟩
  · ext p
    constructor
    · intro hp
      let x : X := ⟨p.1, ⟨p, hp, rfl⟩⟩
      have hs := hLip (point x) (hpoint x) p hp
      have hfirst : (point x).1 = p.1 := hcoord x
      rw [hfirst, sub_self, abs_zero, mul_zero] at hs
      exact ⟨x, Prod.ext rfl (sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hs (abs_nonneg _))))⟩
    · rintro ⟨x, rfl⟩
      have he : (x.val, g x) = point x := Prod.ext (hcoord x).symm rfl
      change (x.val, g x) ∈ centers
      rw [he]
      exact hpoint x
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    have he := hLip (point x) (hpoint x) (point y) (hpoint y)
    rw [hcoord x, hcoord y] at he
    change dist (g x) (g y) ≤ (1 + 2 / a) * dist x.val y.val
    simpa only [Real.dist_eq, g] using he

/-- Continuity of the oriented normal at a center gives a closed
neighborhood whose center points form a Lipschitz graph. Its projected
domain is compact and can have gaps. -/
theorem exists_planar_antipodal_center_lipschitz_graph_near
    (centers : Set (ℝ × ℝ)) (hcompact : IsCompact centers)
    (normal : ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ) (radius : ℝ) (hr : 0 < radius)
    (hn : ContinuousWithinAt normal centers p) (hp : 0 < (normal p).2)
    (hhorizontal : ∀ q ∈ centers, |(normal q).1| ≤ 1)
    (hchord : ∀ q ∈ centers, ∀ z ∈ centers,
      |(q.1 - z.1) * (normal z).1 + (q.2 - z.2) * (normal z).2| ≤
        ((q.1 - z.1) ^ 2 + (q.2 - z.2) ^ 2) / (2 * radius)) :
    ∃ δ > (0 : ℝ),
      let X := Prod.fst '' (centers ∩ Metric.closedBall p δ)
      IsCompact X ∧ ∃ g : X → ℝ,
        centers ∩ Metric.closedBall p δ = Set.range (fun x : X => (x.val, g x)) ∧
        ∃ K : ℝ≥0, LipschitzWith K g := by
  let a := (normal p).2 / 2
  have ha : 0 < a := half_pos hp
  have hnormal : {q | a < (normal q).2} ∈ 𝓝[centers] p := by
    change (fun q => (normal q).2) ⁻¹' Ioi a ∈ 𝓝[centers] p
    exact hn.snd.preimage_mem_nhdsWithin (isOpen_Ioi.mem_nhds (show a < (normal p).2 by
      dsimp [a]; linarith))
  obtain ⟨ε, hε, hnormal⟩ := Metric.mem_nhdsWithin_iff.mp hnormal
  let δ := min (ε / 2) (radius * a / 4)
  have hδ : 0 < δ := lt_min (half_pos hε) (by positivity)
  have hδε : δ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have hδr : δ ≤ radius * a / 4 := min_le_right _ _
  let patch := centers ∩ Metric.closedBall p δ
  have hcomp : IsCompact patch := hcompact.inter_right Metric.isClosed_closedBall
  have hVertical (q : ℝ × ℝ) (hq : q ∈ patch) : a ≤ (normal q).2 := by
    have h : a < (normal q).2 :=
      hnormal ⟨(show dist q p ≤ δ from hq.2).trans_lt hδε, hq.1⟩
    exact h.le
  have hcoord (q : ℝ × ℝ) (hq : q ∈ patch) :
      dist q.1 p.1 ≤ δ ∧ dist q.2 p.2 ≤ δ := by
    have he : dist q p ≤ δ := hq.2
    rwa [Prod.dist_eq, max_le_iff] at he
  have hshort (q : ℝ × ℝ) (hq : q ∈ patch) (z : ℝ × ℝ) (hz : z ∈ patch) :
      |q.1 - z.1| + |q.2 - z.2| ≤ radius * a := by
    rw [← Real.dist_eq, ← Real.dist_eq]
    have h₁ := dist_triangle q.1 p.1 z.1
    have h₂ := dist_triangle q.2 p.2 z.2
    rw [dist_comm p.1 z.1] at h₁
    rw [dist_comm p.2 z.2] at h₂
    linarith [(hcoord q hq).1, (hcoord q hq).2, (hcoord z hz).1, (hcoord z hz).2]
  obtain ⟨hX, g, hgraph, hLip⟩ := planar_antipodal_center_patch_is_lipschitz_graph
    patch hcomp normal radius a hr ha hVertical (fun q hq => hhorizontal q hq.1)
    hshort (fun q hq z hz => hchord q hq.1 z hz.1)
  exact ⟨δ, hδ, hX, g, hgraph, _, hLip⟩

/-- A selected upper antipodal contact varies continuously at a center
where that upper contact is unique. Compactness rules out other limits
even if the selection is ambiguous elsewhere. -/
theorem planar_upper_contact_continuousAt_of_unique
    {T : Type*} [TopologicalSpace T] (boundary : Set (ℝ × ℝ))
    (hcompact : IsCompact boundary) (center : T → ℝ × ℝ)
    (contact : T → boundary) (radius : ℝ) (t₀ : T)
    (hc : Continuous center)
    (hcontact : ∀ t, (center t).2 ≤ (contact t).val.2 ∧
      ((contact t).val.1 - (center t).1) ^ 2 +
        ((contact t).val.2 - (center t).2) ^ 2 = radius ^ 2)
    (hunique : ∀ q : boundary, (center t₀).2 ≤ q.val.2 →
      (q.val.1 - (center t₀).1) ^ 2 + (q.val.2 - (center t₀).2) ^ 2 = radius ^ 2 →
      q = contact t₀) :
    ContinuousAt contact t₀ := by
  have : CompactSpace boundary := isCompact_iff_compactSpace.mp hcompact
  let R : Set (T × boundary) := {z |
    (center z.1).2 ≤ z.2.val.2 ∧
      (z.2.val.1 - (center z.1).1) ^ 2 + (z.2.val.2 - (center z.1).2) ^ 2 = radius ^ 2}
  have hc₁ : Continuous (fun z : T × boundary => (center z.1).1) :=
    continuous_fst.comp (hc.comp continuous_fst)
  have hc₂ : Continuous (fun z : T × boundary => (center z.1).2) :=
    continuous_snd.comp (hc.comp continuous_fst)
  have hp₁ : Continuous (fun z : T × boundary => z.2.val.1) :=
    continuous_fst.comp (continuous_subtype_val.comp continuous_snd)
  have hp₂ : Continuous (fun z : T × boundary => z.2.val.2) :=
    continuous_snd.comp (continuous_subtype_val.comp continuous_snd)
  have hR : IsClosed R :=
    (isClosed_le hc₂ hp₂).inter
      (isClosed_eq (((hp₁.sub hc₁).pow 2).add ((hp₂.sub hc₂).pow 2)) continuous_const)
  change Tendsto contact (𝓝 t₀) (𝓝 (contact t₀))
  apply Filter.tendsto_def.mpr
  intro U hU
  obtain ⟨V, hVU, hV, htV⟩ := mem_nhds_iff.mp hU
  let bad := Prod.fst '' (R ∩ Prod.snd ⁻¹' Vᶜ)
  have hbad : IsClosed bad := isClosedMap_fst_of_compactSpace _
    (hR.inter (hV.isClosed_compl.preimage continuous_snd))
  have hnot : t₀ ∉ bad := by
    rintro ⟨⟨t, q⟩, ⟨hq, hout⟩, rfl⟩
    apply hout
    change q ∈ V
    rw [hunique q hq.1 hq.2]
    exact htV
  apply Filter.mem_of_superset (hbad.isOpen_compl.mem_nhds hnot)
  intro t ht
  apply hVU
  by_contra htc
  exact ht ⟨(t, contact t), ⟨hcontact t, htc⟩, rfl⟩

/-- A component of a compact real set is a closed interval, possibly
a point. The whole set has gaps arbitrarily close beyond either end. -/
theorem exists_Icc_connectedComponentIn_and_gaps_of_isCompact
    (X : Set ℝ) (hcompact : IsCompact X) (x : ℝ) (hx : x ∈ X) :
    ∃ l r, l ≤ x ∧ x ≤ r ∧ connectedComponentIn X x = Icc l r ∧
      ∀ δ > (0 : ℝ), (∃ a ∈ Ioo (l - δ) l, a ∉ X) ∧
        (∃ b ∈ Ioo r (r + δ), b ∉ X) := by
  let C := connectedComponentIn X x
  have hsub : C ⊆ X := connectedComponentIn_subset _ _
  have hmem : x ∈ C := mem_connectedComponentIn hx
  have hconn : IsPreconnected C := isPreconnected_connectedComponentIn
  have hclosed : IsClosed C := isClosed_of_closure_subset
    (hconn.closure.subset_connectedComponentIn (subset_closure hmem)
      (closure_minimal hsub hcompact.isClosed))
  have hC : IsCompact C := hcompact.of_isClosed_subset hclosed hsub
  obtain ⟨l, hl⟩ := hC.exists_isLeast ⟨x, hmem⟩
  obtain ⟨r, hr⟩ := hC.exists_isGreatest ⟨x, hmem⟩
  have hlx := hl.2 hmem
  have hxr := hr.2 hmem
  have he : C = Icc l r := by
    apply Subset.antisymm
    · exact fun _ ht => ⟨hl.2 ht, hr.2 ht⟩
    · exact fun _ ht => hconn.ordConnected.out hl.1 hr.1 ht
  refine ⟨l, r, hlx, hxr, he, fun δ hδ => ?_⟩
  constructor
  · by_contra! h
    let a := l - δ / 2
    have ha : a < l := by dsimp [a]; linarith
    have ha' : l - δ < a := by dsimp [a]; linarith
    have hseg : Icc a r ⊆ X := by
      intro t ht
      by_cases htl : t < l
      · exact h t ⟨ha'.trans_le ht.1, htl⟩
      · exact hsub (he.symm ▸ ⟨le_of_not_gt htl, ht.2⟩)
    have hcomponent := isPreconnected_Icc.subset_connectedComponentIn
      (show x ∈ Icc a r from ⟨ha.le.trans hlx, hxr⟩) hseg
    exact ha.not_ge (hl.2 (hcomponent ⟨le_rfl, ha.le.trans (hlx.trans hxr)⟩))
  · by_contra! h
    let b := r + δ / 2
    have hb : r < b := by dsimp [b]; linarith
    have hb' : b < r + δ := by dsimp [b]; linarith
    have hseg : Icc l b ⊆ X := by
      intro t ht
      by_cases hrt : r < t
      · exact h t ⟨hrt, ht.2.trans_lt hb'⟩
      · exact hsub (he.symm ▸ ⟨ht.1, le_of_not_gt hrt⟩)
    have hcomponent := isPreconnected_Icc.subset_connectedComponentIn
      (show x ∈ Icc l b from ⟨hlx, hxr.trans hb.le⟩) hseg
    exact hb.not_ge (hr.2 (hcomponent ⟨hlx.trans (hxr.trans hb.le), le_rfl⟩))

/-- Projection identifies a component of a continuous graph with a
component of its horizontal domain. For a compact domain this gives
a closed projected interval and outside gaps at its endpoints. -/
theorem exists_projected_graph_component_interval_with_gaps
    (X : Set ℝ) (hcompact : IsCompact X) (g : X → ℝ) (hg : Continuous g)
    (x : X) :
    let graph := fun y : X => (y.val, g y)
    let centers := Set.range graph
    ∃ l r, l ≤ x.val ∧ x.val ≤ r ∧
      Prod.fst '' connectedComponentIn centers (graph x) = Icc l r ∧
      ∀ δ > (0 : ℝ), (∃ a ∈ Ioo (l - δ) l, a ∉ X) ∧
        (∃ b ∈ Ioo r (r + δ), b ∉ X) := by
  intro graph centers
  have hgraph : Continuous graph := continuous_subtype_val.prodMk hg
  have hproj : Prod.fst '' centers = X := by
    ext a
    constructor
    · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
      exact y.property
    · intro ha
      exact ⟨graph ⟨a, ha⟩, mem_range_self _, rfl⟩
  have hcomponent : Prod.fst '' connectedComponentIn centers (graph x) =
      connectedComponentIn X x.val := by
    apply Subset.antisymm
    · have h := continuous_fst.continuousOn.image_connectedComponentIn_subset
        (s := centers) (mem_range_self x)
      rw [hproj] at h
      exact h
    · rw [connectedComponentIn_eq_image x.property]
      rintro a ⟨y, hy, rfl⟩
      have hmaps : graph '' connectedComponent x ⊆ connectedComponentIn centers (graph x) :=
        (isPreconnected_connectedComponent.image graph hgraph.continuousOn).subset_connectedComponentIn
          ⟨x, mem_connectedComponent, rfl⟩ (image_subset_range _ _)
      exact ⟨graph y, hmaps (mem_image_of_mem graph hy), rfl⟩
  obtain ⟨l, r, hl, hr, he, hgap⟩ :=
    exists_Icc_connectedComponentIn_and_gaps_of_isCompact X hcompact x.val x.property
  exact ⟨l, r, hl, hr, hcomponent.trans he, hgap⟩

/-- A center component meeting an open rectangle stays inside if no
center lies on the boundary of the rectangle. This promotes a local
component to a global one when the graph is isolated on all four sides. -/
theorem planar_center_component_eq_in_rectangle_of_boundary_gap
    (centers : Set (ℝ × ℝ)) (p : ℝ × ℝ) (a b c d : ℝ)
    (hp : p ∈ centers ∩ (Ioo a b ×ˢ Ioo c d))
    (hgap : ∀ q ∈ centers, q ∈ Icc a b ×ˢ Icc c d → q ∈ Ioo a b ×ˢ Ioo c d) :
    connectedComponentIn centers p =
      connectedComponentIn (centers ∩ (Ioo a b ×ˢ Ioo c d)) p := by
  apply Subset.antisymm
  · apply isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn hp.1)
    intro q hq
    have hcenters : q ∈ centers := connectedComponentIn_subset centers p hq
    refine ⟨hcenters, ?_⟩
    have hrect : connectedComponentIn centers p ⊆ Ioo a b ×ˢ Ioo c d := by
      apply IsPreconnected.subset_left_of_subset_union
        (isOpen_Ioo.prod isOpen_Ioo) (isClosed_Icc.prod isClosed_Icc).isOpen_compl
      · exact disjoint_left.mpr fun z hz hzc =>
          hzc ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2⟩
      · intro z hz
        by_cases hm : z ∈ Icc a b ×ˢ Icc c d
        · exact Or.inl (hgap z (connectedComponentIn_subset centers p hz) hm)
        · exact Or.inr hm
      · exact ⟨p, mem_connectedComponentIn hp.1, hp.2⟩
      · exact isPreconnected_connectedComponentIn
    exact hrect hq
  · exact connectedComponentIn_mono _ inter_subset_left

/-- A connected frontier cannot have contacts on both radial sides of
an entire circle of interior centers. This uses only connectedness of
the image of the frontier under distance to the common center. -/
theorem not_full_circle_of_centers_of_connected_frontier
    (body : Set (EuclideanSpace ℝ (Fin 2))) (common : EuclideanSpace ℝ (Fin 2))
    (radius : ℝ) (hconn : IsPreconnected (frontier body))
    (hcircle : Metric.sphere common radius ⊆ interior body)
    (hinner : ∃ p ∈ frontier body, dist p common < radius)
    (houter : ∃ q ∈ frontier body, radius < dist q common) :
    False := by
  obtain ⟨p, hp, hpdist⟩ := hinner
  obtain ⟨q, hq, hqdist⟩ := houter
  have hpre : IsPreconnected ((fun x => dist x common) '' frontier body) :=
    hconn.image _ (continuous_id.dist continuous_const).continuousOn
  have hmem : radius ∈ (fun x => dist x common) '' frontier body :=
    hpre.ordConnected.out (mem_image_of_mem _ hp) (mem_image_of_mem _ hq)
      ⟨hpdist.le, hqdist.le⟩
  obtain ⟨z, hz, hzd⟩ := hmem
  exact hz.2 (hcircle (show z ∈ Metric.sphere common radius from hzd))

/-- A full circular family of radius-`r` inscribed disks with a radial
antipodal pair contradicts connectedness of the body's frontier. -/
theorem not_full_circle_of_antipodal_inscribed_disks
    (body : Set (EuclideanSpace ℝ (Fin 2)))
    (common axis : EuclideanSpace ℝ (Fin 2)) (ρ r : ℝ)
    (hρ : 0 < ρ) (hr : 0 < r) (hu : ‖axis‖ = 1)
    (hconn : IsPreconnected (frontier body))
    (hdisks : ∀ z ∈ Metric.sphere common ρ, Metric.ball z r ⊆ interior body)
    (hp : common + (ρ - r) • axis ∈ frontier body)
    (hq : common + (ρ + r) • axis ∈ frontier body) :
    False := by
  let ray (a : ℝ) := common + a • axis
  have hdist (a b : ℝ) : dist (ray a) (ray b) = |a - b| := by
    rw [dist_eq_norm]
    have he : ray a - ray b = (a - b) • axis := by
      simp only [ray, sub_smul]
      abel
    rw [he, norm_smul, Real.norm_eq_abs, hu, mul_one]
  have hop : ray (-ρ) ∈ Metric.sphere common ρ := by
    change dist (ray (-ρ)) common = ρ
    have hzero : ray 0 = common := by simp [ray]
    rw [← hzero, hdist, sub_zero, abs_neg, abs_of_pos hρ]
  have hle : r ≤ ρ := by
    by_contra! hlt
    have hnear : ray (ρ - r) ∈ Metric.ball (ray (-ρ)) r := by
      change dist (ray (ρ - r)) (ray (-ρ)) < r
      rw [hdist, abs_lt]
      constructor <;> linarith
    exact hp.2 (hdisks _ hop hnear)
  apply not_full_circle_of_centers_of_connected_frontier body common ρ hconn
    (fun z hz => hdisks z hz (Metric.mem_ball_self hr))
  · refine ⟨ray (ρ - r), hp, ?_⟩
    have hzero : ray 0 = common := by simp [ray]
    rw [← hzero, hdist, sub_zero, abs_of_nonneg (sub_nonneg.mpr hle)]
    linarith
  · refine ⟨ray (ρ + r), hq, ?_⟩
    have hzero : ray 0 = common := by simp [ray]
    rw [← hzero, hdist, sub_zero, abs_of_pos (add_pos hρ hr)]
    linarith

/-- The signed antipodal construction can work directly with a space
of centers and oriented contact normals. No common slope chart or
global consistent choice of orientation is required. -/
theorem exists_planar_formClosure_of_spanning_antipodal_centers
    {T : Type*} [TopologicalSpace T] (available : Set PlanarWrench)
    (center normal : T → Vector 2) (radius : ℝ) (hr : 0 < radius)
    (hc : Continuous center) (hn : Continuous normal)
    (hunit : ∀ t, (normal t 0) ^ 2 + (normal t 1) ^ 2 = 1)
    (hchord : ∀ s t,
      |(center s 0 - center t 0) * normal t 0 + (center s 1 - center t 1) * normal t 1| ≤
        ((center s 0 - center t 0) ^ 2 + (center s 1 - center t 1) ^ 2) / (2 * radius))
    (havailable : ∀ t, planarFinger 0 (center t - radius • normal t) (normal t) ∈ available ∧
      planarFinger 0 (center t + radius • normal t) (-normal t) ∈ available)
    (base : Fin 3 → T)
    (hmove : ∀ i, ¬ ∀ᶠ t in 𝓝 (base i), center t = center (base i))
    (hspan : Function.Surjective (Fintype.linearCombination ℝ
      (fun i => planarFinger 0 (center (base i) - radius • normal (base i)) (normal (base i))))) :
    ∃ w : Fin 4 → PlanarWrench, (∀ i, w i ∈ available) ∧ IsFormClosure w := by
  let W (t : T) : PlanarWrench := (normal t,
    center t 0 * normal t 1 - center t 1 * normal t 0)
  have he₁ (t : T) : planarFinger 0 (center t - radius • normal t) (normal t) = W t := by
    apply Prod.ext
    · rfl
    · simp only [W, planarFinger, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
      ring
  have he₂ (t : T) : planarFinger 0 (center t + radius • normal t) (-normal t) = -W t := by
    apply Prod.ext
    · rfl
    · simp only [W, planarFinger, Prod.snd_neg, Pi.add_apply, Pi.smul_apply, Pi.zero_apply,
        Pi.neg_apply, smul_eq_mul]
      ring
  let signed := Set.range W ∪ Set.range (fun t => -W t)
  have hsign : ∀ w ∈ signed, -w ∈ signed := by
    rintro w (⟨t, rfl⟩ | ⟨t, rfl⟩)
    · exact Or.inr (mem_range_self t)
    · exact Or.inl ⟨t, (neg_neg (W t)).symm⟩
  have hcx (j : Fin 2) : Continuous (fun t => center t j) := (continuous_apply j).comp hc
  have hnx (j : Fin 2) : Continuous (fun t => normal t j) := (continuous_apply j).comp hn
  have hW : Continuous W :=
    hn.prodMk (((hcx 0).mul (hnx 1)).sub ((hcx 1).mul (hnx 0)))
  have hbasis : Function.Surjective (Fintype.linearCombination ℝ (W ∘ base)) := by
    change Function.Surjective (Fintype.linearCombination ℝ (fun i => W (base i)))
    simpa only [he₁] using hspan
  suffices ∃ w : Fin 4 → PlanarWrench, (∀ i, w i ∈ signed) ∧ IsFormClosure w by
    obtain ⟨w, hw, hclose⟩ := this
    refine ⟨w, fun i => ?_, hclose⟩
    rcases hw i with ⟨t, rfl'⟩ | ⟨t, rfl'⟩
    · rw [← rfl', ← he₁]
      exact (havailable t).1
    · rw [← rfl']
      change -W t ∈ available
      rw [← he₂]
      exact (havailable t).2
  apply exists_planar_formClosure_of_signed_wrenches_without_local_lines signed W hW
    (fun t => Or.inl (mem_range_self t)) hsign base hbasis
  intro i h
  let b := base i
  let chord (t : T) := (center t 0 - center b 0) ^ 2 + (center t 1 - center b 1) ^ 2
  have hcont : Continuous chord :=
    (((hcx 0).sub continuous_const).pow 2).add (((hcx 1).sub continuous_const).pow 2)
  have hshort : ∀ᶠ t in 𝓝 b, chord t < (2 * radius) ^ 2 := by
    change chord ⁻¹' Iio ((2 * radius) ^ 2) ∈ 𝓝 b
    apply hcont.continuousAt.preimage_mem_nhds
    apply isOpen_Iio.mem_nhds
    change chord b < (2 * radius) ^ 2
    simpa [chord] using sq_pos_of_ne_zero (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hr.ne')
  apply hmove i
  filter_upwards [h, hshort] with t ⟨k, hk⟩ ht
  have hkne : k ≠ 0 := by
    intro hzero
    have hnzero : normal t = 0 := by
      have he := congrArg Prod.fst hk
      change normal t = k • normal b at he
      rwa [hzero, zero_smul] at he
    have hu := hunit t
    rw [hnzero] at hu
    norm_num at hu
  have h₀ : normal t 0 = k * normal b 0 := congrFun (congrArg Prod.fst hk) 0
  have h₁ : normal t 1 = k * normal b 1 := congrFun (congrArg Prod.fst hk) 1
  have hm := congrArg Prod.snd hk
  change center t 0 * normal t 1 - center t 1 * normal t 0 =
    k * (center b 0 * normal b 1 - center b 1 * normal b 0) at hm
  rw [h₀, h₁] at hm
  have hcross : (center t 0 - center b 0) * normal b 1 -
      (center t 1 - center b 1) * normal b 0 = 0 := by
    apply mul_left_injective₀ hkne
    linear_combination hm
  have hd : chord t = 0 := by
    by_contra hne
    have hpos : 0 < chord t :=
      lt_of_le_of_ne (add_nonneg (sq_nonneg _) (sq_nonneg _)) (Ne.symm hne)
    exact planar_antipodal_center_chord_cross_ne _ _ _ _ radius hr (hunit b)
      (hchord t b) hpos ht hcross
  have hcoord (j : Fin 2) : center t j = center b j := by
    by_contra hne
    have hpos := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    dsimp [chord] at hd
    fin_cases j
    · change 0 < (center t 0 - center b 0) ^ 2 at hpos
      linarith [sq_nonneg (center t 1 - center b 1)]
    · change 0 < (center t 1 - center b 1) ^ 2 at hpos
      linarith [sq_nonneg (center t 0 - center b 0)]
  exact funext hcoord

/-- For one center-normal parameter space, failure to obtain four
contacts forces all diameter directions into a proper force subspace
or all their lines through a single point. -/
theorem planar_spanning_antipodal_centers_or_parallel_or_concurrent
    {T : Type*} [TopologicalSpace T] (available : Set PlanarWrench)
    (center normal : T → Vector 2) (radius : ℝ) (hr : 0 < radius)
    (hc : Continuous center) (hn : Continuous normal)
    (hunit : ∀ t, (normal t 0) ^ 2 + (normal t 1) ^ 2 = 1)
    (hchord : ∀ s t,
      |(center s 0 - center t 0) * normal t 0 + (center s 1 - center t 1) * normal t 1| ≤
        ((center s 0 - center t 0) ^ 2 + (center s 1 - center t 1) ^ 2) / (2 * radius))
    (havailable : ∀ t, planarFinger 0 (center t - radius • normal t) (normal t) ∈ available ∧
      planarFinger 0 (center t + radius • normal t) (-normal t) ∈ available)
    (hmove : ∀ t₀, ¬ ∀ᶠ t in 𝓝 t₀, center t = center t₀) :
    (∃ w : Fin 4 → PlanarWrench, (∀ i, w i ∈ available) ∧ IsFormClosure w) ∨
    (Submodule.span ℝ (Set.range normal) ≠ ⊤) ∨
    (∃ common : Vector 2, ∀ t,
      (center t 0 - common 0) * normal t 1 - (center t 1 - common 1) * normal t 0 = 0) := by
  classical
  let point (t : T) := center t - radius • normal t
  let W (t : T) := planarFinger 0 (point t) (normal t)
  by_cases hspan : Submodule.span ℝ (Set.range W) = ⊤
  · left
    have hdim : Module.finrank ℝ (Submodule.span ℝ (Set.range W)) = 3 := by
      rw [hspan, finrank_top]
      simp [PlanarWrench, LeanSolid.Math.Vector, Module.finrank_prod]
    have h := Submodule.exists_fun_fin_finrank_span_eq ℝ (Set.range W)
    rw [hdim] at h
    obtain ⟨basis, hmem, hbasisspan, _⟩ := h
    choose base hbase using hmem
    have honto : Function.Surjective (Fintype.linearCombination ℝ (W ∘ base)) := by
      have he : W ∘ base = basis := funext hbase
      rw [he, ← span_range_eq_top_iff_surjective_fintypeLinearCombination, hbasisspan, hspan]
    exact exists_planar_formClosure_of_spanning_antipodal_centers available center normal radius hr
      hc hn hunit hchord havailable base (fun i => hmove (base i)) honto
  · right
    by_cases hforce : Submodule.span ℝ (Set.range normal) = ⊤
    · right
      obtain ⟨common, hcommon⟩ := exists_zero_moment_center_of_proper_planar_wrench_span
        0 point normal hforce hspan
      refine ⟨common, fun t => ?_⟩
      have h := hcommon t
      simp only [point, planarFinger, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h
      linear_combination h
    · exact Or.inl hforce

/-- A nonempty closed center family contained in a round circle and
locally containing the circle at each of its points is the full circle. -/
theorem planar_closed_locally_full_circle_eq_sphere
    (centers : Set (EuclideanSpace ℝ (Fin 2)))
    (common : EuclideanSpace ℝ (Fin 2)) (radius : ℝ)
    (hne : centers.Nonempty) (hclosed : IsClosed centers)
    (hsub : centers ⊆ Metric.sphere common radius)
    (hlocal : ∀ p ∈ centers, ∃ U, IsOpen U ∧ p ∈ U ∧ Metric.sphere common radius ∩ U ⊆ centers) :
    centers = Metric.sphere common radius := by
  let circle := Metric.sphere common radius
  let S : Set circle := (Subtype.val : circle → EuclideanSpace ℝ (Fin 2)) ⁻¹' centers
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 2)) :=
    Module.one_lt_rank_of_one_lt_finrank (by rw [finrank_euclideanSpace_fin]; decide)
  have : PreconnectedSpace circle :=
    isPreconnected_iff_preconnectedSpace.mp (isPreconnected_sphere hrank common radius)
  have hSclosed : IsClosed S := hclosed.preimage continuous_subtype_val
  have hSopen : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    intro p hp
    obtain ⟨U, hU, hpU, hUsub⟩ := hlocal p.val hp
    have hopen : IsOpen ((Subtype.val : circle → EuclideanSpace ℝ (Fin 2)) ⁻¹' U) :=
      hU.preimage continuous_subtype_val
    exact Filter.mem_of_superset (hopen.mem_nhds hpU) fun q hq => hUsub ⟨q.property, hq⟩
  obtain ⟨p, hp⟩ := hne
  have hall : S = Set.univ := (show IsClopen S from ⟨hSclosed, hSopen⟩).eq_univ
    ⟨⟨p, hsub hp⟩, hp⟩
  apply Subset.antisymm hsub
  intro q hq
  have hm : (⟨q, hq⟩ : circle) ∈ S := by rw [hall]; trivial
  exact hm

/-- A proper closed part of a positive-radius center circle has an
angular contact interval through every one of its points. Both ends
admit missing angles arbitrarily close on the outside. -/
theorem exists_planar_circular_center_arc_with_endpoint_gaps
    (centers : Set (EuclideanSpace ℝ (Fin 2))) (hclosed : IsClosed centers)
    (common p : EuclideanSpace ℝ (Fin 2)) (radius : ℝ) (hr : 0 < radius)
    (hsub : centers ⊆ Metric.sphere common radius) (hp : p ∈ centers)
    (hproper : centers ≠ Metric.sphere common radius) :
    let γ := fun t => common + radius • (EuclideanSpace.equiv (Fin 2) ℝ).symm (planarAngleNormal t)
    ∃ t₀ l r : ℝ, γ t₀ = p ∧ l ≤ t₀ ∧ t₀ ≤ r ∧
      (∀ t ∈ Icc l r, γ t ∈ centers) ∧
      ∀ δ > (0 : ℝ), (∃ a ∈ Ioo (l - δ) l, γ a ∉ centers) ∧
        (∃ b ∈ Ioo r (r + δ), γ b ∉ centers) := by
  intro γ
  let e := (EuclideanSpace.equiv (Fin 2) ℝ).symm
  have honto (z : EuclideanSpace ℝ (Fin 2)) (hz : z ∈ Metric.sphere common radius) :
      ∃ t, γ t = z := by
    let u := radius⁻¹ • (z - common)
    have hz' : ‖z - common‖ = radius := by
      rw [← dist_eq_norm]
      exact hz
    have hu : ‖u‖ = 1 := by
      dsimp [u]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), hz', inv_mul_cancel₀ hr.ne']
    obtain ⟨t, ht⟩ := exists_planarAngleNormal_eq_unit u hu
    refine ⟨t, ?_⟩
    change common + radius • e (planarAngleNormal t) = z
    rw [ht]
    dsimp [u]
    rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
    abel
  obtain ⟨t₀, ht₀⟩ := honto p (hsub hp)
  have hmissing : ∃ z ∈ Metric.sphere common radius, z ∉ centers := by
    by_contra! h
    exact hproper (hsub.antisymm h)
  obtain ⟨z, hz, hnot⟩ := hmissing
  obtain ⟨q, hq⟩ := honto z hz
  let f := fun t => Metric.infDist (γ t) centers
  have hangle : Continuous planarAngleNormal :=
    continuous_pi fun i => by
      fin_cases i
      · exact Real.continuous_cos
      · exact Real.continuous_sin.neg
  have hc : Continuous γ := continuous_const.add ((e.continuous.comp hangle).const_smul radius)
  have hf : Continuous f := (Metric.continuous_infDist_pt centers).comp hc
  have hperiod : Function.Periodic f (2 * Real.pi) := by
    intro t
    have he : planarAngleNormal (t + 2 * Real.pi) = planarAngleNormal t := by
      funext j
      fin_cases j <;> simp [planarAngleNormal, Real.cos_add_two_pi, Real.sin_add_two_pi]
    simp only [f, γ, he]
  have hmin (t : ℝ) : 0 ≤ f t := Metric.infDist_nonneg
  have hzero : f t₀ = 0 := by
    change Metric.infDist (γ t₀) centers = 0
    rw [ht₀]
    exact Metric.infDist_zero_of_mem hp
  have hgap : 0 < f q :=
    (hclosed.notMem_iff_infDist_pos ⟨p, hp⟩).mp (fun h => hnot (hq ▸ h))
  obtain ⟨l, r, hl, hr', hflat, hescape⟩ :=
    exists_contact_interval_and_escape_of_periodic_minimum f hf (2 * Real.pi) 0 t₀ q
      (mul_pos zero_lt_two Real.pi_pos) hperiod hmin hzero hgap
  refine ⟨t₀, l, r, ht₀, hl, hr', ?_, ?_⟩
  · intro t ht
    by_contra h
    exact ((hclosed.notMem_iff_infDist_pos ⟨p, hp⟩).mp h).ne' (hflat t ht)
  · intro δ hδ
    obtain ⟨⟨a, ha₁, ha₂, ha⟩, ⟨b, hb₁, hb₂, hb⟩⟩ := hescape δ hδ
    refine ⟨⟨a, ⟨ha₁, ha₂⟩, ?_⟩, ⟨b, ⟨hb₁, hb₂⟩, ?_⟩⟩
    · intro h
      have he : f a = 0 := Metric.infDist_zero_of_mem h
      rw [he] at ha
      exact (hmin l).not_gt ha
    · intro h
      have he : f b = 0 := Metric.infDist_zero_of_mem h
      rw [he] at hb
      exact (hmin r).not_gt hb

/-- Along a circle with a radial antipodal pair and a connected
frontier, each inscribed disk belongs to an angular interval whose
endpoints admit non-inscribed disks arbitrarily close outside it. -/
theorem exists_planar_circular_inscribed_disk_endpoint_gaps
    (body : Set (EuclideanSpace ℝ (Fin 2))) (hcompact : IsCompact body)
    (common axis p : EuclideanSpace ℝ (Fin 2))
    (radius diskRadius : ℝ) (hr : 0 < radius) (hdisk : 0 < diskRadius)
    (hunit : ‖axis‖ = 1) (hconn : IsPreconnected (frontier body))
    (hp : p ∈ Metric.sphere common radius) (hfeasible : Metric.closedBall p diskRadius ⊆ body)
    (hinner : common + (radius - diskRadius) • axis ∈ frontier body)
    (houter : common + (radius + diskRadius) • axis ∈ frontier body) :
    let γ := fun t => common + radius • (EuclideanSpace.equiv (Fin 2) ℝ).symm (planarAngleNormal t)
    ∃ t₀ l r : ℝ, γ t₀ = p ∧ l ≤ t₀ ∧ t₀ ≤ r ∧
      (∀ t ∈ Icc l r, Metric.closedBall (γ t) diskRadius ⊆ body) ∧
      ∀ δ > (0 : ℝ), (∃ a ∈ Ioo (l - δ) l, ¬ Metric.closedBall (γ a) diskRadius ⊆ body) ∧
        (∃ b ∈ Ioo r (r + δ), ¬ Metric.closedBall (γ b) diskRadius ⊆ body) := by
  intro γ
  let centers := {z | Metric.closedBall z diskRadius ⊆ body} ∩ Metric.sphere common radius
  have hclosed : IsClosed centers :=
    (isCompact_setOf_inscribed_closedBall_centers body hcompact ⟨_, hinner⟩
      diskRadius hdisk).isClosed.inter Metric.isClosed_sphere
  have hproper : centers ≠ Metric.sphere common radius := by
    intro he
    have hfull (z : EuclideanSpace ℝ (Fin 2)) (hz : z ∈ Metric.sphere common radius) :
        Metric.ball z diskRadius ⊆ interior body := by
      have hmem : z ∈ centers := he.symm ▸ hz
      exact interior_maximal (Metric.ball_subset_closedBall.trans hmem.1) Metric.isOpen_ball
    exact not_full_circle_of_antipodal_inscribed_disks body common axis radius diskRadius
      hr hdisk hunit hconn hfull hinner houter
  obtain ⟨t₀, l, r, ht₀, hl, hright, hmem, hgaps⟩ :=
    exists_planar_circular_center_arc_with_endpoint_gaps centers hclosed common p radius hr
      inter_subset_right ⟨hfeasible, hp⟩ hproper
  have hcircle (t : ℝ) : γ t ∈ Metric.sphere common radius := by
    let n := (EuclideanSpace.equiv (Fin 2) ℝ).symm (planarAngleNormal t)
    have hn : ‖n‖ = 1 := by
      have hs : ‖n‖ ^ 2 = 1 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        simp [n, planarAngleNormal, Fin.sum_univ_two, Real.cos_sq_add_sin_sq]
      nlinarith [norm_nonneg n]
    change dist (common + radius • n) common = radius
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr, hn, mul_one]
  refine ⟨t₀, l, r, ht₀, hl, hright, fun t ht => (hmem t ht).1, fun δ hδ => ?_⟩
  obtain ⟨⟨a, ha, hna⟩, ⟨b, hb, hnb⟩⟩ := hgaps δ hδ
  exact ⟨⟨a, ha, fun h => hna ⟨h, hcircle a⟩⟩, ⟨b, hb, fun h => hnb ⟨h, hcircle b⟩⟩⟩

/-- Two independent zero-moment contacts can cancel the residual
force of two opposite-moment contacts, whenever that force admits a
strictly positive cancellation by the chosen pair. -/
theorem planar_formClosure_of_zero_moment_pair_and_opposite_moments
    (u v : Vector 2) (p q : PlanarWrench)
    (hp : 0 < p.2) (hq : q.2 < 0)
    (hspan : ∀ x : Vector 2, ∃ a b : ℝ, a • u + b • v = x)
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hbalance : a • u + b • v + (-q.2) • p.1 + p.2 • q.1 = 0) :
    IsFormClosure (![(u, 0), (v, 0), p, q] : Fin 4 → PlanarWrench) := by
  let w : Fin 4 → PlanarWrench := ![(u, 0), (v, 0), p, q]
  change IsFormClosure w
  apply (isFormClosure_iff w).mpr
  refine ⟨?_, ![a, b, -q.2, p.2], ?_, ?_⟩
  · intro target
    let c := target.2 / p.2
    have hc : c * p.2 = target.2 := div_mul_cancel₀ _ hp.ne'
    obtain ⟨s, t, hst⟩ := hspan (target.1 - c • p.1)
    refine ⟨![s, t, c, 0], ?_⟩
    apply Prod.ext
    · funext i
      have he : s * u i + t * v i = target.1 i - c * p.1 i := congrFun hst i
      simp [w, Fintype.linearCombination_apply, Fin.sum_univ_four, Pi.smul_apply]
      linarith
    · simpa [w, Fintype.linearCombination_apply, Fin.sum_univ_four] using hc
  · intro i
    fin_cases i
    · exact ha
    · exact hb
    · exact neg_pos.mpr hq
    · exact hp
  · apply Prod.ext
    · funext i
      simpa [w, Fintype.linearCombination_apply, Fin.sum_univ_four, Pi.smul_apply] using
        congrFun hbalance i
    · simp [w, Fintype.linearCombination_apply, Fin.sum_univ_four]
      ring

/-- Three pairwise independent signed radial axes suffice to cancel
any nonzero residual force with two independent fingers and positive
loads. The two other fingers provide the opposite moments. -/
theorem exists_planar_formClosure_of_three_radial_axes_and_opposite_moments
    (available : Set PlanarWrench) (axis : Fin 3 → Vector 2) (p q : PlanarWrench)
    (hp : 0 < p.2) (hq : q.2 < 0) (hpMem : p ∈ available) (hqMem : q ∈ available)
    (haxis : ∀ i, ((axis i, 0) : PlanarWrench) ∈ available ∧ (-axis i, 0) ∈ available)
    (hspan : ∀ i j, i ≠ j → ∀ x : Vector 2, ∃ a b : ℝ, a • axis i + b • axis j = x)
    (hresidual : (-q.2) • p.1 + p.2 • q.1 ≠ 0) :
    ∃ w : Fin 4 → PlanarWrench, (∀ i, w i ∈ available) ∧ IsFormClosure w := by
  let x : Vector 2 := -((-q.2) • p.1 + p.2 • q.1)
  have hx : x ≠ 0 := neg_ne_zero.mpr hresidual
  let D (u : Vector 2) := u 0 * x 1 - u 1 * x 0
  have notBoth (i j : Fin 3) (hij : i ≠ j) (hi : D (axis i) = 0)
      (hj : D (axis j) = 0) : False := by
    obtain ⟨a, b, he⟩ := hspan i j hij (![x 1, -x 0] : Vector 2)
    have h₀ : a * axis i 0 + b * axis j 0 = x 1 := congrFun he 0
    have h₁ : a * axis i 1 + b * axis j 1 = -x 0 := congrFun he 1
    have hsum : x 0 ^ 2 + x 1 ^ 2 = 0 := by
      dsimp [D] at hi hj
      linear_combination -x 1 * h₀ + x 0 * h₁ + a * hi + b * hj
    apply hx
    funext k
    fin_cases k
    · change x 0 = 0
      by_contra hne
      linarith [sq_pos_of_ne_zero hne, sq_nonneg (x 1)]
    · change x 1 = 0
      by_contra hne
      linarith [sq_pos_of_ne_zero hne, sq_nonneg (x 0)]
  have hchoose : ∃ i j : Fin 3, i ≠ j ∧ D (axis i) ≠ 0 ∧ D (axis j) ≠ 0 := by
    by_cases h₀ : D (axis 0) = 0
    · exact ⟨1, 2, by decide, notBoth 0 1 (by decide) h₀, notBoth 0 2 (by decide) h₀⟩
    · by_cases h₁ : D (axis 1) = 0
      · exact ⟨0, 2, by decide, h₀, notBoth 1 2 (by decide) h₁⟩
      · exact ⟨0, 1, by decide, h₀, h₁⟩
  obtain ⟨i, j, hij, hi, hj⟩ := hchoose
  obtain ⟨a, b, he⟩ := hspan i j hij x
  have ha : a ≠ 0 := by
    intro hzero
    rw [hzero, zero_smul, zero_add] at he
    apply hj
    have h₀ : b * axis j 0 = x 0 := congrFun he 0
    have h₁ : b * axis j 1 = x 1 := congrFun he 1
    dsimp [D]
    linear_combination -axis j 0 * h₁ + axis j 1 * h₀
  have hb : b ≠ 0 := by
    intro hzero
    rw [hzero, zero_smul, add_zero] at he
    apply hi
    have h₀ : a * axis i 0 = x 0 := congrFun he 0
    have h₁ : a * axis i 1 = x 1 := congrFun he 1
    dsimp [D]
    linear_combination -axis i 0 * h₁ + axis i 1 * h₀
  have orient (i : Fin 3) (s : ℝ) (hs : s ≠ 0) :
      ∃ u : Vector 2, ∃ k c : ℝ, 0 < k ∧ c ≠ 0 ∧ u = c • axis i ∧
        ((u, 0) : PlanarWrench) ∈ available ∧ k • u = s • axis i := by
    rcases lt_or_gt_of_ne hs with h | h
    · exact ⟨-axis i, -s, -1, neg_pos.mpr h, by norm_num, (neg_one_smul _ _).symm,
        (haxis i).2, by rw [smul_neg, neg_smul, neg_neg]⟩
    · exact ⟨axis i, s, 1, h, one_ne_zero, (one_smul _ _).symm, (haxis i).1, rfl⟩
  obtain ⟨u, a', c, ha', hc, hu, huMem, hua⟩ := orient i a ha
  obtain ⟨v, b', d, hb', hd, hv, hvMem, hvb⟩ := orient j b hb
  have hspan' (f : Vector 2) : ∃ s t : ℝ, s • u + t • v = f := by
    obtain ⟨s, t, hf⟩ := hspan i j hij f
    exact ⟨s / c, t / d, by rw [hu, hv, smul_smul, smul_smul,
      div_mul_cancel₀ _ hc, div_mul_cancel₀ _ hd, hf]⟩
  have hf : a' • u + b' • v + (-q.2) • p.1 + p.2 • q.1 = 0 := by
    rw [hua, hvb, he]
    dsimp [x]
    abel
  refine ⟨![(u, 0), (v, 0), p, q], ?_,
    planar_formClosure_of_zero_moment_pair_and_opposite_moments u v p q
      hp hq hspan' a' b' ha' hb' hf⟩
  intro k
  fin_cases k
  · exact huMem
  · exact hvMem
  · exact hpMem
  · exact hqMem

/-- A continuous function with finitely many exceptional parameters
has a strictly positive derivative at a regular point of an interval
on which its endpoint values increase. -/
theorem exists_pos_rate_of_piecewise_differentiable_increase
    (f rate : ℝ → ℝ) (bad : Finset ℝ)
    (a b : ℝ) (hab : a < b) (hc : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ioo a b, t ∉ bad → HasDerivAt f (rate t) t)
    (hval : f a < f b) :
    ∃ t ∈ Ioo a b, t ∉ bad ∧ 0 < rate t := by
  classical
  induction bad using Finset.induction_on generalizing a b with
  | empty =>
      obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope f rate hab hc
        (fun t ht => hd t ht (Finset.notMem_empty _))
      exact ⟨t, ht, Finset.notMem_empty _, he ▸ div_pos (sub_pos.mpr hval) (sub_pos.mpr hab)⟩
  | @insert p bad _ ih =>
      by_cases hp : p ∈ Ioo a b
      · by_cases hleft : f a < f p
        · obtain ⟨t, ht, hbad, hpos⟩ := ih a p hp.1
            (hc.mono fun _ h => ⟨h.1, h.2.trans hp.2.le⟩)
            (fun t ht hb => hd t ⟨ht.1, ht.2.trans hp.2⟩
              (by simp [ht.2.ne, hb])) hleft
          exact ⟨t, ⟨ht.1, ht.2.trans hp.2⟩,
            by simp [ht.2.ne, hbad], hpos⟩
        · have hright : f p < f b := (le_of_not_gt hleft).trans_lt hval
          obtain ⟨t, ht, hbad, hpos⟩ := ih p b hp.2
            (hc.mono fun _ h => ⟨hp.1.le.trans h.1, h.2⟩)
            (fun t ht hb => hd t ⟨hp.1.trans ht.1, ht.2⟩
              (by simp [ht.1.ne', hb])) hright
          exact ⟨t, ⟨hp.1.trans ht.1, ht.2⟩,
            by simp [ht.1.ne', hbad], hpos⟩
      · have hne (t : ℝ) (ht : t ∈ Ioo a b) : t ≠ p := fun he => hp (he ▸ ht)
        obtain ⟨t, ht, hbad, hpos⟩ := ih a b hab hc
          (fun t ht hb => hd t ht (by simp [hne t ht, hb])) hval
        exact ⟨t, ht, by simp [hne t ht, hbad], hpos⟩

/-- A periodic piecewise regular planar boundary with nonconstant
distance from the origin has admissible smooth contacts of both
moment signs. Smooth exceptions may be finite on each bounded interval. -/
theorem exists_opposite_planar_moments_of_piecewise_regular_boundary
    (origin : Vector 2)
    (point normal : ℝ → Vector 2) (speed : ℝ → ℝ) (regular : Set ℝ)
    (hc : Continuous point)
    (hregular : ∀ a b : ℝ, ∃ bad : Finset ℝ, ∀ t ∈ Ioo a b, t ∉ bad → t ∈ regular)
    (h₀ : ∀ t ∈ regular, HasDerivAt (fun s => point s 0) (speed t * normal t 1) t)
    (h₁ : ∀ t ∈ regular, HasDerivAt (fun s => point s 1) (-(speed t * normal t 0)) t)
    (hspeed : ∀ t ∈ regular, 0 < speed t)
    (period low high : ℝ) (hperiod : 0 < period) (hper : Function.Periodic point period)
    (hval : (point low 0 - origin 0) ^ 2 + (point low 1 - origin 1) ^ 2 <
      (point high 0 - origin 0) ^ 2 + (point high 1 - origin 1) ^ 2) :
    (∃ u ∈ regular, 0 < (planarFinger origin (point u) (normal u)).2) ∧
      ∃ v ∈ regular, (planarFinger origin (point v) (normal v)).2 < 0 := by
  let f (t : ℝ) := (point t 0 - origin 0) ^ 2 + (point t 1 - origin 1) ^ 2
  let rate (t : ℝ) := 2 * speed t * (planarFinger origin (point t) (normal t)).2
  have hcf (i : Fin 2) : Continuous (fun t => point t i) := (continuous_apply i).comp hc
  have hf : Continuous f := (((hcf 0).sub continuous_const).pow 2).add
    (((hcf 1).sub continuous_const).pow 2)
  have hperiodic : Function.Periodic f period := fun t => by simp only [f, hper t]
  have hd (t : ℝ) (ht : t ∈ regular) : HasDerivAt f (rate t) t := by
    apply (((h₀ t ht).sub_const (origin 0)).pow 2 |>.add
      (((h₁ t ht).sub_const (origin 1)).pow 2)).congr_deriv
    simp only [rate, planarFinger]
    ring
  obtain ⟨n, hn⟩ := exists_nat_gt (|high - low| / period)
  have hdist : |high - low| < (n : ℝ) * period := (div_lt_iff₀ hperiod).mp hn
  let a := high + -((n : ℝ) * period)
  let b := high + (n : ℝ) * period
  have ha : a < low := by dsimp [a]; linarith [le_abs_self (high - low)]
  have hb : low < b := by dsimp [b]; linarith [neg_abs_le (high - low)]
  obtain ⟨bad₁, hgood₁⟩ := hregular low b
  obtain ⟨bad₂, hgood₂⟩ := hregular a low
  have hplus : f low < f b := by
    rw [show f b = f high from hperiodic.nat_mul n high]
    exact hval
  have hminus : -f a < -f low := by
    rw [show f a = f high from hperiodic.neg_nat_mul n high]
    exact neg_lt_neg hval
  obtain ⟨u, hu, hubad, hur⟩ := exists_pos_rate_of_piecewise_differentiable_increase
    f rate bad₁ low b hb hf.continuousOn (fun t ht hbad => hd t (hgood₁ t ht hbad)) hplus
  obtain ⟨v, hv, hvbad, hvr⟩ := exists_pos_rate_of_piecewise_differentiable_increase
    (fun t => -f t) (fun t => -rate t) bad₂ a low ha hf.neg.continuousOn
    (fun t ht hbad => (hd t (hgood₂ t ht hbad)).neg) hminus
  have huReg := hgood₁ u hu hubad
  have hvReg := hgood₂ v hv hvbad
  refine ⟨⟨u, huReg, ?_⟩, ⟨v, hvReg, ?_⟩⟩
  · exact pos_of_mul_pos_right hur (mul_pos zero_lt_two (hspeed u huReg)).le
  · have hneg : rate v < 0 := neg_pos.mp hvr
    by_contra! h
    exact hneg.not_ge (mul_nonneg (mul_pos zero_lt_two (hspeed v hvReg)).le h)

/-- A regular positive-moment arc supplies a witness whose moment
balance with a negative unit contact leaves nonzero force. If every
nearby candidate had zero residual, its normal and moment would both
be fixed, contradicting the nonzero tangential speed. -/
theorem exists_planar_positive_contact_with_nonzero_residual
    (available : Set PlanarWrench) (origin : Vector 2)
    (point normal : ℝ → Vector 2) (t speed : ℝ) (q : PlanarWrench)
    (hq : q.2 < 0) (hqUnit : (q.1 0) ^ 2 + (q.1 1) ^ 2 = 1)
    (hnUnit : ∀ s, (normal s 0) ^ 2 + (normal s 1) ^ 2 = 1)
    (hn : ContinuousAt normal t) (hs : 0 < speed)
    (h₀ : HasDerivAt (fun s => point s 0) (speed * normal t 1) t)
    (h₁ : HasDerivAt (fun s => point s 1) (-(speed * normal t 0)) t)
    (hp : 0 < (planarFinger origin (point t) (normal t)).2)
    (havailable : ∀ᶠ s in 𝓝 t, planarFinger origin (point s) (normal s) ∈ available) :
    ∃ p ∈ available, 0 < (p : PlanarWrench).2 ∧
      (-q.2) • p.1 + p.2 • q.1 ≠ 0 := by
  let W (s : ℝ) := planarFinger origin (point s) (normal s)
  let M (s : ℝ) := (W s).2
  have hn' (i : Fin 2) : ContinuousAt (fun s => normal s i) t :=
    (continuous_apply i).continuousAt.comp hn
  have hM : ContinuousAt M t :=
    ((h₀.continuousAt.sub continuousAt_const).mul (hn' 1)).sub
      ((h₁.continuousAt.sub continuousAt_const).mul (hn' 0))
  have hpos : ∀ᶠ s in 𝓝 t, 0 < M s :=
    hM.preimage_mem_nhds (Ioi_mem_nhds (show 0 < M t from hp))
  by_contra! h
  have hfixed : ∀ᶠ s in 𝓝 t, M s = -q.2 ∧ normal s = -q.1 := by
    filter_upwards [havailable, hpos] with s hav hm
    have he : (-q.2) • (W s).1 + M s • q.1 = 0 := h (W s) hav hm
    have he₀ : -q.2 * normal s 0 + M s * q.1 0 = 0 := congrFun he 0
    have he₁ : -q.2 * normal s 1 + M s * q.1 1 = 0 := congrFun he 1
    have hsq (i : Fin 2) (he : -q.2 * normal s i + M s * q.1 i = 0) :
        (-q.2) ^ 2 * (normal s i) ^ 2 = (M s) ^ 2 * (q.1 i) ^ 2 := by
      have he' : -q.2 * normal s i = -(M s * q.1 i) := eq_neg_of_add_eq_zero_left he
      linear_combination (-(q.2) * normal s i - M s * q.1 i) * he'
    have hsquares : (-q.2) ^ 2 = (M s) ^ 2 := by
      linear_combination hsq 0 he₀ + hsq 1 he₁ -
        (-q.2) ^ 2 * hnUnit s + (M s) ^ 2 * hqUnit
    have hmoment : M s = -q.2 :=
      le_antisymm ((sq_le_sq₀ hm.le (neg_pos.mpr hq).le).mp hsquares.ge)
        ((sq_le_sq₀ (neg_pos.mpr hq).le hm.le).mp hsquares.le)
    refine ⟨hmoment, ?_⟩
    funext i
    have he' : (-q.2) * normal s i + M s * q.1 i = 0 := congrFun he i
    rw [hmoment] at he'
    change normal s i = -q.1 i
    apply mul_left_injective₀ (neg_pos.mpr hq).ne'
    linear_combination he'
  let F (s : ℝ) := (point s 0 - origin 0) * (-q.1 1) -
    (point s 1 - origin 1) * (-q.1 0)
  have heq : F =ᶠ[𝓝 t] fun _ => -q.2 := by
    filter_upwards [hfixed] with s ⟨hm, hns⟩
    change (planarFinger origin (point s) (-q.1)).2 = -q.2
    simpa only [M, W, hns] using hm
  have hnormal := hfixed.self_of_nhds.2
  have hdiff : HasDerivAt F speed t := by
    apply ((((h₀.sub_const (origin 0)).mul_const (-q.1 1))).sub
      ((h₁.sub_const (origin 1)).mul_const (-q.1 0))).congr_deriv
    rw [hnormal]
    simp only [Pi.neg_apply]
    linear_combination speed * hqUnit
  exact hs.ne' (hdiff.unique ((hasDerivAt_const t (-q.2)).congr_of_eventuallyEq heq))

/-- A piecewise regular closed boundary with a varying radius and three
signed zero-moment axes admits four fingers. In a concentric center
arc the three axes are supplied by its radial antipodal contacts. -/
theorem exists_planar_formClosure_of_piecewise_boundary_and_radial_axes
    (available : Set PlanarWrench) (origin : Vector 2)
    (axis : Fin 3 → Vector 2) (point normal : ℝ → Vector 2) (speed : ℝ → ℝ)
    (regular : Set ℝ) (hopen : IsOpen regular)
    (hc : Continuous point) (hn : ContinuousOn normal regular)
    (hnUnit : ∀ t, (normal t 0) ^ 2 + (normal t 1) ^ 2 = 1)
    (hregular : ∀ a b : ℝ, ∃ bad : Finset ℝ, ∀ t ∈ Ioo a b, t ∉ bad → t ∈ regular)
    (h₀ : ∀ t ∈ regular, HasDerivAt (fun s => point s 0) (speed t * normal t 1) t)
    (h₁ : ∀ t ∈ regular, HasDerivAt (fun s => point s 1) (-(speed t * normal t 0)) t)
    (hspeed : ∀ t ∈ regular, 0 < speed t)
    (havailable : ∀ t ∈ regular, planarFinger origin (point t) (normal t) ∈ available)
    (haxis : ∀ i, ((axis i, 0) : PlanarWrench) ∈ available ∧ (-axis i, 0) ∈ available)
    (hspan : ∀ i j, i ≠ j → ∀ x : Vector 2, ∃ a b : ℝ, a • axis i + b • axis j = x)
    (period low high : ℝ) (hperiod : 0 < period) (hper : Function.Periodic point period)
    (hval : (point low 0 - origin 0) ^ 2 + (point low 1 - origin 1) ^ 2 <
      (point high 0 - origin 0) ^ 2 + (point high 1 - origin 1) ^ 2) :
    ∃ w : Fin 4 → PlanarWrench, (∀ i, w i ∈ available) ∧ IsFormClosure w := by
  obtain ⟨⟨u, hu, hup⟩, ⟨v, hv, hvn⟩⟩ :=
    exists_opposite_planar_moments_of_piecewise_regular_boundary origin point normal
      speed regular hc hregular h₀ h₁ hspeed period low high hperiod hper hval
  let q := planarFinger origin (point v) (normal v)
  have huAvailable : ∀ᶠ s in 𝓝 u, planarFinger origin (point s) (normal s) ∈ available :=
    Filter.mem_of_superset (hopen.mem_nhds hu) fun s hs => havailable s hs
  obtain ⟨p, hpMem, hp, hres⟩ := exists_planar_positive_contact_with_nonzero_residual
    available origin point normal u (speed u) q hvn (hnUnit v) hnUnit
    (hn.continuousAt (hopen.mem_nhds hu)) (hspeed u hu) (h₀ u hu) (h₁ u hu) hup huAvailable
  exact exists_planar_formClosure_of_three_radial_axes_and_opposite_moments
    available axis p q hp hvn hpMem (havailable v hv) haxis hspan hres

/-- A nondegenerate interval of concentric disk centers supplies
three pairwise independent signed zero-moment axes. -/
theorem exists_planar_three_radial_axes_of_antipodal_center_arc
    (available : Set PlanarWrench) (common : Vector 2) (l r ρ diskRadius : ℝ)
    (hlr : l < r)
    (hcontact : ∀ t ∈ Ioo l r,
      let n := planarAngleNormal t
      let c := common + ρ • n
      planarFinger common (c - diskRadius • n) n ∈ available ∧
      planarFinger common (c + diskRadius • n) (-n) ∈ available) :
    ∃ axis : Fin 3 → Vector 2,
      (∀ i, ((axis i, 0) : PlanarWrench) ∈ available ∧ (-axis i, 0) ∈ available) ∧
      ∀ i j, i ≠ j → ∀ x : Vector 2, ∃ a b : ℝ, a • axis i + b • axis j = x := by
  let e := min ((r - l) / 4) (Real.pi / 4)
  have he : 0 < e := lt_min (by linarith) (by linarith [Real.pi_pos])
  have he₁ : e ≤ (r - l) / 4 := min_le_left _ _
  have he₂ : e ≤ Real.pi / 4 := min_le_right _ _
  let t (i : Fin 3) : ℝ := l + ((i.val : ℝ) + 1) * e
  have ht (i : Fin 3) : t i ∈ Ioo l r := by
    have hi₁ : (i.val : ℝ) < 3 := by exact_mod_cast i.isLt
    have hi₀ : 0 ≤ (i.val : ℝ) := Nat.cast_nonneg _
    constructor
    · dsimp [t]
      nlinarith [mul_nonneg hi₀ he.le]
    · dsimp [t]
      nlinarith [mul_pos (show 0 < 3 - (i.val : ℝ) by linarith) he]
  let axis (i : Fin 3) := planarAngleNormal (t i)
  have hunit (u : ℝ) : ‖(EuclideanSpace.equiv (Fin 2) ℝ).symm (planarAngleNormal u)‖ = 1 := by
    let n := (EuclideanSpace.equiv (Fin 2) ℝ).symm (planarAngleNormal u)
    have hs : ‖n‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp [n, planarAngleNormal, Fin.sum_univ_two, Real.cos_sq_add_sin_sq]
    nlinarith [norm_nonneg n]
  have hsin (i j : Fin 3) (hij : i.val < j.val) : Real.sin (t j - t i) ≠ 0 := by
    have hi : (i.val : ℝ) < j.val := by exact_mod_cast hij
    have hj : (j.val : ℝ) < 3 := by exact_mod_cast j.isLt
    have hnonneg : 0 ≤ (i.val : ℝ) := Nat.cast_nonneg _
    apply (Real.sin_pos_of_pos_of_lt_pi _ _).ne'
    · dsimp [t]
      nlinarith [mul_pos (sub_pos.mpr hi) he]
    · dsimp [t]
      nlinarith [mul_pos (show 0 < 3 - ((j.val : ℝ) - i.val) by linarith) he,
        Real.pi_pos]
  refine ⟨axis, ?_, ?_⟩
  · intro i
    obtain ⟨hp, hq⟩ := hcontact (t i) (ht i)
    have ep : planarFinger common (common + ρ • axis i - diskRadius • axis i) (axis i) =
        (axis i, 0) := by
      apply Prod.ext
      · rfl
      · simp only [planarFinger, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        ring
    have eq : planarFinger common (common + ρ • axis i + diskRadius • axis i) (-axis i) =
        (-axis i, 0) := by
      apply Prod.ext
      · rfl
      · simp only [planarFinger, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
        ring
    exact ⟨ep ▸ hp, eq ▸ hq⟩
  · intro i j hij
    have hdet (i j : Fin 3) :
        axis i 1 * axis j 0 - axis i 0 * axis j 1 = Real.sin (t j - t i) := by
      simp only [axis, planarAngleNormal, Matrix.cons_val_zero, Matrix.cons_val_one, Real.sin_sub]
      ring
    have hnonzero : axis i 1 * axis j 0 - axis i 0 * axis j 1 ≠ 0 := by
      rcases lt_or_gt_of_ne (show i.val ≠ j.val from fun h => hij (Fin.ext h)) with h | h
      · rw [hdet]
        exact hsin i j h
      · intro hz
        have hz' : axis j 1 * axis i 0 - axis j 0 * axis i 1 = 0 := by linear_combination -hz
        exact hsin j i h ((hdet j i).symm.trans hz')
    apply planar_span_of_unit_ne_and_ne_neg (axis i) (axis j)
      (hunit (t i)) (hunit (t j))
    · intro heq
      exact hnonzero (by rw [heq]; ring)
    · intro heq
      exact hnonzero (by rw [heq]; simp only [Pi.neg_apply]; ring)

/-- A concentric arc of admissible antipodal contacts on a piecewise
regular closed boundary gives four fingers. The two radial distances
of one pair already guarantee variation of the boundary profile. -/
theorem exists_planar_formClosure_of_piecewise_boundary_and_antipodal_center_arc
    (available : Set PlanarWrench) (common : Vector 2)
    (point normal : ℝ → Vector 2) (speed : ℝ → ℝ)
    (regular : Set ℝ) (hopen : IsOpen regular)
    (hc : Continuous point) (hn : ContinuousOn normal regular)
    (hnUnit : ∀ t, (normal t 0) ^ 2 + (normal t 1) ^ 2 = 1)
    (hregular : ∀ a b : ℝ, ∃ bad : Finset ℝ, ∀ t ∈ Ioo a b, t ∉ bad → t ∈ regular)
    (h₀ : ∀ t ∈ regular, HasDerivAt (fun s => point s 0) (speed t * normal t 1) t)
    (h₁ : ∀ t ∈ regular, HasDerivAt (fun s => point s 1) (-(speed t * normal t 0)) t)
    (hspeed : ∀ t ∈ regular, 0 < speed t)
    (havailable : ∀ t ∈ regular, planarFinger common (point t) (normal t) ∈ available)
    (period l r ρ diskRadius : ℝ) (hperiod : 0 < period) (hper : Function.Periodic point period)
    (hlr : l < r) (hρ : 0 < ρ) (hdisk : 0 < diskRadius)
    (hcontact : ∀ t ∈ Ioo l r,
      let n := planarAngleNormal t
      let c := common + ρ • n
      planarFinger common (c - diskRadius • n) n ∈ available ∧
      planarFinger common (c + diskRadius • n) (-n) ∈ available)
    (htrace : ∃ t ∈ Ioo l r,
      let n := planarAngleNormal t
      common + ρ • n - diskRadius • n ∈ Set.range point ∧
        common + ρ • n + diskRadius • n ∈ Set.range point) :
    ∃ w : Fin 4 → PlanarWrench, (∀ i, w i ∈ available) ∧ IsFormClosure w := by
  obtain ⟨axis, haxis, hspan⟩ :=
    exists_planar_three_radial_axes_of_antipodal_center_arc available common l r ρ diskRadius
      hlr hcontact
  obtain ⟨t, _, ⟨a, ha⟩, ⟨b, hb⟩⟩ := htrace
  have hnorm : (planarAngleNormal t 0) ^ 2 + (planarAngleNormal t 1) ^ 2 = 1 := by
    simp [planarAngleNormal, Real.cos_sq_add_sin_sq]
  have ha' : (point a 0 - common 0) ^ 2 + (point a 1 - common 1) ^ 2 =
      (ρ - diskRadius) ^ 2 := by
    rw [ha]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination (ρ - diskRadius) ^ 2 * hnorm
  have hb' : (point b 0 - common 0) ^ 2 + (point b 1 - common 1) ^ 2 =
      (ρ + diskRadius) ^ 2 := by
    rw [hb]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination (ρ + diskRadius) ^ 2 * hnorm
  apply exists_planar_formClosure_of_piecewise_boundary_and_radial_axes available common axis
    point normal speed regular hopen hc hn hnUnit hregular h₀ h₁ hspeed havailable
    haxis hspan period a b hperiod hper
  rw [ha', hb']
  nlinarith [mul_pos hρ hdisk]

/-- The limiting wrench matrix for two points on either side of each
antipodal contact, with the horizontal force and moment rescaled. -/
def planar_antipodal_curvature_limit (r κt κb : ℝ) : Fin 4 → PlanarWrench :=
  ![(![κt, -1], 1 - r * κt), (![-κt, -1], -(1 - r * κt)),
    (![κb, 1], -(1 - r * κb)), (![-κb, 1], 1 - r * κb)]

/-- In the nondegenerate first-order antipodal limit, the two side
differences span horizontal force and moment, and equal loads supply
a positive preload. -/
theorem planar_formClosure_of_antipodal_curvature_limit
    (r κt κb : ℝ) (hdet : κt + κb - 2 * r * κt * κb ≠ 0) :
    IsFormClosure (planar_antipodal_curvature_limit r κt κb) := by
  let w := planar_antipodal_curvature_limit r κt κb
  let mt := 1 - r * κt
  let mb := 1 - r * κb
  let d := κt * mb + κb * mt
  have hd : d ≠ 0 := by
    have he : d = κt + κb - 2 * r * κt * κb := by dsimp [d, mt, mb]; ring
    rw [he]
    exact hdet
  change IsFormClosure w
  apply (isFormClosure_iff w).mpr
  refine ⟨?_, fun _ => 1, fun _ => zero_lt_one, ?_⟩
  · intro target
    let a := (mb * target.1 0 + κb * target.2) / d
    let b := (mt * target.1 0 - κt * target.2) / d
    let c := (target.1 1 + a - b) / 2
    have ha : a * d = mb * target.1 0 + κb * target.2 := div_mul_cancel₀ _ hd
    have hb : b * d = mt * target.1 0 - κt * target.2 := div_mul_cancel₀ _ hd
    have hx : a * κt + b * κb = target.1 0 := by
      apply mul_left_injective₀ hd
      linear_combination κt * ha + κb * hb
    have hm : a * mt - b * mb = target.2 := by
      apply mul_left_injective₀ hd
      linear_combination mt * ha - mb * hb
    refine ⟨![a, 0, b + c, c], ?_⟩
    apply Prod.ext
    · funext i
      fin_cases i
      · simp [w, planar_antipodal_curvature_limit, Fintype.linearCombination_apply, Fin.sum_univ_four]
        linear_combination hx
      · simp [w, planar_antipodal_curvature_limit, Fintype.linearCombination_apply, Fin.sum_univ_four, c]
        ring
    · simp [w, planar_antipodal_curvature_limit, Fintype.linearCombination_apply, Fin.sum_univ_four]
      dsimp [mt, mb] at hm
      linear_combination hm
  · apply Prod.ext
    · funext i
      fin_cases i <;>
        simp [w, planar_antipodal_curvature_limit, Fintype.linearCombination_apply, Fin.sum_univ_four]
    · simp [w, planar_antipodal_curvature_limit, Fintype.linearCombination_apply, Fin.sum_univ_four]

/-- A nondegenerate rescaled antipodal limit gives closure for nearby
unscaled four-contact families. -/
theorem eventually_planar_formClosure_of_antipodal_curvature_limit
    (actual normalized : ℝ → Fin 4 → PlanarWrench) (r κt κb : ℝ)
    (hdet : κt + κb - 2 * r * κt * κb ≠ 0)
    (hlimit : Tendsto normalized (𝓝[>] (0 : ℝ))
      (𝓝 (planar_antipodal_curvature_limit r κt κb)))
    (hscale : ∀ t > 0, ∀ i,
      normalized t i = (![ (actual t i).1 0 / t, (actual t i).1 1 ], (actual t i).2 / t)) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), IsFormClosure (actual t) := by
  have hgood := hlimit.eventually
    ((isOpen_setOf_formClosure (ι := Fin 4) (E := PlanarWrench)).mem_nhds
      (planar_formClosure_of_antipodal_curvature_limit r κt κb hdet))
  filter_upwards [hgood, self_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := (0 : ℝ))] with t ht htpos
  intro external
  have ht' : 0 < t := htpos
  let scaled : PlanarWrench := (![external.1 0 / t, external.1 1], external.2 / t)
  obtain ⟨q, hq, hbalance⟩ := ht scaled
  refine ⟨q, hq, ?_⟩
  let U : PlanarWrench →ₗ[ℝ] PlanarWrench :=
    { toFun := fun w => (![t * w.1 0, w.1 1], t * w.2)
      map_add' := by
        intro a b
        apply Prod.ext
        · funext i
          fin_cases i <;> simp [mul_add]
        · simp [mul_add]
      map_smul' := by
        intro c a
        apply Prod.ext
        · funext i
          fin_cases i <;> simp [Prod.smul_mk, Pi.smul_apply, mul_left_comm]
        · simp [Prod.smul_mk, mul_left_comm] }
  have hU (w : PlanarWrench) : U (![w.1 0 / t, w.1 1], w.2 / t) = w := by
    apply Prod.ext
    · funext i
      fin_cases i
      · exact mul_div_cancel₀ _ ht'.ne'
      · rfl
    · exact mul_div_cancel₀ _ ht'.ne'
  have hterm (i : Fin 4) : U (normalized t i) = actual t i := by
    rw [hscale t ht']
    exact hU _
  have hext : U scaled = external := hU external
  have he := congrArg U hbalance
  simpa only [Fintype.linearCombination_apply, map_sum, map_smul, map_neg, hterm, hext] using he

/-- Two regular graph patches tangent to an antipodal disk admit
four nearby closing fingers when the second-order determinant is
nonzero. The graph slopes are supplied at the actual contact points. -/
theorem eventually_planar_formClosure_of_antipodal_graph_curvatures
    (r : ℝ) (f g df dg : ℝ → ℝ) (κt κb : ℝ)
    (hf : ContinuousAt f 0) (hg : ContinuousAt g 0)
    (hf₀ : f 0 = 0) (hg₀ : g 0 = 0) (hdf₀ : df 0 = 0) (hdg₀ : dg 0 = 0)
    (hdf : HasDerivAt df κb 0) (hdg : HasDerivAt dg κt 0)
    (hdet : κt + κb - 2 * r * κt * κb ≠ 0) :
    let top := fun x => planarFinger 0 ![x, r - g x] ![-dg x, -1]
    let bottom := fun x => planarFinger 0 ![x, -r + f x] ![-df x, 1]
    ∀ᶠ t in 𝓝[>] (0 : ℝ),
      IsFormClosure (![top (-t), top t, bottom (-t), bottom t] : Fin 4 → PlanarWrench) := by
  intro top bottom
  let actual (t : ℝ) : Fin 4 → PlanarWrench := ![top (-t), top t, bottom (-t), bottom t]
  let scale (t : ℝ) (w : PlanarWrench) : PlanarWrench :=
    (![w.1 0 / t, w.1 1], w.2 / t)
  have hquot (v : ℝ → ℝ) (k s : ℝ) (hv₀ : v 0 = 0) (hv : HasDerivAt v k 0) :
      Tendsto (fun t => v (s * t) / t) (𝓝[>] (0 : ℝ)) (𝓝 (k * s)) := by
    have hm : HasDerivAt (fun t => s * t) s 0 := by simpa using (hasDerivAt_id 0).const_mul s
    have hvs : HasDerivAt v k (s * 0) := by simpa only [mul_zero] using hv
    have h := (hvs.comp 0 hm).tendsto_slope_zero_right
    simpa [Function.comp_def, hv₀, smul_eq_mul, div_eq_mul_inv, mul_comm] using h
  have harg (s : ℝ) : Tendsto (fun t : ℝ => s * t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h : Continuous (fun t : ℝ => s * t) := continuous_const.mul continuous_id
    have ha : ContinuousAt (fun t : ℝ => s * t) 0 := h.continuousAt
    simpa using ha.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have htop (s : ℝ) : Tendsto (fun t => scale t (top (s * t))) (𝓝[>] (0 : ℝ))
      (𝓝 (( ![-(κt * s), -1], -s + r * (κt * s)) : PlanarWrench)) := by
    have hrate := hquot dg κt s hdg₀ hdg
    have hg' : Tendsto (fun t => g (s * t)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      change Tendsto (g ∘ fun t => s * t) (𝓝[>] (0 : ℝ)) (𝓝 0)
      simpa only [hg₀] using hg.tendsto.comp (harg s)
    have hforce : Tendsto (fun t : ℝ => ![-(dg (s * t) / t), -1])
        (𝓝[>] (0 : ℝ)) (𝓝 ![-(κt * s), -1]) := by
      apply tendsto_pi_nhds.mpr
      intro i
      fin_cases i
      · exact hrate.neg
      · exact tendsto_const_nhds
    have hmoment : Tendsto (fun t => -s + (r - g (s * t)) * (dg (s * t) / t))
        (𝓝[>] (0 : ℝ)) (𝓝 (-s + r * (κt * s))) := by
      simpa only [sub_zero] using tendsto_const_nhds.add ((tendsto_const_nhds.sub hg').mul hrate)
    apply (hforce.prodMk_nhds hmoment).congr'
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := (0 : ℝ))] with t ht
    have ht' : t ≠ 0 := (show (0 : ℝ) < t from ht).ne'
    apply Prod.ext
    · funext i
      fin_cases i <;> simp [scale, top, planarFinger, neg_div]
    · simp only [scale, top, planarFinger, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply, sub_zero]
      field_simp [ht']
      ring
  have hbottom (s : ℝ) : Tendsto (fun t => scale t (bottom (s * t))) (𝓝[>] (0 : ℝ))
      (𝓝 (( ![-(κb * s), 1], s + (-r) * (κb * s)) : PlanarWrench)) := by
    have hrate := hquot df κb s hdf₀ hdf
    have hf' : Tendsto (fun t => f (s * t)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      change Tendsto (f ∘ fun t => s * t) (𝓝[>] (0 : ℝ)) (𝓝 0)
      simpa only [hf₀] using hf.tendsto.comp (harg s)
    have hforce : Tendsto (fun t : ℝ => ![-(df (s * t) / t), 1])
        (𝓝[>] (0 : ℝ)) (𝓝 ![-(κb * s), 1]) := by
      apply tendsto_pi_nhds.mpr
      intro i
      fin_cases i
      · exact hrate.neg
      · exact tendsto_const_nhds
    have hmoment : Tendsto (fun t => s + (-r + f (s * t)) * (df (s * t) / t))
        (𝓝[>] (0 : ℝ)) (𝓝 (s + (-r) * (κb * s))) := by
      simpa only [add_zero] using tendsto_const_nhds.add ((tendsto_const_nhds.add hf').mul hrate)
    apply (hforce.prodMk_nhds hmoment).congr'
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := (0 : ℝ))] with t ht
    have ht' : t ≠ 0 := (show (0 : ℝ) < t from ht).ne'
    apply Prod.ext
    · funext i
      fin_cases i <;> simp [scale, bottom, planarFinger, neg_div]
    · simp only [scale, bottom, planarFinger, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply, sub_zero]
      field_simp [ht']
      ring
  apply eventually_planar_formClosure_of_antipodal_curvature_limit actual
    (fun t i => scale t (actual t i)) r κt κb hdet
  · apply tendsto_pi_nhds.mpr
    intro i
    fin_cases i
    · simpa [actual, planar_antipodal_curvature_limit, sub_eq_add_neg] using htop (-1)
    · simpa [actual, planar_antipodal_curvature_limit, sub_eq_add_neg, add_comm] using htop 1
    · simpa [actual, planar_antipodal_curvature_limit, sub_eq_add_neg, add_comm] using hbottom (-1)
    · simpa [actual, planar_antipodal_curvature_limit, sub_eq_add_neg] using hbottom 1
  · intro t ht i
    rfl

/-- The four nearby contacts can be chosen within any admissible
neighborhood of the two original graph contacts. -/
theorem exists_planar_formClosure_of_admissible_antipodal_graph_curvatures
    (available : Set PlanarWrench) (r : ℝ) (f g df dg : ℝ → ℝ) (κt κb : ℝ)
    (hf : ContinuousAt f 0) (hg : ContinuousAt g 0)
    (hf₀ : f 0 = 0) (hg₀ : g 0 = 0) (hdf₀ : df 0 = 0) (hdg₀ : dg 0 = 0)
    (hdf : HasDerivAt df κb 0) (hdg : HasDerivAt dg κt 0)
    (hdet : κt + κb - 2 * r * κt * κb ≠ 0)
    (havailable : ∀ᶠ x in 𝓝 (0 : ℝ),
      (∃ k > (0 : ℝ), k • planarFinger 0 ![x, r - g x] ![-dg x, -1] ∈ available) ∧
      (∃ k > (0 : ℝ), k • planarFinger 0 ![x, -r + f x] ![-df x, 1] ∈ available)) :
    ∃ w : Fin 4 → PlanarWrench, (∀ i, w i ∈ available) ∧ IsFormClosure w := by
  let top (x : ℝ) := planarFinger 0 ![x, r - g x] ![-dg x, -1]
  let bottom (x : ℝ) := planarFinger 0 ![x, -r + f x] ![-df x, 1]
  have hclosure := eventually_planar_formClosure_of_antipodal_graph_curvatures
    r f g df dg κt κb hf hg hf₀ hg₀ hdf₀ hdg₀ hdf hdg hdet
  have hneg : Tendsto (fun x : ℝ => -x) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [neg_zero] using
      (continuous_neg.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hpos := havailable.filter_mono (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hnegAvail := hneg.eventually havailable
  have hresult : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      ∃ w : Fin 4 → PlanarWrench, (∀ i, w i ∈ available) ∧ IsFormClosure w := by
    filter_upwards [hclosure, hpos, hnegAvail] with t hclose hplus hminus
    let w : Fin 4 → PlanarWrench := ![top (-t), top t, bottom (-t), bottom t]
    have lift (i : Fin 4) : ∃ k > (0 : ℝ), k • w i ∈ available := by
      fin_cases i
      · exact hminus.1
      · exact hplus.1
      · exact hminus.2
      · exact hplus.2
    choose scale hscale hmem using lift
    exact ⟨fun i => scale i • w i, hmem, planar_formClosure_of_pos_smul w scale hclose hscale⟩
  obtain ⟨_, h⟩ := hresult.exists
  exact h

end LeanSolid.RigidBody.Grasping
