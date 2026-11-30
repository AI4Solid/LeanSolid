module

public import LeanSolid.RigidBody.GraspingSeparation
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # An algebraic seven-contact construction -/

@[expose] public section

noncomputable section

namespace LeanSolid.RigidBody.Grasping

open LeanSolid.Math Filter
open scoped Topology

/-- Three pairs of contacts and one additional contact. -/
abbrev PairedContactIndex := Fin 3 ⊕ (Fin 3 ⊕ Unit)

theorem card_pairedContactIndex : Fintype.card PairedContactIndex = 7 := by
  norm_num [PairedContactIndex, Fintype.card_sum]

/-- A paired wrench family with equal forces and opposite moments in each
pair, together with one force whose line passes through the moment origin. -/
def pairedContactWrench (force : Fin 3 ⊕ Unit → Vector 3) (moment : Fin 3 → Vector 3) :
    PairedContactIndex → SpatialWrench :=
  Sum.elim (fun i => (force (Sum.inl i), moment i))
    (Sum.elim (fun i => (force (Sum.inl i), -moment i))
      (fun j => (force (Sum.inr j), 0)))

private def splitContactStrength (a : Fin 3 ⊕ Unit → ℝ) (b : Fin 3 → ℝ) :
    PairedContactIndex → ℝ :=
  Sum.elim (fun i => (a (Sum.inl i) + b i) / 2)
    (Sum.elim (fun i => (a (Sum.inl i) - b i) / 2) (fun j => a (Sum.inr j)))

private theorem paired_wrench_combination (force : Fin 3 ⊕ Unit → Vector 3)
    (moment : Fin 3 → Vector 3) (a : Fin 3 ⊕ Unit → ℝ) (b : Fin 3 → ℝ) :
    Fintype.linearCombination ℝ (pairedContactWrench force moment) (splitContactStrength a b) =
      (Fintype.linearCombination ℝ force a, Fintype.linearCombination ℝ moment b) := by
  have hterm (i : Fin 3) :
      ((a (Sum.inl i) + b i) / 2) • (force (Sum.inl i), moment i) +
        ((a (Sum.inl i) - b i) / 2) • (force (Sum.inl i), -moment i) =
      (a (Sum.inl i) • force (Sum.inl i), b i • moment i) := by
    apply Prod.ext <;> funext j
    · change ((a (Sum.inl i) + b i) / 2) * force (Sum.inl i) j +
        ((a (Sum.inl i) - b i) / 2) * force (Sum.inl i) j =
        a (Sum.inl i) * force (Sum.inl i) j
      ring
    · change ((a (Sum.inl i) + b i) / 2) * moment i j +
        ((a (Sum.inl i) - b i) / 2) * -(moment i j) = b i * moment i j
      ring
  have hprod :
      (∑ i : Fin 3, (a (Sum.inl i) • force (Sum.inl i), b i • moment i)) =
        ((∑ i : Fin 3, a (Sum.inl i) • force (Sum.inl i)), ∑ i : Fin 3, b i • moment i) := by
    apply Prod.ext
    · exact map_sum (LinearMap.fst ℝ (Vector 3) (Vector 3))
        (fun i : Fin 3 => (a (Sum.inl i) • force (Sum.inl i), b i • moment i)) Finset.univ
    · exact map_sum (LinearMap.snd ℝ (Vector 3) (Vector 3))
        (fun i : Fin 3 => (a (Sum.inl i) • force (Sum.inl i), b i • moment i)) Finset.univ
  simp only [Fintype.linearCombination_apply, Fintype.sum_sum_type, pairedContactWrench,
    splitContactStrength, Sum.elim_inl, Sum.elim_inr]
  rw [← add_assoc, ← Finset.sum_add_distrib]
  simp only [hterm, hprod]
  have hlast :
      (∑ j : Unit, a (Sum.inr j) • (force (Sum.inr j), (0 : Vector 3))) =
        ((∑ j : Unit, a (Sum.inr j) • force (Sum.inr j)), 0) := by
    simp [Prod.smul_mk]
  rw [hlast]
  exact Prod.ext rfl (add_zero _)

/-- Verification of the algebraic part of the seven-contact construction.
Four force directions positively span force space. Three independent moment
directions suffice for moment space, because each is available with both signs. -/
theorem pairedContactWrench_formClosure
    (force : Fin 3 ⊕ Unit → Vector 3) (moment : Fin 3 → Vector 3)
    (hforce : IsFormClosure force)
    (hmoment : Function.Surjective (Fintype.linearCombination ℝ moment)) :
    IsFormClosure (pairedContactWrench force moment) := by
  obtain ⟨hspan, preload, hprePos, hpre⟩ := (isFormClosure_iff force).mp hforce
  apply (isFormClosure_iff _).mpr
  refine ⟨?_, splitContactStrength preload 0, ?_, ?_⟩
  · intro target
    obtain ⟨a, ha⟩ := hspan target.1
    obtain ⟨b, hb⟩ := hmoment target.2
    refine ⟨splitContactStrength a b, ?_⟩
    rw [paired_wrench_combination, ha, hb]
  · intro index
    rcases index with i | i | j
    · change 0 < (preload (Sum.inl i) + 0) / 2
      simpa only [add_zero] using div_pos (hprePos (Sum.inl i)) zero_lt_two
    · change 0 < (preload (Sum.inl i) - 0) / 2
      simpa only [sub_zero] using div_pos (hprePos (Sum.inl i)) zero_lt_two
    · exact hprePos (Sum.inr j)
  · rw [paired_wrench_combination, hpre, map_zero]
    rfl

/-- Exact geometric realization of the paired configuration. The hypothesis
states the moment of each prescribed contact about the common origin. -/
theorem spatial_formClosure_of_realized_pairs
    (origin : Vector 3) (point inward : PairedContactIndex → Vector 3)
    (force : Fin 3 ⊕ Unit → Vector 3) (moment : Fin 3 → Vector 3)
    (hforce : IsFormClosure force)
    (hmoment : Function.Surjective (Fintype.linearCombination ℝ moment))
    (hrealize : ∀ j, spatialFinger origin (point j) (inward j) = pairedContactWrench force moment j) :
    IsFormClosure (fun j => spatialFinger origin (point j) (inward j)) := by
  rw [funext hrealize]
  exact pairedContactWrench_formClosure force moment hforce hmoment

/-- The first-order contact perturbation used in Lemma 7, with an explicit
range hypothesis on the derivative of the moment map. A moment direction in
that range is obtained by moving along a line in the contact chart. -/
theorem exists_contact_moment_trajectory_of_derivative_range
    {Chart : Type*} [NormedAddCommGroup Chart] [NormedSpace ℝ Chart]
    (origin : Vector 3) (point inward : Chart → Vector 3) (contact : Chart)
    (momentDerivative : Chart →L[ℝ] Vector 3) (desired : Vector 3)
    (hd : HasFDerivAt (fun x => torque origin (point x) (inward x)) momentDerivative contact)
    (hrange : desired ∈ LinearMap.range momentDerivative.toLinearMap) :
    ∃ curve : ℝ → Chart, curve 0 = contact ∧
      HasDerivAt (fun t => torque origin (point (curve t)) (inward (curve t))) desired 0 := by
  obtain ⟨direction, hdir⟩ := hrange
  let curve (t : ℝ) : Chart := contact + t • direction
  have hzero : curve 0 = contact := by simp [curve]
  have hcurve : HasDerivAt curve direction 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).smul_const direction).const_add contact
    change HasDerivAt curve (1 • direction) 0 at h
    simpa only [one_smul] using h
  have hcompose := hd.comp_hasDerivAt_of_eq 0 hcurve hzero.symm
  have hw : momentDerivative direction = desired := hdir
  exact ⟨curve, hzero, hcompose.congr_deriv hw⟩

private theorem formClosure_iff_positiveSpanning_finite
    {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (wrench : ι → E) : IsFormClosure wrench ↔ IsPositiveSpanning wrench := by
  classical
  rw [isFormClosure_iff_nonnegative]
  constructor
  · intro h x
    obtain ⟨a, ha, he⟩ := h (-x)
    refine ⟨Finset.univ, a, fun i _ => ha i, ?_⟩
    simpa only [Fintype.linearCombination_apply, neg_neg] using he
  · intro h external
    obtain ⟨s, a, ha, he⟩ := h (-external)
    let coeff (i : ι) := if i ∈ s then a i else 0
    refine ⟨coeff, fun i => ?_, ?_⟩
    · by_cases hi : i ∈ s
      · simpa [coeff, hi] using ha i hi
      · simp [coeff, hi]
    · rw [Fintype.linearCombination_apply,
        ← Finset.sum_subset (Finset.subset_univ s) (fun i _ hi => by simp [coeff, hi])]
      exact (Finset.sum_congr rfl fun i hi => by simp [coeff, hi]).trans he

/-- A finite form closure remains a form closure under sufficiently small
perturbations of its wrenches. Normalize separating functionals to the compact
unit sphere, making the set of wrench families admitting a separator closed. -/
theorem isOpen_setOf_formClosure {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    IsOpen {wrench : ι → E | IsFormClosure wrench} := by
  let Dual := E →L[ℝ] ℝ
  let sphere := Metric.sphere (0 : Dual) 1
  let : CompactSpace sphere := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let bad : Set ((ι → E) × sphere) := {p | ∀ i, p.2.val (p.1 i) ≤ 0}
  have hbad : IsClosed bad := by
    have heq : bad = ⋂ i : ι, {p : (ι → E) × sphere | p.2.val (p.1 i) ≤ 0} := by
      ext p
      simp [bad]
    rw [heq]
    apply isClosed_iInter
    intro i
    exact isClosed_le
      ((continuous_subtype_val.comp continuous_snd).clm_apply
        ((continuous_apply i).comp continuous_fst)) continuous_const
  have hproject : Prod.fst '' bad = {wrench : ι → E | IsFormClosure wrench}ᶜ := by
    ext wrench
    change wrench ∈ Prod.fst '' bad ↔ ¬ IsFormClosure wrench
    rw [formClosure_iff_positiveSpanning_finite, not_positiveSpanning_iff_separator]
    constructor
    · rintro ⟨⟨_, f⟩, hside, rfl⟩
      have hnorm : ‖f.val‖ = 1 := by
        have hp := f.property
        change dist f.val 0 = 1 at hp
        rwa [dist_zero_right] at hp
      have hne : f.val ≠ 0 := by
        intro hz
        rw [hz, norm_zero] at hnorm
        exact zero_ne_one hnorm
      exact ⟨f.val, hne, hside⟩
    · rintro ⟨f, hne, hside⟩
      let normalized : Dual := ‖f‖⁻¹ • f
      have hn : normalized ∈ sphere := by
        change dist (‖f‖⁻¹ • f) 0 = 1
        rw [dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (inv_nonneg.mpr (norm_nonneg f)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]
      refine ⟨(wrench, ⟨normalized, hn⟩), ?_, rfl⟩
      intro i
      change ‖f‖⁻¹ * f (wrench i) ≤ 0
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (norm_nonneg f)) (hside i)
  rw [← isClosed_compl_iff, ← hproject]
  exact isClosedMap_fst_of_compactSpace _ hbad

/-- A continuous family starting at the ideal seven-wrench configuration
has form closure for all parameter values sufficiently close to the start. -/
theorem eventually_formClosure_of_pairedContact_limit
    (wrench : ℝ → PairedContactIndex → SpatialWrench)
    (force : Fin 3 ⊕ Unit → Vector 3) (moment : Fin 3 → Vector 3)
    (hforce : IsFormClosure force)
    (hmoment : Function.Surjective (Fintype.linearCombination ℝ moment))
    (hcontinuous : ContinuousAt wrench 0)
    (hstart : wrench 0 = pairedContactWrench force moment) :
    ∀ᶠ t in 𝓝 (0 : ℝ), IsFormClosure (wrench t) := by
  have hmem : wrench 0 ∈ {w : PairedContactIndex → SpatialWrench | IsFormClosure w} := by
    change IsFormClosure (wrench 0)
    rw [hstart]
    exact pairedContactWrench_formClosure force moment hforce hmoment
  exact hcontinuous.eventually (isOpen_setOf_formClosure.mem_nhds hmem)

private theorem formClosure_map_equiv {ι E F : Type*} [Fintype ι]
    [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (equiv : E ≃ₗ[ℝ] F) (wrench : ι → E) (h : IsFormClosure wrench) :
    IsFormClosure (fun i => equiv (wrench i)) := by
  intro external
  obtain ⟨a, ha, hbalance⟩ := h (equiv.symm external)
  refine ⟨a, ha, ?_⟩
  have he := congrArg equiv.toLinearMap hbalance
  simpa only [Fintype.linearCombination_apply, map_sum, map_smul, map_neg,
    LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] using he

/-- Rescaling every moment by the same nonzero factor preserves form closure.
This permits first-order renormalization of a contact perturbation. -/
theorem formClosure_iff_scale_moments {ι : Type*} [Fintype ι]
    (wrench : ι → SpatialWrench) (scale : ℝ) (hne : scale ≠ 0) :
    IsFormClosure (fun i => ((wrench i).1, scale • (wrench i).2)) ↔
      IsFormClosure wrench := by
  let equiv : SpatialWrench ≃ₗ[ℝ] SpatialWrench :=
    { toFun := fun w => (w.1, scale • w.2)
      invFun := fun w => (w.1, scale⁻¹ • w.2)
      left_inv := fun w => by simp [smul_smul, inv_mul_cancel₀ hne]
      right_inv := fun w => by simp [smul_smul, mul_inv_cancel₀ hne]
      map_add' := fun x y => by simp [smul_add]
      map_smul' := fun c w => by simp [Prod.smul_mk, smul_smul, mul_comm] }
  change IsFormClosure (fun i => equiv (wrench i)) ↔ IsFormClosure wrench
  refine ⟨fun h => ?_, formClosure_map_equiv equiv wrench⟩
  simpa only [LinearEquiv.symm_apply_apply] using
    formClosure_map_equiv equiv.symm (fun i => equiv (wrench i)) h

/-- The perturbative seven-contact certificate. The physical moments may
vanish at the limiting configuration. It is enough for their rescaled
values to have the prescribed paired limit. -/
theorem eventually_formClosure_of_rescaled_pairedContact_limit
    (actual normalized : ℝ → PairedContactIndex → SpatialWrench) (scale : ℝ → ℝ)
    (force : Fin 3 ⊕ Unit → Vector 3) (moment : Fin 3 → Vector 3)
    (hforce : IsFormClosure force)
    (hmoment : Function.Surjective (Fintype.linearCombination ℝ moment))
    (hcontinuous : ContinuousAt normalized 0)
    (hstart : normalized 0 = pairedContactWrench force moment)
    (hscale : ∀ t, t ≠ 0 → scale t ≠ 0)
    (hrescale : ∀ t, t ≠ 0 →
      normalized t = fun i => ((actual t i).1, scale t • (actual t i).2)) :
    ∀ᶠ t in 𝓝[≠] (0 : ℝ), IsFormClosure (actual t) := by
  have hnear : ∀ᶠ t in 𝓝[≠] (0 : ℝ), IsFormClosure (normalized t) :=
    (eventually_formClosure_of_pairedContact_limit normalized force moment hforce
      hmoment hcontinuous hstart).filter_mono nhdsWithin_le_nhds
  filter_upwards [hnear, self_mem_nhdsWithin] with t ht hne
  have hne' : t ≠ 0 := hne
  rw [hrescale t hne'] at ht
  exact (formClosure_iff_scale_moments (actual t) (scale t) (hscale t hne')).mp ht

/-- First-order seven-contact result with explicit geometric hypotheses.
The forces converge to the four prescribed directions, the initial moments
vanish, and their derivatives give the opposite moment pairs. -/
theorem eventually_formClosure_of_paired_first_order_moments
    (actual : ℝ → PairedContactIndex → SpatialWrench)
    (force : Fin 3 ⊕ Unit → Vector 3) (moment : Fin 3 → Vector 3)
    (hforce : IsFormClosure force)
    (hmoment : Function.Surjective (Fintype.linearCombination ℝ moment))
    (hforceCont : ∀ i, ContinuousAt (fun t => (actual t i).1) 0)
    (hforceStart : ∀ i, (actual 0 i).1 = (pairedContactWrench force moment i).1)
    (hMomentZero : ∀ i, (actual 0 i).2 = 0)
    (hMomentRate : ∀ i, HasDerivAt (fun t => (actual t i).2)
      (pairedContactWrench force moment i).2 0) :
    ∀ᶠ t in 𝓝[≠] (0 : ℝ), IsFormClosure (actual t) := by
  let normalizeMoment (i : PairedContactIndex) :=
    Function.update (fun t : ℝ => t⁻¹ • (actual t i).2) 0 (pairedContactWrench force moment i).2
  let normalized (t : ℝ) (i : PairedContactIndex) := ((actual t i).1, normalizeMoment i t)
  have hnormalize (i : PairedContactIndex) : ContinuousAt (normalizeMoment i) 0 := by
    apply continuousAt_update_same.mpr
    simpa only [zero_add, hMomentZero, sub_zero] using (hMomentRate i).tendsto_slope_zero
  apply eventually_formClosure_of_rescaled_pairedContact_limit actual normalized
    (fun t => t⁻¹) force moment hforce hmoment
  · exact continuousAt_pi.mpr fun i => (hforceCont i).prodMk (hnormalize i)
  · funext i
    refine Prod.ext ?_ ?_
    · exact hforceStart i
    · simp [normalized, normalizeMoment]
  · exact fun _ ht => inv_ne_zero ht
  · intro t ht
    funext i
    refine Prod.ext rfl ?_
    simp [normalized, normalizeMoment, ht]

end LeanSolid.RigidBody.Grasping
