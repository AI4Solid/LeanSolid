module

public import LeanSolid.Constitutive.Hyperelasticity.Ericksen.Weak
public import LeanSolid.Math.GaussBoundary
public import LeanSolid.ContinuumMechanics.Statics
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! Surface virtual work and the Ericksen classification. -/

@[expose] public section

noncomputable section
namespace LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen

open LeanSolid.Math LeanSolid.ContinuumMechanics
open LeanSolid.ContinuumMechanics.Hyperelasticity
open Spatial Spatial.Representation.Finite
open MeasureTheory Set TopologicalSpace Filter
open scoped ContDiff Distributions Matrix Matrix.Norms.Operator Topology

/-- Virtual work without body force for stress S on D, traction t on its frontier and surface
measure s. Tests are `C¹` with compact support in space and need not vanish on the frontier.
Stress and traction refer to the same configuration as D. -/
def IsSurfaceTractionBalanceOn (D : Set V) (s : Measure V)
    (S : V → Mat) (t : V → V) : Prop :=
  (∀ i j, IntegrableOn (fun x => S x i j) D volume) ∧
  (∀ i, IntegrableOn (fun x => t x i) (frontier D) s) ∧
  ∀ v : V → V, ContDiff ℝ 1 v → HasCompactSupport v →
    (∫ x in D, contract (S x) (deformationGradient v x)) =
      ∫ x in frontier D, t x ⬝ᵥ v x ∂s

/-- Interior tests annihilate the surface work without any boundary geometry. -/
theorem weak_balance_of_surface_traction_balance {D : Set V} {s : Measure V}
    {S : V → Mat} {t : V → V} (ho : IsOpen D)
    (h : IsSurfaceTractionBalanceOn D s S t) :
    IsWeakBalanceOn D S := by
  obtain ⟨hS, _, hwork⟩ := h
  refine ⟨ho, fun i j => (hS i j).locallyIntegrableOn, fun v => ?_⟩
  rw [hwork v (v.contDiff.of_le (by simp)) v.hasCompactSupport]
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro x hx
  have hnot : x ∉ D := (ho.frontier_eq ▸ hx).2
  simp [v.zero_on_compl (show x ∈ Dᶜ from hnot)]

/-- For a continuously differentiable stress, surface work implies pointwise zero body force. -/
theorem zero_divergence_of_surface_traction_balance {D : Set V} {s : Measure V}
    {S : V → Mat} {t : V → V} (ho : IsOpen D) (hS : ContDiffOn ℝ 1 S D)
    (h : IsSurfaceTractionBalanceOn D s S t) :
    IsTensorDivergenceBalancedOn D S 0 := by
  exact (weak_balance_iff_reference_equilibrium ho hS).mp
    (weak_balance_of_surface_traction_balance ho h)

private theorem integrable_continuous_mul_normal {D : Set V} {s : Measure V}
    (hb : Bornology.IsBounded D) (L : GaussBoundary D s)
    {f : V → ℝ} (hf : Continuous f) (j : Fin 3) :
    IntegrableOn (fun x => f x * L.normal x j) (frontier D) s := by
  let := L.finite
  have hcompact : IntegrableOn f (frontier D) (s.restrict (frontier D)) :=
    (hf.continuousOn.integrableOn_compact hb.isCompact_closure).mono_set frontier_subset_closure
  have hi : IntegrableOn f (frontier D) s := by
    simpa only [IntegrableOn, Measure.restrict_restrict measurableSet_frontier, inter_self]
      using hcompact
  refine hi.norm.mono' (hf.aestronglyMeasurable.mul (L.measurableNormal j)) ?_
  filter_upwards [L.boundedNormal j] with x hx
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) hx

private theorem surface_work_of_zero_divergence {D : Set V} {s : Measure V}
    {E : V → Mat} (hb : Bornology.IsBounded D) (L : GaussBoundary D s)
    (hE : ContDiff ℝ 1 E) (hdiv : ∀ x ∈ D, tensorDivergence E x = 0) :
    IsSurfaceTractionBalanceOn D s E (fun x => nominalTraction (E x) (L.normal x)) := by
  have entry_smooth (i j : Fin 3) : ContDiff ℝ 1 (fun x => E x i j) :=
    (Spatial.Reconstruction.entry i j).contDiff.comp hE
  have bulk_integrable {f : V → ℝ} (hf : Continuous f) : IntegrableOn f D :=
    (hf.continuousOn.integrableOn_compact hb.isCompact_closure).mono_set subset_closure
  have partial_continuous {f : V → ℝ} (hf : ContDiff ℝ 1 f) (j : Fin 3) :
      Continuous (partialDeriv f j) :=
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  refine ⟨fun i j => bulk_integrable (entry_smooth i j).continuous, fun i => ?_, ?_⟩
  · change Integrable (fun x => ∑ j, E x i j * L.normal x j) (s.restrict (frontier D))
    exact integrable_finsetSum _ fun j _ =>
      integrable_continuous_mul_normal hb L (entry_smooth i j).continuous j
  intro v hv _
  have test_smooth (i : Fin 3) : ContDiff ℝ 1 (fun x => v x i) := contDiff_pi.mp hv i
  let bulk (i j : Fin 3) (x : V) := E x i j * partialDeriv (fun y => v y i) j x
  let boundary (i j : Fin 3) (x : V) := E x i j * v x i * L.normal x j
  have bulk_entry (i j : Fin 3) : IntegrableOn (bulk i j) D :=
    bulk_integrable ((entry_smooth i j).continuous.mul (partial_continuous (test_smooth i) j))
  have boundary_entry (i j : Fin 3) : IntegrableOn (boundary i j) (frontier D) s :=
    integrable_continuous_mul_normal hb L
      ((entry_smooth i j).continuous.mul (test_smooth i).continuous) j
  have row_balance (i : Fin 3) :
      (∑ j, ∫ x in D, bulk i j x) = ∑ j, ∫ x in frontier D, boundary i j x ∂s := by
    have divergence_entry (j : Fin 3) :
        IntegrableOn (fun x => partialDeriv (fun y => E y i j) j x * v x i) D :=
      bulk_integrable ((partial_continuous (entry_smooth i j) j).mul (test_smooth i).continuous)
    have divergence_sum :
        (∑ j, ∫ x in D, partialDeriv (fun y => E y i j) j x * v x i) = 0 := by
      rw [← integral_finsetSum _ (fun j _ => divergence_entry j)]
      apply setIntegral_eq_zero_of_forall_eq_zero
      intro x hx
      rw [← Finset.sum_mul]
      change tensorDivergence E x i * v x i = 0
      rw [hdiv x hx, Pi.zero_apply, zero_mul]
    have row_green := Finset.sum_congr (s₁ := Finset.univ) rfl
      (fun j _ => L.green hb j (entry_smooth i j) (test_smooth i))
    simpa only [Finset.sum_add_distrib, divergence_sum, zero_add] using row_green
  have boundary_form (x : V) :
      nominalTraction (E x) (L.normal x) ⬝ᵥ v x = ∑ i, ∑ j, boundary i j x := by
    simp only [nominalTraction, Matrix.mulVec, dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl fun j _ => by
      unfold boundary
      ring)
  simp_rw [boundary_form]
  change (∫ x in D, ∑ i, ∑ j, bulk i j x) = ∫ x in frontier D, ∑ i, ∑ j, boundary i j x ∂s
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => bulk_entry i j),
    integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => boundary_entry i j)]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => bulk_entry i j),
    integral_finsetSum _ (fun j _ => boundary_entry i j)]
  exact row_balance i

/-- A continuously differentiable stress extension determines its boundary traction almost everywhere. -/
theorem surface_traction_balance_iff_of_c1_extension {D : Set V} {s : Measure V}
    {S E : V → Mat} {t : V → V} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (L : GaussBoundary D s) (hE : ContDiff ℝ 1 E) (he : Set.EqOn S E D) :
    IsSurfaceTractionBalanceOn D s S t ↔
      IsWeakBalanceOn D S ∧
        t =ᵐ[s.restrict (frontier D)] (fun x => nominalTraction (E x) (L.normal x)) := by
  let T : V → V := fun x => nominalTraction (E x) (L.normal x)
  have work_interior (v : V → V) :
      (∫ x in D, contract (S x) (deformationGradient v x)) =
        ∫ x in D, contract (E x) (deformationGradient v x) :=
    setIntegral_congr_fun ho.measurableSet fun x hx => by rw [he hx]
  have work_trace (hs : IsWeakBalanceOn D S) : IsSurfaceTractionBalanceOn D s S T := by
    have hdiv := (weak_balance_iff_reference_equilibrium ho hE.contDiffOn).mp
      ((weak_balance_congr he).mp hs)
    have hT := surface_work_of_zero_divergence hb L hE fun x hx => by
      simpa only [Pi.zero_apply, add_zero] using hdiv.2.2 x hx
    refine ⟨fun i j => ?_, hT.2.1, fun v hv hc => (work_interior v).trans (hT.2.2 v hv hc)⟩
    exact (integrableOn_congr_fun
      (fun x hx => congrArg (fun M : Mat => M i j) (he hx)) ho.measurableSet).mpr (hT.1 i j)
  change IsSurfaceTractionBalanceOn D s S t ↔
    IsWeakBalanceOn D S ∧ t =ᵐ[s.restrict (frontier D)] T
  constructor
  · intro h
    have hs := weak_balance_of_surface_traction_balance ho h
    have hT := work_trace hs
    have component (i : Fin 3) :
        (fun x => t x i) =ᵐ[s.restrict (frontier D)] (fun x => T x i) := by
      apply ae_eq_of_integral_contDiff_smul_eq
        (h.2.1 i).locallyIntegrable (hT.2.1 i).locallyIntegrable
      intro g hg hgc
      let v : V → V := fun x => Pi.single i (g x)
      have hv : ContDiff ℝ 1 v := contDiff_pi.mpr fun j => by
        by_cases hji : i = j
        · subst j
          simpa [v] using hg.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
        · simpa [v, Pi.single_eq_of_ne (Ne.symm hji)] using (contDiff_const (c := (0 : ℝ)))
      have hsupp : tsupport v ⊆ tsupport g := tsupport_comp_subset (by simp) g
      have hvc : HasCompactSupport v := hgc.isCompact.of_isClosed_subset isClosed_closure hsupp
      simpa [v, dotProduct_single, mul_comm] using (h.2.2 v hv hvc).symm.trans (hT.2.2 v hv hvc)
    exact ⟨hs, (ae_all_iff.mpr component).mono fun _ hx => funext hx⟩
  · rintro ⟨hs, ht⟩
    have hT := work_trace hs
    refine ⟨hT.1, fun i => ?_, fun v hv hc => (hT.2.2 v hv hc).trans ?_⟩
    · exact (integrableOn_congr_fun_ae (ht.mono fun _ hx => congrFun hx i)).mpr (hT.2.1 i)
    · exact integral_congr_ae (ht.mono fun x hx => congrArg (fun u => u ⬝ᵥ v x) hx.symm)

/-- An affine placement supplies a constant Piola stress extension for each law. -/
theorem affine_piola_surface_traction_balance_iff {Ω : Set V} {s : Measure V}
    {χ t : V → V} {A : Mat} {b : V} (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (L : GaussBoundary Ω s) (ha : ∀ X ∈ Ω, χ X = A.mulVec X + b) (W : V → ℝ) :
    IsSurfaceTractionBalanceOn Ω s (piolaField W χ) t ↔
      t =ᵐ[s.restrict (frontier Ω)]
        (fun X => nominalTraction (firstPiolaStress (storedEnergy W) A) (L.normal X)) := by
  let P : Mat := firstPiolaStress (storedEnergy W) A
  have he : Set.EqOn (piolaField W χ) (fun _ => P) Ω := fun X hx => by
    rw [piolaField, gradient_of_affine_on ho ha hx]
  have hw : IsWeakBalanceOn Ω (piolaField W χ) := weak_balance_of_constant_on ho he
  exact (surface_traction_balance_iff_of_c1_extension ho hb L contDiff_const he).trans
    ⟨fun h => h.2, fun ht => ⟨hw, ht⟩⟩

/-- On a bounded body with Gauss data, affine placements are exactly those sustained by a surface traction for each law. -/
theorem surface_traction_universal_c2_iff_affine {Ω : Set V} {s : Measure V}
    {χ : V → V} (hΩ : IsBody Ω) (hb : Bornology.IsBounded Ω)
    (L : GaussBoundary Ω s) (hχ : IsDeformationC1On Ω χ) :
    (∀ W : V → ℝ, MaterialLaw 2 W →
      ∃ t : V → V, IsSurfaceTractionBalanceOn Ω s (piolaField W χ) t) ↔
      IsAffineOn Ω χ := by
  constructor
  · intro h
    apply (weak_universal_c2_iff_affine hΩ hχ).mp
    intro W hw
    obtain ⟨t, ht⟩ := h W hw
    exact weak_balance_of_surface_traction_balance hΩ.1 ht
  · rintro ⟨A, b, _, ha⟩ W _
    let t : V → V := fun X =>
      nominalTraction (firstPiolaStress (storedEnergy W) A) (L.normal X)
    exact ⟨t, (affine_piola_surface_traction_balance_iff hΩ.1 hb L ha W).mpr EventuallyEq.rfl⟩

namespace Spatial

/-- Surface work on the current body yields reference universality through weak Piola transport. -/
theorem affine_of_spatial_surface_tractions_c2 {Ω : Set V} {s : Measure V}
    {χ ψ : V → V} (hΩ : IsBody Ω) (hχ : IsDeformationC1On Ω χ)
    (hp : IsInverseChartC1 Ω χ ψ)
    (h : ∀ W : V → ℝ, SpatialLaw 2 W →
      ∃ t : V → V, IsSurfaceTractionBalanceOn (χ '' Ω) s
        (spatialStress W (spatialMetric ψ)) t) :
    IsAffineOn Ω χ := by
  apply (weak_universal_c2_iff_affine hΩ hχ).mp
  apply (weak_universal_c2_iff_spatial_of_chart_c1 hχ hp).mpr
  intro W hw
  obtain ⟨t, ht⟩ := h W hw
  exact weak_balance_of_surface_traction_balance hp.2.1 ht

end Spatial

/-- All prescribed tractions must agree with the normal stress of the same affine gradient. -/
theorem prescribed_surface_tractions_iff_affine {Ω : Set V} {s : Measure V}
    {χ : V → V} (hΩ : IsBody Ω) (hb : Bornology.IsBounded Ω)
    (L : GaussBoundary Ω s) (hχ : IsDeformationC1On Ω χ) (t : (V → ℝ) → V → V) :
    (∀ W : V → ℝ, MaterialLaw 2 W →
      IsSurfaceTractionBalanceOn Ω s (piolaField W χ) (t W)) ↔
    ∃ (A : Mat) (b : V), 0 < jacobian A ∧
      (∀ X ∈ Ω, χ X = A.mulVec X + b) ∧
      ∀ W : V → ℝ, MaterialLaw 2 W →
        t W =ᵐ[s.restrict (frontier Ω)]
          (fun X => nominalTraction (firstPiolaStress (storedEnergy W) A) (L.normal X)) := by
  constructor
  · intro h
    obtain ⟨A, b, hA, ha⟩ := (surface_traction_universal_c2_iff_affine hΩ hb L hχ).mp
      (fun W hw => ⟨t W, h W hw⟩)
    exact ⟨A, b, hA, ha, fun W hw =>
      (affine_piola_surface_traction_balance_iff hΩ.1 hb L ha W).mp (h W hw)⟩
  · rintro ⟨A, b, _, ha, ht⟩ W hw
    exact (affine_piola_surface_traction_balance_iff hΩ.1 hb L ha W).mpr (ht W hw)

/-- A compatible orientation-preserving matrix gives a common placement for the entire load family. -/
theorem exists_deformation_for_prescribed_surface_tractions_iff {Ω : Set V}
    {s : Measure V} (hΩ : IsBody Ω) (hb : Bornology.IsBounded Ω)
    (L : GaussBoundary Ω s) (t : (V → ℝ) → V → V) :
    (∃ χ : V → V, IsDeformationC1On Ω χ ∧
      ∀ W : V → ℝ, MaterialLaw 2 W →
        IsSurfaceTractionBalanceOn Ω s (piolaField W χ) (t W)) ↔
    ∃ A : Mat, 0 < jacobian A ∧ ∀ W : V → ℝ, MaterialLaw 2 W →
      t W =ᵐ[s.restrict (frontier Ω)]
        (fun X => nominalTraction (firstPiolaStress (storedEnergy W) A) (L.normal X)) := by
  constructor
  · rintro ⟨χ, hχ, ht⟩
    obtain ⟨A, _, hA, _, hmatch⟩ := (prescribed_surface_tractions_iff_affine hΩ hb L hχ t).mp ht
    exact ⟨A, hA, hmatch⟩
  · rintro ⟨A, hA, hmatch⟩
    have hlin : ContDiff ℝ 1 A.mulVec := A.toLin'.toContinuousLinearMap.contDiff
    have ha : ∀ X ∈ Ω, A.mulVec X = A.mulVec X + (0 : V) := fun _ _ => (add_zero _).symm
    have hχ : IsDeformationC1On Ω A.mulVec := by
      refine ⟨hlin.contDiffOn, fun X hx => ?_⟩
      rwa [gradient_of_affine_on hΩ.1 ha hx]
    exact ⟨A.mulVec, hχ, (prescribed_surface_tractions_iff_affine hΩ hb L hχ t).mpr
      ⟨A, 0, hA, ha, hmatch⟩⟩

/-- The identity cannot be in free-boundary equilibrium for the first invariant law on a nonempty body. -/
theorem identity_trace_test_not_zero_surface_traction {Ω : Set V} {s : Measure V}
    (hΩ : IsBody Ω) (hb : Bornology.IsBounded Ω) (L : GaussBoundary Ω s) :
    ¬ IsSurfaceTractionBalanceOn Ω s
      (piolaField (fun q => q 0) (id : V → V)) 0 := by
  intro h
  have ha : ∀ X ∈ Ω, (id : V → V) X = (1 : Mat).mulVec X + (0 : V) := fun X _ => by simp
  have ht := (affine_piola_surface_traction_balance_iff hΩ.1 hb L ha (fun q => q 0)).mp h
  have hP : firstPiolaStress (storedEnergy (fun q => q 0)) (1 : Mat) = (2 : ℝ) • (1 : Mat) := by
    simpa only [piolaField, deformationGradient_id, one_smul, id_eq] using
      (piola_first_law (id : V → V) (0 : V) (hasDerivAt_id _))
  have hnormal : (fun x => L.normal x (0 : Fin 3)) =ᵐ[s.restrict (frontier Ω)] 0 := by
    filter_upwards [ht] with x hx
    have hzero := congrFun hx (0 : Fin 3)
    simp only [hP, nominalTraction, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply,
      smul_eq_mul, Pi.zero_apply] at hzero
    exact (mul_eq_zero.mp hzero.symm).resolve_left (by norm_num)
  have hflux : (∫ x in frontier Ω, x 0 * L.normal x 0 ∂s) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hnormal] with x hx
    change L.normal x 0 = 0 at hx
    change x 0 * L.normal x 0 = 0
    rw [hx, mul_zero]
  have hg := L.gauss 0 (fun x : V => x 0) (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 0)
  rw [Spatial.Classification.partial_coordinate 0 0, ite_eq_left rfl, hflux, setIntegral_const,
    smul_eq_mul, mul_one] at hg
  have hpos : 0 < (volume : Measure V).real Ω :=
    ENNReal.toReal_pos (hΩ.1.measure_pos volume hΩ.2.nonempty).ne'
      (hb.measure_lt_top (μ := volume)).ne
  exact hpos.ne' hg

end LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen
end
