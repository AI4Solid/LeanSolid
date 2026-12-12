module

public import LeanSolid.Elastostatics.Eshelby.RegionEnergy
import Mathlib.Tactic.Ring

/-! # Reciprocal boundary work for finite-volume inclusions -/

@[expose] public section
namespace LeanSolid.Elastostatics.Eshelby
open LeanSolid.Math MeasureTheory Sobolev
open scoped InnerProductSpace

variable {Ω s : Set (Vector 3)} (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
  (hs : MeasurableSet s) (hf : volume s ≠ ⊤) (lam mu : ℝ)

/-- Homogeneous elastic work restricted to the enclosing body. -/
noncomputable def enclosingWork (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (lam mu : ℝ) : G 3 →L[ℝ] G 3 →L[ℝ] ℝ :=
  bodyLameForm ho hb (continuousOn_const (c := lam)) (continuousOn_const (c := mu))

private theorem local_pair (c : ℝ) (f g : L2 3)
    (hg : ∀ᵐ x ∂volume.restrict Ωᶜ, g x = 0) (h : MeasurableSet Ω) :
    (∫ x in Ω, c * f x * g x) = c * ⟪f, g⟫_ℝ := by
  rw [← integral_indicator h, L2.inner_def, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [(ae_restrict_iff' h.compl).mp hg] with x hx
  by_cases hm : x ∈ Ω
  · simp only [Set.indicator_of_mem hm, Real.inner_apply]
    ring
  · simp [Set.indicator_of_notMem hm, hx hm]

theorem enclosingWork_zeroTrace (U : G 3) (V : H10 Ω) :
    enclosingWork ho hb lam mu U V = lameForm strain div mu lam U V := by
  rw [enclosingWork, bodyLameForm_apply, lameForm_apply,
    local_pair lam _ _ (div_ae_zero_compl ho.measurableSet V.property) ho.measurableSet]
  simp only [PiLp.inner_apply, local_pair mu _ _
    (strain_ae_zero_compl ho.measurableSet V.property _ _) ho.measurableSet,
    ← Finset.mul_sum]
  ring

theorem enclosingWork_comm (U V : G 3) :
    enclosingWork ho hb lam mu U V = enclosingWork ho hb lam mu V U := by
  rw [enclosingWork, bodyLameForm_apply, bodyLameForm_apply]
  simp only [mul_assoc, mul_comm (div U _) (div V _),
    mul_comm (strain U _ _ _) (strain V _ _ _)]

/-- Green's formula for the traction of a displacement with a uniform
transformation strain supported in the enclosed set. -/
noncomputable def inclusionTraction (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hs : MeasurableSet s) (hf : volume s ≠ ⊤) (lam mu : ℝ)
    (ε : Tensor 3) (U : G 3) : G 3 →L[ℝ] ℝ :=
  enclosingWork ho hb lam mu U - constantStressWorkOn s hs hf (LinearElasticity.stress lam mu ε)

theorem inclusionTraction_zeroTrace (ε : Tensor 3) (he : ε.transpose = ε)
    (hm : mu ≠ 0) (hl : lam + 2 * mu ≠ 0) (V : H10 Ω) :
    inclusionTraction ho hb hs hf lam mu ε
      (fourierRegionEigenstrainDisplacement hs hf lam mu ε hm hl) V = 0 := by
  rw [inclusionTraction, sub_apply, enclosingWork_zeroTrace, sub_eq_zero]
  exact fourierRegionEigenstrainDisplacement_equilibrium hs hf lam mu ε he hm hl
    ⟨V, H10_mono (Set.subset_univ _) V.property⟩

private theorem work_congr (T : G 3 →L[ℝ] ℝ) (hT : ∀ V : H10 Ω, T V = 0)
    {X Y : G 3} (h : X - Y ∈ H10 Ω) : T X = T Y := by
  rw [← sub_eq_zero, ← map_sub]
  exact hT ⟨_, h⟩

/-- Equations (2.22)–(2.23) with weak tractions. Both boundary displacements
can be evaluated using arbitrary lifts of their traces. The enclosing body
drops out of the result. -/
theorem regionBettiInteraction (ε : Tensor 3) (he : ε.transpose = ε)
    (hm : mu ≠ 0) (hl : lam + 2 * mu ≠ 0) (B X Y : G 3)
    (hB : ∀ V : H10 Ω, enclosingWork ho hb lam mu B V = 0)
    (hX : X - B ∈ H10 Ω)
    (hY : Y - (fourierRegionEigenstrainDisplacement hs hf lam mu ε hm hl : G 3) ∈ H10 Ω)
    (hsub : s ⊆ Ω) :
    let U := fourierRegionEigenstrainDisplacement hs hf lam mu ε hm hl
    inclusionTraction ho hb hs hf lam mu ε U X - enclosingWork ho hb lam mu B Y =
      -(∫ x in Ω ∩ s, contract (LinearElasticity.stress lam mu (weakStrainTensor B x)) ε) := by
  intro U
  rw [work_congr _ (inclusionTraction_zeroTrace ho hb hs hf lam mu ε he hm hl) hX,
    work_congr _ hB hY, Set.inter_eq_self_of_subset_right hsub,
    inclusionTraction, sub_apply, enclosingWork_comm ho hb lam mu _ B,
    constantStressWorkOn_apply]
  change enclosingWork ho hb lam mu B U -
    (∫ x in s, contract (LinearElasticity.stress lam mu ε) (weakStrainTensor B x)) -
    enclosingWork ho hb lam mu B U = _
  simp_rw [LinearElasticity.stress_contract_comm lam mu ε]
  ring

/-- The reciprocal work is exactly the increment of the renormalized
potential relative to the unloaded inclusion. -/
theorem regionPotential_eq_reciprocalWork (ε : Tensor 3) (he : ε.transpose = ε)
    (hm : mu ≠ 0) (hl : lam + 2 * mu ≠ 0) (B : G 3)
    (hB : ∀ V : H10 Ω, enclosingWork ho hb lam mu B V = 0) (hsub : s ⊆ Ω) :
    let U := fourierRegionEigenstrainDisplacement hs hf lam mu ε hm hl
    regionBackgroundStressPotential s lam mu ε (weakStrainTensor B) U -
        regionStoredEnergy s lam mu ε U =
      inclusionTraction ho hb hs hf lam mu ε U B - enclosingWork ho hb lam mu B U := by
  intro U
  have hi : IntegrableOn (fun x =>
      contract (LinearElasticity.stress lam mu (weakStrainTensor B x)) ε) s := by
    simp_rw [LinearElasticity.stress_contract_comm lam mu _ ε]
    unfold contract weakStrainTensor
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      (integrableOn_Lp_of_measure_ne_top (strain B i j) (by norm_num) hf).const_mul _
  rw [regionBackgroundStressPotential_eq s hs hf lam mu ε _ U hi,
    regionBettiInteraction ho hb hs hf lam mu ε he hm hl B B U hB
      (by simp) (by simp [U]) hsub, Set.inter_eq_self_of_subset_right hsub]
  ring

end LeanSolid.Elastostatics.Eshelby
