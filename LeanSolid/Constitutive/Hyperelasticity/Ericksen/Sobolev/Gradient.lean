module

public import LeanSolid.Constitutive.Hyperelasticity.Ericksen.Sobolev.Definitions

/-! Local weak gradients and the integrability of the two polynomial stresses. -/

@[expose] public section

noncomputable section
namespace LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen

open LeanSolid.Math LeanSolid.ContinuumMechanics
open LeanSolid.ContinuumMechanics.Hyperelasticity
open MeasureTheory TopologicalSpace Filter Set
open scoped ContDiff Distributions Matrix Matrix.Norms.Operator NNReal Topology

/-- Replacing a stress by an almost-everywhere equal representative preserves balance. -/
theorem weak_balance_congr_ae {D : Set V} {A B : V → Mat}
    (he : A =ᵐ[volume.restrict D] B) :
    IsWeakBalanceOn D A ↔ IsWeakBalanceOn D B := by
  have transfer {S T : V → Mat} (hst : S =ᵐ[volume.restrict D] T)
      (hb : IsWeakBalanceOn D S) : IsWeakBalanceOn D T := by
    obtain ⟨ho, hi, ht⟩ := hb
    refine ⟨ho, fun i j => LocallyIntegrableOn.congr (hst.mono fun _ h => congrArg (fun C => C i j) h)
      (hi i j), fun v => ?_⟩
    rw [← ht v]
    exact integral_congr_ae (hst.mono fun _ h => by simp only [h])
  exact ⟨transfer he, transfer he.symm⟩

/-- A classical gradient on an open domain also represents the weak gradient. -/
theorem hasSobolevGradientOn_of_contDiffOn {D : Set V} {χ : V → V}
    (ho : IsOpen D) (hχ : ContDiffOn ℝ 1 χ D) :
    HasSobolevGradientOn D χ (deformationGradient χ) := by
  refine ⟨ho, fun i => ?_⟩
  have hi := contDiffOn_pi.mp hχ i
  have hF : ContinuousOn (deformationGradient χ) D :=
    (deformationGradient_contDiffOn_succ (n := 0) ho (by simpa using hχ)).continuousOn
  refine ⟨ho, hi.continuousOn.locallyIntegrableOn ho.measurableSet,
    weak_stress_locallyIntegrable ho hF i, fun j v => ?_⟩
  let w : 𝓓^{1}(⟨D, ho⟩, ℝ) := ⟨v, v.contDiff.of_le (by simp), v.hasCompactSupport, v.tsupport_subset⟩
  exact integral_mul_partial_test_on hi w j

/-- The distributional identities determine every gradient entry almost everywhere. -/
theorem sobolev_gradient_unique_ae {D : Set V} {χ ξ : V → V} {F G : V → Mat}
    (hχ : HasSobolevGradientOn D χ F) (hξ : HasSobolevGradientOn D ξ G)
    (he : χ =ᵐ[volume.restrict D] ξ) :
    F =ᵐ[volume.restrict D] G := by
  have ho := hχ.1
  have he' (i j : Fin 3) : (fun x => F x i j) =ᵐ[volume.restrict D] (fun x => G x i j) := by
    obtain ⟨_, _, hi, htest⟩ := hχ.2 i
    obtain ⟨_, _, hi', htest'⟩ := hξ.2 i
    have hz : ∀ᵐ x ∂(volume : Measure V), x ∈ D → F x i j - G x i j = 0 := by
      apply ho.ae_eq_zero_of_integral_contDiff_smul_eq_zero ((hi j).sub (hi' j))
      intro g hg hgc hgs
      let v : 𝓓(⟨D, ho⟩, ℝ) := ⟨g, hg, hgc, hgs⟩
      have hfi := (v.integrable_smul (hi j)).mono_measure
        (Measure.restrict_le_self (μ := volume) (s := D))
      have hgi := (v.integrable_smul (hi' j)).mono_measure
        (Measure.restrict_le_self (μ := volume) (s := D))
      have hu : (∫ x in D, χ x i * partialDeriv v j x) =
          ∫ x in D, ξ x i * partialDeriv v j x :=
        integral_congr_ae (he.mono fun _ h => by simp only [h])
      rw [htest j v, htest' j v] at hu
      change (∫ x, v x • (F x i j - G x i j)) = 0
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := D) (fun x hx => ?_)]
      · simp_rw [smul_sub]
        rw [integral_sub hfi hgi, sub_eq_zero]
        simpa only [smul_eq_mul, mul_comm] using neg_injective hu
      · simp only [v.zero_on_compl hx, Pi.zero_apply, zero_smul]
    exact ((ae_restrict_iff' ho.measurableSet).2 hz).mono fun _ h => sub_eq_zero.mp h
  filter_upwards [ae_all_iff.2 fun i => ae_all_iff.2 (he' i)] with x h
  exact Matrix.ext h

/-- The two polynomial tests yield linear and cubic stresses at every gradient matrix. -/
theorem sobolev_test_stresses (F : V → Mat) :
    sobolevPiolaField (fun q => q 0) F = (fun X => (2 : ℝ) • F X) ∧
      sobolevPiolaField (fun q => (q 0)^2 / 2) F =
        (fun X => (2 * invariant₁ (rightCauchyGreen (F X))) • F X) := by
  have h {φ : ℝ → ℝ} (d : ℝ → ℝ) (hd : ∀ t, HasDerivAt φ (d t) t) (X : V) :
      sobolevPiolaField (fun q => φ (q 0)) F X =
        (2 * d (invariant₁ (rightCauchyGreen (F X)))) • F X := by
    let χ (Y : V) := (F X).mulVec Y
    have hg : deformationGradient χ 0 = F X :=
      gradient_of_affine_on isOpen_univ (b := 0) (fun Y _ => (add_zero (χ Y)).symm) (Set.mem_univ _)
    have h := piola_first_law χ 0 (hd (stretchSq χ 0))
    rw [piolaField, stretchSq, hg, smul_smul] at h
    exact h
  constructor
  · funext X
    simpa only [id_eq, mul_one] using h (fun _ => 1) hasDerivAt_id X
  · funext X
    exact h (φ := fun t => t ^ 2 / 2) id (fun t => by
      convert ((hasDerivAt_id t).fun_pow 2).div_const 2 using 1 <;> simp [id]) X

/-- Balance for the first polynomial law is balance of the weak gradient itself. -/
theorem sobolev_first_test_iff {D : Set V} {F : V → Mat} :
    IsWeakBalanceOn D (sobolevPiolaField (fun q => q 0) F) ↔ IsWeakBalanceOn D F := by
  rw [(sobolev_test_stresses F).1]
  have htest (x : V) (v : V → V) :
      contract ((2 : ℝ) • F x) (deformationGradient v x) =
        2 * contract (F x) (deformationGradient v x) := contract_smul_left _ _ _
  have hl (i j : Fin 3) : LocallyIntegrableOn (fun x => ((2 : ℝ) • F x) i j) D volume ↔
      LocallyIntegrableOn (fun x => F x i j) D volume := by
    change LocallyIntegrableOn ((2 : ℝ) • fun x => F x i j) D volume ↔ _
    rw [locallyIntegrableOn_smul_iff]
    norm_num
  constructor
  · rintro ⟨ho, hi, ht⟩
    refine ⟨ho, fun i j => (hl i j).mp (hi i j), fun v => ?_⟩
    have h := ht v
    simp_rw [htest, integral_const_mul] at h
    exact (mul_eq_zero.mp h).resolve_left (by norm_num)
  · rintro ⟨ho, hi, ht⟩
    refine ⟨ho, fun i j => (hl i j).mpr (hi i j), fun v => ?_⟩
    simp_rw [htest, integral_const_mul, ht v, mul_zero]

/-- The cubic Piola test is locally integrable exactly when the entries have local third moments. -/
theorem sobolev_second_test_integrable_iff {D : Set V} {F : V → Mat}
    (ho : IsOpen D)
    (hF : ∀ i j, AEStronglyMeasurable (fun X => F X i j) (volume.restrict D)) :
    (∀ i j, LocallyIntegrableOn
      (fun X => sobolevPiolaField (fun q => (q 0)^2 / 2) F X i j) D volume) ↔
    ∀ i j, LocallyIntegrableOn (fun X => |F X i j| ^ 3) D volume := by
  let q (x : V) : ℝ := ∑ k : Fin 3, ∑ l : Fin 3, (F x k l)^2
  have hq (x : V) : invariant₁ (rightCauchyGreen (F x)) = q x := by
    unfold q
    rw [Finset.sum_comm]
    simp only [invariant₁, rightCauchyGreen, Matrix.trace, Matrix.diag_apply,
      Matrix.mul_apply, Matrix.transpose_apply, pow_two]
  have hn (x : V) : 0 ≤ q x :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [(sobolev_test_stresses F).2]
  simp_rw [hq, Matrix.smul_apply, smul_eq_mul]
  have hqmeas : AEStronglyMeasurable q (volume.restrict D) := by
    have hs {ι : Type} (s : Finset ι) (f : ι → V → ℝ)
        (hf : ∀ i ∈ s, AEStronglyMeasurable (f i) (volume.restrict D)) :
        AEStronglyMeasurable (fun x => ∑ i ∈ s, f i x) (volume.restrict D) := by
      classical
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        exact aestronglyMeasurable_const
      | insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        exact (hf a (Finset.mem_insert_self _ _)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
    exact hs _ _ fun k _ => hs _ _ fun l _ => (hF k l).pow 2
  constructor
  · intro H i j
    apply (locallyIntegrableOn_iff ho.isLocallyClosed).2
    intro K hKD hK
    apply Integrable.mono ((H i j).integrableOn_compact_subset hKD hK)
    · exact ((hF i j).norm.pow 3).mono_measure (Measure.restrict_mono hKD le_rfl)
    · refine Eventually.of_forall fun x => ?_
      have hle : (F x i j)^2 ≤ q x :=
        (Finset.single_le_sum (fun l _ => sq_nonneg (F x i l)) (Finset.mem_univ j)).trans
          (Finset.single_le_sum (fun k _ => Finset.sum_nonneg fun l _ => sq_nonneg (F x k l))
            (Finset.mem_univ i))
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg _) _), Real.norm_eq_abs,
        abs_mul, abs_of_nonneg (mul_nonneg (by norm_num) (hn x))]
      calc
        _ = (F x i j)^2 * |F x i j| := by rw [← sq_abs]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [hn x]) (abs_nonneg _)
  · intro H i j
    apply (locallyIntegrableOn_iff ho.isLocallyClosed).2
    intro K hKD hK
    have hi (k l : Fin 3) := (H k l).integrableOn_compact_subset hKD hK
    let B (x : V) := 2 * ∑ k : Fin 3, ∑ l : Fin 3, (|F x k l| ^ 3 + |F x i j| ^ 3)
    have hB : IntegrableOn B K volume :=
      (integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => (hi k l).add (hi i j)).const_mul 2
    apply Integrable.mono hB
    · exact ((hqmeas.const_mul 2).mul (hF i j)).mono_measure (Measure.restrict_mono hKD le_rfl)
    · refine Eventually.of_forall fun x => ?_
      have hBn : 0 ≤ B x := by
        exact mul_nonneg (by norm_num)
          (Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ =>
            add_nonneg (pow_nonneg (abs_nonneg _) _) (pow_nonneg (abs_nonneg _) _))
      change ‖2 * q x * F x i j‖ ≤ ‖B x‖
      simp only [Real.norm_eq_abs]
      rw [abs_of_nonneg hBn, abs_mul,
        abs_of_nonneg (mul_nonneg (by norm_num) (hn x)), mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      unfold q
      simp only [Finset.sum_mul]
      refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => ?_
      rw [← sq_abs]
      let a := |F x k l|
      let b := |F x i j|
      change a^2 * b ≤ a^3 + b^3
      have ha : 0 ≤ a := abs_nonneg _
      have hb : 0 ≤ b := abs_nonneg _
      rcases le_total a b with h | h
      · have hh := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha h 2) hb
        nlinarith [pow_nonneg ha 3]
      · have hh := mul_le_mul_of_nonneg_left h (sq_nonneg a)
        nlinarith [pow_nonneg hb 3]

end LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen
end
