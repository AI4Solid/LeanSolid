module

public import LeanSolid.Elastostatics.StrongEquilibrium

/-! Mixed equilibrium from the full normal traction of a classical stress.
A zero trace annihilates reaction work even without a mixed density theorem. -/

@[expose] public section
open MeasureTheory Set LeanSolid.Math
open scoped Matrix
noncomputable section
namespace LeanSolid.Elastostatics.Sobolev.Domain
open VirtualWork
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {Ω : Set (Vector n)} {s : Measure (Vector n)}
  {L : GaussBoundary Ω s} {Γ : Set (Vector n)}
  {σ : Vector n → Tensor n} {b : VectorL2 Ω}
  {t : VirtualWork.Field n (s.restrict (frontier Ω))}

/-- The stress also determines the reaction on the supported boundary. -/
theorem CauchyState.full_traction (H : CauchyState L Γ σ b t) (hb : Bornology.IsBounded Ω) :
    ∃ q : VirtualWork.Field n (s.restrict (frontier Ω)), CauchyState L univ σ b q := by
  let := L.finite
  have hi (i : Fin n) : MemLp (fun x => (σ x *ᵥ L.normal x) i) 2 (s.restrict (frontier Ω)) := by
    change MemLp (fun x => ∑ j, σ x i j * L.normal x j) _ _
    refine memLp_finsetSum Finset.univ fun j _ => ?_
    obtain ⟨M, hM⟩ := hb.isCompact_closure.exists_bound_of_continuousOn
      (H.smooth i j).continuous.continuousOn
    refine MemLp.of_bound ((H.smooth i j).continuous.aestronglyMeasurable.mul
      (L.measurableNormal j)) M ?_
    filter_upwards [L.boundedNormal j, ae_restrict_mem measurableSet_frontier] with x hx hy
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hx).trans (hM x (frontier_subset_closure hy))
  refine ⟨WithLp.toLp 2 (fun i => (hi i).toLp _), H.smooth, H.symmetric, H.balance, ?_⟩
  intro i
  filter_upwards [(hi i).coeFn_toLp] with x hx
  exact fun _ => hx.symm

variable {hb : Bornology.IsBounded Ω} {V : Submodule ℝ (H1 hb)}
  {C : TensorField n (volume.restrict Ω)} {u : V}

/-- Homogeneous displacement at the supported points, expressed solely by trace values. -/
def Supported (τ : BoundaryTrace hb s) (Γ : Set (Vector n)) (v : H1 hb) : Prop :=
  ∀ i, ∀ᵐ x ∂s.restrict (frontier Ω), x ∉ Γ → τ.toMap v i x = 0

/-- Transfer from all variations to a common subspace whose traces vanish off Γ. -/
theorem CauchyState.weak_of_supported (H : CauchyState L Γ σ b t)
    (hc : RepresentsStress C V u σ) (τ : BoundaryTrace hb s)
    (hz : ∀ w : V, Supported τ Γ w.val) :
    IsWeakSolution (internal C (strainOn V))
      (load (displacementOn V) (τ.toMap.comp V.subtypeL) b t) u := by
  let W := (⊤ : Submodule ℝ (H1 hb))
  let lift : V → W := fun w => ⟨w.val, trivial⟩
  obtain ⟨q, Hq⟩ := H.full_traction hb
  have he (p : Pair n) (w : V) : strainOn W p (lift w) = strainOn V p w := rfl
  have hp (p : Pair n) : stress C (strainOn W) p (lift u) = stress C (strainOn V) p u := by
    simp only [stress, sum_apply, ContinuousLinearMap.comp_apply, he]
  have hu : RepresentsStress C W (lift u) σ := by
    intro i j
    rw [hp]
    exact hc i j
  intro w
  have hall := Hq.weak hu τ (dense_free_tests hb s) (lift w)
  have hwork : internal C (strainOn W) (lift u) (lift w) = internal C (strainOn V) u w := by
    simp only [internal, sum_apply, ContinuousLinearMap.bilinearComp_apply, hp, he]
  rw [hwork] at hall
  refine hall.trans ?_
  simp only [load, add_apply, work_eq, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply]
  apply congrArg₂ (· + ·)
  · exact Finset.sum_congr rfl fun _ _ => integral_congr_ae (Filter.Eventually.of_forall fun _ => rfl)
  · refine Finset.sum_congr rfl fun i _ => integral_congr_ae ?_
    filter_upwards [H.traction i, Hq.traction i, hz w i] with x hx hq hw
    change τ.toMap w.val i x * q i x = τ.toMap w.val i x * t i x
    by_cases h : x ∈ Γ
    · rw [← hq trivial, hx h]
    · rw [hw h, zero_mul, zero_mul]

end LeanSolid.Elastostatics.Sobolev.Domain
