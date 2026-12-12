module

public import LeanSolid.Elastostatics.Eshelby.SectionFlux
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Ring

/-! # Classical enclosing flux for a current with a singular interior -/

@[expose] public section
namespace LeanSolid.Elastostatics.Eshelby
open LeanSolid.Math LeanSolid.ContinuumMechanics MeasureTheory Filter
open scoped Topology

variable {Ω s : Set (Vector 3)}

/-- Projected flux depends only on exterior values, since each endpoint
of a nonempty open section lies outside the open intervals of that line. -/
theorem AxialSections.flux_congr (S : AxialSections Ω) {u v : Vector 3 → Vector 3}
    (h : Set.EqOn u v Ωᶜ) : S.flux u = S.flux v := by
  unfold flux
  refine Finset.sum_congr rfl fun i _ => integral_congr_ae ?_
  filter_upwards [S.valid i] with y hy
  refine Finset.sum_congr rfl fun p hp => ?_
  rcases (hy.2.1 p hp).eq_or_lt with he | he
  · simp [he]
  have hn (r : ℝ) (hr : r ∈ Set.Icc p.1 p.2) (hr' : r ∉ Set.Ioo p.1 p.2) :
      i.insertNth r y ∈ Ωᶜ := by
    intro hm
    have hm' : r ∈ {t : ℝ | i.insertNth t y ∈ Ω} := hm
    rw [hy.1] at hm'
    obtain ⟨q, hq, hqr⟩ := Set.mem_iUnion₂.mp hm'
    have hne : p ≠ q := by rintro rfl; exact hr' hqr
    have hd : Disjoint (Set.Ioo p.1 p.2) (Set.Ioo q.1 q.2) := hy.2.2 hp hq hne
    have hc := closure_minimal (show
      Set.Ioo p.1 p.2 ⊆ (Set.Ioo q.1 q.2)ᶜ from fun _ ha => Set.disjoint_left.mp hd ha) isOpen_Ioo.isClosed_compl
    rw [closure_Ioo he.ne] at hc
    exact hc hr hqr
  rw [h (hn _ (Set.right_mem_Icc.mpr he.le) Set.right_notMem_Ioo),
    h (hn _ (Set.left_mem_Icc.mpr he.le) Set.left_notMem_Ioo)]

/-- A smooth cut-off equal to one near the closed inclusion and supported
strictly inside the enclosing body. -/
theorem enclosing_cutoff (ho : IsOpen Ω) (hs : Bornology.IsBounded s)
    (hsub : closure s ⊆ Ω) :
    ∃ χ : Vector 3 → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ Ω ∧
      ∀ x ∈ closure s, χ =ᶠ[𝓝 x] fun _ => 1 := by
  obtain ⟨U, hu, hsu, huΩ, hku⟩ :=
    exists_open_between_and_isCompact_closure hs.isCompact_closure ho hsub
  obtain ⟨V, hv, huv, hvΩ, hkv⟩ :=
    exists_open_between_and_isCompact_closure hku ho huΩ
  obtain ⟨χ, hc, _, he, hχ⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) hv isClosed_closure huv
  have ht : tsupport χ = closure V := by rw [tsupport, he]
  refine ⟨χ, hc, show IsCompact (tsupport χ) from ht.symm ▸ hkv, ht ▸ hvΩ, ?_⟩
  intro x hx
  filter_upwards [hu.mem_nhds (hsu hx)] with y hy
  exact (hχ y).mp (subset_closure hy)

private theorem cutoff_divergence (J : Vector 3 → Vector 3) (χ : Vector 3 → ℝ)
    (hc : ContDiff ℝ (⊤ : ℕ∞) χ) (hone : ∀ x ∈ closure s, χ =ᶠ[𝓝 x] fun _ => 1)
    (hd : ∀ i x, x ∉ closure s → ContDiffAt ℝ 1 (fun y => J y i) x)
    (x : Vector 3) (hz : x ∉ closure s → spatialDivergence J x = 0) :
    spatialDivergence (fun y => (1 - χ y) • J y) x = -(J x ⬝ᵥ coordinateGradient χ x) := by
  by_cases hx : x ∈ closure s
  · have hχ := (hone x hx).fderiv_eq (𝕜 := ℝ)
    have he (i : Fin 3) : (fun y => ((1 - χ y) • J y) i) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [hone x hx] with y hy
      simp [hy]
    change (∑ i, partialDeriv (fun y => ((1 - χ y) • J y) i) i x) = _
    simp only [partialDeriv, fun i => (he i).fderiv_eq (𝕜 := ℝ)]
    simp [dotProduct, coordinateGradient, partialDeriv, hχ]
  have hp (i : Fin 3) :
      partialDeriv (fun y => ((1 - χ y) • J y) i) i x =
        (1 - χ x) * partialDeriv (fun y => J y i) i x - J x i * partialDeriv χ i x := by
    have hχ := hc.differentiable (by simp) x
    unfold partialDeriv
    change fderiv ℝ (fun y => (1 - χ y) * J y i) x _ = _
    rw [fderiv_fun_mul (hχ.const_sub 1) ((hd i x hx).differentiableAt (by simp)),
      (hχ.hasFDerivAt.const_sub 1).fderiv]
    simp [sub_eq_add_neg]
  change (∑ i, partialDeriv (fun y => ((1 - χ y) • J y) i) i x) = _
  simp_rw [hp]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  change (1 - χ x) * spatialDivergence J x - _ = _
  rw [hz hx, mul_zero, zero_sub]
  rfl

/-- A geometric boundary integration rule. Only the ordinary divergence
theorem for globally C¹ fields is required, never for singular solutions. -/
structure BoundaryFlux (Ω : Set (Vector 3)) where
  flux : (Vector 3 → Vector 3) → ℝ
  congr : ∀ {u v}, Set.EqOn u v Ωᶜ → flux u = flux v
  gauss : ∀ w : Vector 3 → Vector 3, (∀ i, ContDiff ℝ 1 (fun x => w x i)) →
    (∫ x in Ω, spatialDivergence w x) = flux w

noncomputable def AxialSections.boundaryFlux (S : AxialSections Ω) (ho : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) : BoundaryFlux Ω where
  flux := S.flux
  congr := S.flux_congr
  gauss := S.integral_divergence ho.measurableSet hb

/-- Surface measure with its geometric outward normal. -/
noncomputable def normalBoundaryFlux (ho : IsOpen Ω) (area : Measure (Vector 3))
    (n : Vector 3 → Vector 3) (hs : ∀ᵐ x ∂area, x ∈ frontier Ω)
    (hg : ∀ w : Vector 3 → Vector 3, (∀ i, ContDiff ℝ 1 (fun x => w x i)) →
      (∫ x in Ω, spatialDivergence w x) = ∫ x, w x ⬝ᵥ n x ∂area) : BoundaryFlux Ω where
  flux w := ∫ x, w x ⬝ᵥ n x ∂area
  congr := by
    intro u v h
    apply integral_congr_ae
    filter_upwards [hs] with x hx
    rw [h (show x ∈ Ωᶜ from fun hm => hx.2 (ho.interior_eq.symm ▸ hm))]
  gauss := hg

/-- The flux of a current smooth off the source equals the action of its
weak divergence on a cut-off equal to one around the source. -/
theorem BoundaryFlux.flux_eq_cutoff (S : BoundaryFlux Ω) (ho : IsOpen Ω)
    (J : Vector 3 → Vector 3) (χ : Vector 3 → ℝ)
    (hc : ContDiff ℝ (⊤ : ℕ∞) χ) (ht : tsupport χ ⊆ Ω)
    (hone : ∀ x ∈ closure s, χ =ᶠ[𝓝 x] fun _ => 1)
    (hd : ∀ i x, x ∉ closure s → ContDiffAt ℝ 1 (fun y => J y i) x)
    (hz : ∀ x ∈ Ω, x ∉ closure s → spatialDivergence J x = 0) :
    S.flux J = -(∫ x in Ω, J x ⬝ᵥ coordinateGradient χ x) := by
  let W := fun y => (1 - χ y) • J y
  have hw (i : Fin 3) : ContDiff ℝ 1 (fun y => W y i) := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ closure s
    · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [hone x hx] with y hy
      simp [W, hy]
    exact (contDiffAt_const.sub (hc.contDiffAt.of_le (by simp))).mul (hd i x hx)
  have he : Set.EqOn J W Ωᶜ := by
    intro x hx
    have hχ : χ x = 0 := by
      by_contra hne
      exact hx (ht (subset_closure (show x ∈ Function.support χ from hne)))
    simp [W, hχ]
  rw [S.congr he, ← S.gauss W hw, ← integral_neg]
  exact setIntegral_congr_fun ho.measurableSet fun x hx => cutoff_divergence J χ hc hone hd x (hz x hx)

end LeanSolid.Elastostatics.Eshelby
