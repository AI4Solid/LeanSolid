import Adapters.PDEAtlas.GlobalFlux

open MeasureTheory Set Filter
open scoped RealInnerProductSpace
namespace LeanSolid.PDEAtlas

variable {n : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin n)
variable {Ω : Set (EuclideanSpace ℝ (Fin n))}
  {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsFiniteMeasure μ]
  {N : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}

theorem surface_integrable (hb : Bornology.IsBounded Ω)
    (hs : ∀ᵐ x ∂μ, x ∈ frontier Ω ∧ ‖N x‖ = 1)
    {f : X → ℝ} (hf : Continuous f) : Integrable f μ := by
  obtain ⟨C,hC⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hf.continuousOn
  exact (integrable_const C).mono' hf.aestronglyMeasurable
    (hs.mono fun x hx => hC x (frontier_subset_closure hx.1))

theorem patch_trace_bound (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hm : Measurable N) (hs : ∀ᵐ x ∂μ, x ∈ frontier Ω ∧ ‖N x‖ = 1)
    (hl : ∀ x ∈ frontier Ω, ∃ p : LeanSolid.Math.LipschitzPatch Ω, x ∈ p.region ∧
      μ.restrict p.region = (graphArea p).restrict p.region ∧
      N =ᵐ[μ.restrict p.region] graphNormal p)
    (p : LeanSolid.Math.LipschitzPatch Ω) (hn : N =ᵐ[μ.restrict p.region] graphNormal p)
    {f : X → ℝ} (hf : ContDiff ℝ 1 f) (ht : tsupport f ⊆ p.region) :
    (∫ x, f x ^ 2 ∂μ) ≤
      (((p.bound : ℝ) + 1) * ‖p.coord.toContinuousLinearMap‖) *
      ∫ x in Ω, f x ^ 2 + (fderiv ℝ f x (p.coord.symm (0, -1))) ^ 2 := by
  let C := ((p.bound : ℝ) + 1) * ‖p.coord.toContinuousLinearMap‖
  let v := p.coord.symm (0, -1)
  have hC : 0 ≤ C := by unfold C; positivity
  have hi : Integrable (fun x => ⟪N x, v⟫ * (f x * f x)) μ := by
    apply ((surface_integrable hb hs (hf.continuous.mul hf.continuous)).norm.const_mul ‖v‖).mono'
    · exact (((show Continuous (fun z => ⟪z, v⟫) from continuous_id.inner continuous_const).measurable.comp
        hm).mul (hf.continuous.mul hf.continuous).measurable).aestronglyMeasurable
    filter_upwards [hs] with x hx
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right
      (by simpa [hx.2] using norm_inner_le_norm (𝕜 := ℝ) (N x) v) (norm_nonneg _)
  refine le_trans (b := C * ∫ x in Ω, fderiv ℝ (f * f) x v) ?_ ?_
  · rw [global_flux ho hb hm hs hl (show ContDiff ℝ 1 (f * f) from hf.mul hf), ← integral_const_mul]
    apply integral_mono_ae (surface_integrable hb hs (hf.continuous.pow 2)) (hi.const_mul C)
    have hn' := (ae_restrict_iff' p.isOpen.measurableSet).mp hn
    filter_upwards [hn'] with x hx
    by_cases h : x ∈ p.region
    · rw [hx h]
      let y := (p.coord x).1
      have h1 := p.flux_factor y v
      rw [p.conormal_apply, show p.coord v = (0, -1) from p.coord.apply_symm_apply _,
        map_zero, zero_sub, neg_neg] at h1
      have h2 : 1 ≤ C * ⟪graphNormal p x, v⟫ :=
        h1 ▸ mul_le_mul_of_nonneg_right (p.fluxVector_bound y) (p.unitNormal_outward y).le
      simpa only [one_mul, mul_assoc, Pi.mul_apply, sq] using
        mul_le_mul_of_nonneg_right h2 (sq_nonneg (f x))
    · simp [image_eq_zero_of_notMem_tsupport (show x ∉ tsupport f from fun h' => h (ht h'))]
  · apply mul_le_mul_of_nonneg_left _ hC
    have int {g : X → ℝ} (h : Continuous g) : IntegrableOn g Ω :=
      (h.continuousOn.integrableOn_compact hb.isCompact_closure).mono_set subset_closure
    apply integral_mono (int (((hf.mul hf).continuous_fderiv one_ne_zero).clm_apply continuous_const))
      (int ((hf.continuous.pow 2).add (((hf.continuous_fderiv one_ne_zero).clm_apply
        continuous_const).pow 2)))
    intro x
    have d := (hf.differentiable one_ne_zero x).hasFDerivAt
    change fderiv ℝ (f * f) x v ≤ f x ^ 2 + fderiv ℝ f x v ^ 2
    rw [(d.mul d).fderiv]
    simp [smul_eq_mul]
    nlinarith [sq_nonneg (f x - fderiv ℝ f x v)]

private theorem product_sq (a b c d R S : ℝ) (ha : ‖a‖ ≤ R) (hb : ‖b‖ ≤ S) :
    (a*c)^2 + (a*d + c*b)^2 ≤ (3*R^2 + 2*S^2) * (c^2 + d^2) := by
  have h1 : a^2 ≤ R^2 := by simpa using pow_le_pow_left₀ (norm_nonneg _) ha 2
  have h2 : b^2 ≤ S^2 := by simpa using pow_le_pow_left₀ (norm_nonneg _) hb 2
  nlinarith only [sq_nonneg (a*d - c*b), mul_le_mul_of_nonneg_right h1 (sq_nonneg c),
    mul_le_mul_of_nonneg_right h1 (sq_nonneg d), mul_le_mul_of_nonneg_right h2 (sq_nonneg c),
    sq_nonneg (R*c), sq_nonneg (R*d), sq_nonneg (S*d)]

theorem cutoff_energy (hb : Bornology.IsBounded Ω) {g : X → ℝ}
    (hg : ContDiff ℝ 1 g) (v : X) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : X → ℝ, ContDiff ℝ 1 f →
      (∫ x in Ω, (g x * f x)^2 + (fderiv ℝ (g * f) x v)^2) ≤
        C * ∫ x in Ω, (f x)^2 + (fderiv ℝ f x v)^2 := by
  have hd {a : X → ℝ} (h : ContDiff ℝ 1 a) :
      Continuous (fun x => fderiv ℝ a x v) :=
    (h.continuous_fderiv one_ne_zero).clm_apply continuous_const
  obtain ⟨R,hR⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hg.continuous.continuousOn
  obtain ⟨S,hS⟩ := hb.isCompact_closure.exists_bound_of_continuousOn (hd hg).continuousOn
  refine ⟨3*R^2 + 2*S^2, by positivity, ?_⟩
  intro f hf
  have int {a : X → ℝ} (h : ContDiff ℝ 1 a) :
      IntegrableOn (fun x => a x ^ 2 + fderiv ℝ a x v ^ 2) Ω :=
    (((h.continuous.pow 2).add ((hd h).pow 2)).continuousOn.integrableOn_compact
      hb.isCompact_closure).mono_set subset_closure
  rw [← integral_const_mul]
  apply integral_mono_ae (int (hg.mul hf)) ((int hf).const_mul _)
  filter_upwards [ae_mono (Measure.restrict_mono (show Ω ⊆ closure Ω from subset_closure) le_rfl)
    (ae_restrict_mem isClosed_closure.measurableSet)] with x hx
  have h := ((hg.differentiable one_ne_zero x).hasFDerivAt.mul
    (hf.differentiable one_ne_zero x).hasFDerivAt).fderiv
  change (g x * f x)^2 + (fderiv ℝ (g * f) x v)^2 ≤ _
  rw [h]
  simpa [smul_eq_mul] using
    product_sq _ _ (f x) (fderiv ℝ f x v) _ _ (hR x hx) (hS x hx)

/-- A family whose bulk L² and directional derivative energies are bounded
by E admits a single boundary bound, uniform over that family. -/
theorem trace_estimate (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hm : Measurable N) (hs : ∀ᵐ x ∂μ, x ∈ frontier Ω ∧ ‖N x‖ = 1)
    (hl : ∀ x ∈ frontier Ω, ∃ p : LeanSolid.Math.LipschitzPatch Ω, x ∈ p.region ∧
      μ.restrict p.region = (graphArea p).restrict p.region ∧
      N =ᵐ[μ.restrict p.region] graphNormal p)
    {ι : Type*} (F : ι → X → ℝ) (hf : ∀ i, ContDiff ℝ 1 (F i)) (E : ι → ℝ)
    (hE : ∀ v : X, ∃ D : ℝ, 0 ≤ D ∧ ∀ i,
      (∫ x in Ω, F i x ^ 2 + fderiv ℝ (F i) x v ^ 2) ≤ D * E i) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, (∫ x, F i x ^ 2 ∂μ) ≤ C * E i := by
  let P := fun g : X → ℝ => ∃ C : ℝ, 0 ≤ C ∧ ∀ i,
    (∫ x, (g x * F i x)^2 ∂μ) ≤ C * E i
  suffices P 1 by simpa [P] using this
  apply localize_identity (hb.isCompact_closure.of_isClosed_subset isClosed_frontier
    frontier_subset_closure) P _ _ _ _ contDiff_const
  · intro g _ hz
    refine ⟨0, le_rfl, fun i => ?_⟩
    rw [zero_mul]
    apply le_of_eq
    apply integral_eq_zero_of_ae
    filter_upwards [hs] with x hx
    simp [image_eq_zero_of_notMem_tsupport (hz x hx.1)]
  · rintro g k hg hk ⟨A,ha,ea⟩ ⟨B,hb',eb⟩
    refine ⟨2*(A+B), by positivity, fun i => ?_⟩
    have int {a : X → ℝ} (h : ContDiff ℝ 1 a) :
        Integrable (fun x => (a x * F i x)^2) μ :=
      surface_integrable hb hs ((h.continuous.mul (hf i).continuous).pow 2)
    refine le_trans (b := ∫ x, 2*((g x * F i x)^2 + (k x * F i x)^2) ∂μ) ?_ ?_
    · apply integral_mono (int (hg.add hk)) (((int hg).add (int hk)).const_mul 2)
      intro x
      simp only [Pi.add_apply]
      nlinarith [sq_nonneg (g x * F i x - k x * F i x)]
    rw [integral_const_mul, integral_add (int hg) (int hk), mul_assoc, add_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add (ea i) (eb i)) (by norm_num)
  · intro x hx
    obtain ⟨p,hpx,_,hn⟩ := hl x hx
    refine ⟨p.region,p.isOpen,hpx,?_⟩
    intro g hg _ ht
    let v := p.coord.symm (0, -1)
    obtain ⟨A,ha,ea⟩ := cutoff_energy hb hg v
    obtain ⟨D,hd,ed⟩ := hE v
    let B := ((p.bound : ℝ) + 1) * ‖p.coord.toContinuousLinearMap‖
    have hB : 0 ≤ B := by unfold B; positivity
    refine ⟨B * (A * D), by positivity, fun i => ?_⟩
    rw [mul_assoc B, mul_assoc A]
    exact (patch_trace_bound ho hb hm hs hl p hn (show ContDiff ℝ 1 (g * F i) from
      hg.mul (hf i)) (tsupport_mul_subset_left.trans ht)).trans
        (mul_le_mul_of_nonneg_left ((ea _ (hf i)).trans
          (mul_le_mul_of_nonneg_left (ed i) ha)) hB)

end LeanSolid.PDEAtlas
