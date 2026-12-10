module

public import LeanSolid.Elastostatics.Eshelby.PolarDerivative
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic.FunProp

/-! # Smooth dependence of polar integrals on an axis parameter and endpoints -/

@[expose] public section

namespace LeanSolid.Elastostatics.Eshelby

open MeasureTheory Set Filter
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Integrating a jointly smooth integrand over an oriented interval yields
a jointly smooth function of the parameter and both endpoints. In particular
the formula works at a collapsed interval, as needed for the polar caps. -/
theorem contDiffOn_parametric_intervalIntegral_endpoints {s : Set H} (hs : IsOpen s)
    (f : H → ℝ → ℝ) {n : ℕ∞}
    (hf : ContDiffOn ℝ n (Function.uncurry f) (s ×ˢ (Set.univ : Set ℝ))) :
    ContDiffOn ℝ n (fun p : H × (ℝ × ℝ) => ∫ t in p.2.1..p.2.2, f p.1 t)
      (s ×ˢ (Set.univ : Set (ℝ × ℝ))) := by
  let U := s ×ˢ (Set.univ : Set (ℝ × ℝ))
  let F (p : H × (ℝ × ℝ)) (t : ℝ) := f p.1 ((p.2.2 - p.2.1) * t + p.2.1)
  have hU : IsOpen U := hs.prod isOpen_univ
  have hF : ContDiffOn ℝ n (Function.uncurry F) (U ×ˢ Icc (0 : ℝ) 1) := by
    let A (q : (H × (ℝ × ℝ)) × ℝ) : H × ℝ :=
      (q.1.1, (q.1.2.2 - q.1.2.1) * q.2 + q.1.2.1)
    have hA : ContDiff ℝ n A := by
      unfold A
      fun_prop
    exact hf.comp hA.contDiffOn (fun q hq => ⟨hq.1.1, mem_univ _⟩)
  have hI : ContDiffOn ℝ n (fun p => ∫ t in (0 : ℝ)..1, F p t) U := by
    simp only [intervalIntegral.integral_of_le zero_le_one]
    exact ContDiffOn.parametric_integral hU isCompact_Icc Ioc_subset_Icc_self hF
      (measure_Ioc_lt_top.ne)
  have he (p : H × (ℝ × ℝ)) : (∫ t in p.2.1..p.2.2, f p.1 t) =
      (p.2.2 - p.2.1) * ∫ t in (0 : ℝ)..1, F p t := by
    have h := intervalIntegral.smul_integral_comp_mul_add (a := (0 : ℝ)) (b := 1)
      (f p.1) (p.2.2 - p.2.1) p.2.1
    simpa only [smul_eq_mul, mul_zero, zero_add, mul_one, sub_add_cancel, F] using h.symm
  simp_rw [he]
  exact (((contDiff_snd.snd).sub (contDiff_snd.fst)).contDiffOn).mul hI

theorem contDiffOn_parametric_azimuthIntegral {s : Set H} (hs : IsOpen s)
    (g : H → ℝ → ℝ → ℝ) {n : ℕ∞}
    (hg : ContDiffOn ℝ n (fun p : (H × ℝ) × ℝ => g p.1.1 p.1.2 p.2)
      ((s ×ˢ (Set.univ : Set ℝ)) ×ˢ (Set.univ : Set ℝ))) :
    ContDiffOn ℝ n (fun p : H × ℝ => azimuthIntegral (g p.1) p.2) (s ×ˢ (Set.univ : Set ℝ)) := by
  let f (p : H × ℝ) (φ : ℝ) := g p.1 p.2 φ
  have hAz := contDiffOn_parametric_intervalIntegral_endpoints (hs.prod isOpen_univ) f hg
  have hparam : ContDiff ℝ n (fun p : H × ℝ => (p, ((0 : ℝ), 2 * Real.pi))) :=
    contDiff_id.prodMk contDiff_const
  exact hAz.comp hparam.contDiffOn (fun _ hp => ⟨hp, mem_univ _⟩)

/-- The smooth integral preceding the substitution of the exterior polar
angles. The endpoint variables remain independent of the axis parameter. -/
theorem contDiffOn_parametric_polarBelt {s : Set H} (hs : IsOpen s)
    (g : H → ℝ → ℝ → ℝ) {n : ℕ∞}
    (hg : ContDiffOn ℝ n (fun p : (H × ℝ) × ℝ => g p.1.1 p.1.2 p.2)
      ((s ×ˢ (Set.univ : Set ℝ)) ×ˢ (Set.univ : Set ℝ))) :
    ContDiffOn ℝ n (fun p : H × (ℝ × ℝ) =>
      ∫ θ in p.2.1..p.2.2, azimuthIntegral (g p.1) θ * Real.cos θ * Real.sin θ)
      (s ×ˢ (Set.univ : Set (ℝ × ℝ))) := by
  have hAzFixed := contDiffOn_parametric_azimuthIntegral hs g hg
  exact contDiffOn_parametric_intervalIntegral_endpoints hs
    (fun x θ => azimuthIntegral (g x) θ * Real.cos θ * Real.sin θ)
    ((hAzFixed.mul (Real.contDiff_cos.comp contDiff_snd).contDiffOn).mul
      (Real.contDiff_sin.comp contDiff_snd).contDiffOn)

/-- Partial differentiation in the axis parameter is continuous jointly
with the endpoints, even at the full polar interval at the boundary. -/
theorem continuousOn_fderiv_parametric_intervalEndpoints {s : Set H} (hs : IsOpen s)
    (B : H × (ℝ × ℝ) → ℝ)
    (hB : ContDiffOn ℝ 1 B (s ×ˢ (Set.univ : Set (ℝ × ℝ)))) :
    ContinuousOn (fun p : H × (ℝ × ℝ) => fderiv ℝ (fun v => B (v, p.2)) p.1)
      (s ×ˢ (Set.univ : Set (ℝ × ℝ))) := by
  let U := s ×ˢ (Set.univ : Set (ℝ × ℝ))
  let L := ContinuousLinearMap.inl ℝ H (ℝ × ℝ)
  have hU : IsOpen U := hs.prod isOpen_univ
  have he (p : H × (ℝ × ℝ)) (hp : p ∈ U) :
      fderiv ℝ (fun v => B (v, p.2)) p.1 = (fderiv ℝ B p).comp L := by
    have hd := (hB.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)
    exact (hd.hasFDerivAt.comp p.1 (hasFDerivAt_prodMk_left p.1 p.2)).fderiv
  have hc : ContinuousOn (fun p => (fderiv ℝ B p).comp L) U :=
    (hB.continuousOn_fderiv_of_isOpen hU le_rfl).clm_comp continuousOn_const
  exact hc.congr he

/-- Substituting the actual polar angles preserves continuity of the axis
derivative at `r = 1`. The radius stays fixed in the differentiation. -/
theorem continuousAt_axisDerivative_polarBelt {s : Set H} (hs : IsOpen s) (x : H) (hx : x ∈ s)
    (B : H × (ℝ × ℝ) → ℝ)
    (hB : ContDiffOn ℝ 1 B (s ×ˢ (Set.univ : Set (ℝ × ℝ)))) :
    ContinuousAt (fun p : ℝ × H => fderiv ℝ
      (fun v => p.1 * B (v, (Real.arccos p.1⁻¹, Real.arccos (-p.1⁻¹))) / (4 * Real.pi)) p.2)
      ((1 : ℝ), x) := by
  let U := s ×ˢ (Set.univ : Set (ℝ × ℝ))
  let P (p : ℝ × H) := (p.2, (Real.arccos p.1⁻¹, Real.arccos (-p.1⁻¹)))
  have hsOpen : IsOpen U := hs.prod isOpen_univ
  have hp : ContinuousAt P ((1 : ℝ), x) := by
    have hi : ContinuousAt (fun p : ℝ × H => p.1⁻¹) ((1 : ℝ), x) :=
      continuousAt_fst.inv₀ one_ne_zero
    exact continuousAt_snd.prodMk
      ((Real.continuous_arccos.continuousAt.comp hi).prodMk
        (Real.continuous_arccos.continuousAt.comp hi.neg))
  have hmem : P (1, x) ∈ U := ⟨hx, mem_univ _⟩
  have hCont := (continuousOn_fderiv_parametric_intervalEndpoints hs B hB
    (P (1, x)) hmem).continuousAt (hsOpen.mem_nhds hmem)
  have hlim : ContinuousAt (fun p : ℝ × H => (p.1 / (4 * Real.pi)) •
      fderiv ℝ (fun v => B (v, (P p).2)) p.2) (1, x) :=
    (continuousAt_fst.div_const _).smul (hCont.comp hp)
  apply hlim.congr
  filter_upwards [continuous_snd.continuousAt.eventually_mem (hs.mem_nhds hx)] with p hps
  have hBAt : DifferentiableAt ℝ B (P p) :=
    (hB.contDiffAt (hsOpen.mem_nhds (show P p ∈ U from ⟨hps, mem_univ _⟩))).differentiableAt (by simp)
  change DifferentiableAt ℝ B (p.2, (P p).2) at hBAt
  have hd : HasFDerivAt (fun v => B (v, (P p).2))
      ((fderiv ℝ B (p.2, (P p).2)).comp (ContinuousLinearMap.inl ℝ H (ℝ × ℝ))) p.2 :=
    hBAt.hasFDerivAt.comp p.2 (hasFDerivAt_prodMk_left (𝕜 := ℝ) p.2 (P p).2)
  change (p.1 / (4 * Real.pi)) • fderiv ℝ (fun v => B (v, (P p).2)) p.2 =
    fderiv ℝ (fun v => p.1 * B (v, (P p).2) / (4 * Real.pi)) p.2
  rw [hd.fderiv]
  symm
  simpa only [div_mul_eq_mul_div] using (hd.const_mul (p.1 / (4 * Real.pi))).fderiv

/-- The regular expression for the radial derivative is continuous at the
boundary jointly in the radius and the transported frame parameter. -/
theorem continuousAt_parametric_polarBeltRadialDerivative {s : Set H} (hs : IsOpen s)
    (g : H → ℝ → ℝ → ℝ) (x : H) (hx : x ∈ s)
    (hg : ContDiffOn ℝ 1 (fun p : (H × ℝ) × ℝ => g p.1.1 p.1.2 p.2)
      ((s ×ˢ (Set.univ : Set ℝ)) ×ˢ (Set.univ : Set ℝ))) :
    ContinuousAt (fun p : ℝ × H => polarBeltRadialDerivative (g p.2) p.1) (1, x) := by
  let A (p : ℝ × H) := Real.arccos p.1⁻¹
  let Z (p : ℝ × H) := Real.arccos (-p.1⁻¹)
  let J (p : H × (ℝ × ℝ)) := ∫ θ in p.2.1..p.2.2,
    azimuthIntegral (g p.1) θ * Real.cos θ * Real.sin θ
  let K (p : H × ℝ) := azimuthIntegral (g p.1) p.2
  let p₀ : ℝ × H := (1, x)
  have hi : ContinuousAt (fun p : ℝ × H => p.1⁻¹) p₀ := continuousAt_fst.inv₀ one_ne_zero
  have ha : ContinuousAt A p₀ := Real.continuous_arccos.continuousAt.comp hi
  have hz : ContinuousAt Z p₀ := Real.continuous_arccos.continuousAt.comp hi.neg
  have hJ : ContinuousAt J (x, (A p₀, Z p₀)) :=
    ((contDiffOn_parametric_polarBelt hs g hg).continuousOn _ ⟨hx, mem_univ _⟩).continuousAt
      ((hs.prod isOpen_univ).mem_nhds ⟨hx, mem_univ _⟩)
  have hK (θ : ℝ) : ContinuousAt K (x, θ) :=
    ((contDiffOn_parametric_azimuthIntegral hs g hg).continuousOn _ ⟨hx, mem_univ _⟩).continuousAt
      ((hs.prod isOpen_univ).mem_nhds ⟨hx, mem_univ _⟩)
  have hbulk : ContinuousAt (fun p : ℝ × H => J (p.2, (A p, Z p))) p₀ :=
    ContinuousAt.comp (g := J) (x := p₀) (f := fun p : ℝ × H => (p.2, (A p, Z p))) hJ
      (continuousAt_snd.prodMk (ha.prodMk hz))
  have htop : ContinuousAt (fun p : ℝ × H => K (p.2, Z p)) p₀ :=
    ContinuousAt.comp (g := K) (x := p₀) (f := fun p : ℝ × H => (p.2, Z p))
      (hK (Z p₀)) (continuousAt_snd.prodMk hz)
  have hbot : ContinuousAt (fun p : ℝ × H => K (p.2, A p)) p₀ :=
    ContinuousAt.comp (g := K) (x := p₀) (f := fun p : ℝ × H => (p.2, A p))
      (hK (A p₀)) (continuousAt_snd.prodMk ha)
  have hden : ContinuousAt (fun p : ℝ × H => p.1 ^ 2) p₀ := continuousAt_fst.pow 2
  exact (hbulk.add ((htop.sub hbot).div hden (by norm_num [p₀]))).div_const _

end LeanSolid.Elastostatics.Eshelby
