module

public import LeanSolid.Elastostatics.Sobolev.H10
public import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! # Schwartz displacements in the whole-space Sobolev graph -/

@[expose] public section

namespace LeanSolid.Elastostatics.Sobolev

open LeanSolid.Math MeasureTheory Set
open scoped SchwartzMap LineDeriv
open scoped Topology

variable {n : ℕ}

/-- The whole-space `L²` displacement-gradient pair of a Schwartz field,
using the same component layout as `graph`. -/
noncomputable def schwartzGraph (u : Fin n → 𝓢(Vector n, ℝ)) : G n :=
  WithLp.toLp 2 (WithLp.toLp 2 fun i => (u i).toLp 2 volume,
    WithLp.toLp 2 fun i => WithLp.toLp 2 fun j =>
      (∂_{(Pi.single j (1 : ℝ) : Vector n)} (u i)).toLp 2 volume)

theorem continuous_schwartzGraph : Continuous (schwartzGraph (n := n)) := by
  apply (WithLp.prod_continuous_toLp 2 _ _).comp
  apply Continuous.prodMk
  · apply (PiLp.continuous_toLp 2 _).comp
    exact continuous_pi fun i => (SchwartzMap.continuous_toLp (p := 2) (μ := volume)).comp (continuous_apply i)
  · apply (PiLp.continuous_toLp 2 _).comp
    apply continuous_pi
    intro i
    apply (PiLp.continuous_toLp 2 _).comp
    exact continuous_pi fun j => (SchwartzMap.continuous_toLp (p := 2) (μ := volume)).comp
      ((LineDeriv.continuous_lineDerivOp (Pi.single j (1 : ℝ) : Vector n)).comp (continuous_apply i))

/-- Compactly supported Schwartz fields agree with the existing test-field
graph, and density extends membership to all Schwartz fields. -/
theorem schwartzGraph_mem_H10 (u : Fin n → 𝓢(Vector n, ℝ)) :
    schwartzGraph u ∈ H10 (univ : Set (Vector n)) := by
  let S : Set (Fin n → 𝓢(Vector n, ℝ)) := univ.pi
    (fun _ => {f | HasCompactSupport (f : Vector n → ℝ)})
  have hS : Dense S := dense_pi univ fun _ _ => SchwartzMap.dense_hasCompactSupport
  have hsubset : S ⊆ schwartzGraph ⁻¹' (H10 (univ : Set (Vector n)) : Set (G n)) := by
    intro w hw
    have hc (i : Fin n) : HasCompactSupport (w i : Vector n → ℝ) := hw i (mem_univ i)
    let v : testFields (univ : Set (Vector n)) :=
      ⟨fun i => w i, fun i => ⟨(w i).smooth _, hc i, subset_univ _⟩⟩
    have he : schwartzGraph w = graph univ v := by
      change WithLp.toLp 2 (_, _) = WithLp.toLp 2 (_, _)
      congr 2
      · apply congrArg (WithLp.toLp 2)
        funext i
        exact (toL2_of_memLp ((w i).memLp 2 volume)).symm
      · apply congrArg (WithLp.toLp 2)
        funext i
        apply congrArg (WithLp.toLp 2)
        funext j
        let d := ∂_{(Pi.single j (1 : ℝ) : Vector n)} (w i)
        have hd : (d : Vector n → ℝ) = partialDeriv (v.1 i) j := by
          funext x
          exact SchwartzMap.lineDerivOp_apply_eq_fderiv _ _ _
        change d.toLp 2 volume = toL2 (partialDeriv (v.1 i) j)
        rw [← hd, toL2_of_memLp (d.memLp 2 volume)]
        rfl
    change schwartzGraph w ∈ H10 (univ : Set (Vector n))
    rw [he]
    exact graph_mem_H10 v
  exact (closure_minimal hsubset ((isClosed_H10 _).preimage continuous_schwartzGraph)) (hS u)

/-- The graphs of Schwartz fields are dense in the whole-space Sobolev graph. -/
theorem closure_range_schwartzGraph :
    closure (Set.range (schwartzGraph (n := n))) =
      (H10 (univ : Set (Vector n)) : Set (G n)) := by
  apply le_antisymm
  · apply closure_minimal _ (isClosed_H10 _)
    rintro _ ⟨u, rfl⟩
    exact schwartzGraph_mem_H10 u
  · change closure (Set.range (graph (univ : Set (Vector n)))) ⊆ _
    apply closure_mono
    rintro _ ⟨u, rfl⟩
    let w (i : Fin n) : 𝓢(Vector n, ℝ) :=
      ((u.property i).2.1).toSchwartzMap (u.property i).1
    refine ⟨w, ?_⟩
    change WithLp.toLp 2 (_, _) = WithLp.toLp 2 (_, _)
    congr 2
    · apply congrArg (WithLp.toLp 2)
      funext i
      exact (toL2_of_memLp ((w i).memLp 2 volume)).symm
    · apply congrArg (WithLp.toLp 2)
      funext i
      apply congrArg (WithLp.toLp 2)
      funext j
      let d := ∂_{(Pi.single j (1 : ℝ) : Vector n)} (w i)
      have hd : (d : Vector n → ℝ) = partialDeriv (u.1 i) j := by
        funext x
        exact SchwartzMap.lineDerivOp_apply_eq_fderiv _ _ _
      change d.toLp 2 volume = toL2 (partialDeriv (u.1 i) j)
      rw [← hd, toL2_of_memLp (d.memLp 2 volume)]
      rfl

/-- The weak derivative identity for a component of a whole-space
Sobolev graph, tested against a Schwartz function. -/
theorem grad_weakDerivative {U : G n} (hU : U ∈ H10 (univ : Set (Vector n)))
    (i j : Fin n) (φ : 𝓢(Vector n, ℝ)) :
    (∫ x, disp U i x * (∂_{(Pi.single j (1 : ℝ) : Vector n)} φ) x) =
      -∫ x, grad U i j x * φ x := by
  let d := ∂_{(Pi.single j (1 : ℝ) : Vector n)} φ
  let A (W : G n) := inner ℝ (disp W i) (d.toLp 2 volume)
  let B (W : G n) := -inner ℝ (grad W i j) (φ.toLp 2 volume)
  have hA : Continuous A :=
    ((PiLp.continuous_apply 2 _ i).comp disp.continuous).inner continuous_const
  have hB : Continuous B :=
    (((PiLp.continuous_apply 2 _ j).comp
      ((PiLp.continuous_apply 2 _ i).comp grad.continuous)).inner continuous_const).neg
  have hInner (f : L2 n) (a : 𝓢(Vector n, ℝ)) :
      inner ℝ f (a.toLp 2 volume) = ∫ x, f x * a x := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [a.coeFn_toLp 2 volume] with x hx
    rw [hx, Real.inner_apply, mul_comm]
  have hm : U ∈ closure (Set.range (schwartzGraph (n := n))) := by
    rwa [closure_range_schwartzGraph]
  have he : U ∈ {W | A W = B W} := by
    refine closure_minimal ?_ (isClosed_eq hA hB) hm
    rintro _ ⟨w, rfl⟩
    change inner ℝ ((w i).toLp 2 volume) (d.toLp 2 volume) =
      -inner ℝ ((∂_{(Pi.single j (1 : ℝ) : Vector n)} (w i)).toLp 2 volume) (φ.toLp 2 volume)
    rw [hInner, hInner]
    let dw := ∂_{(Pi.single j (1 : ℝ) : Vector n)} (w i)
    have hreplace (a b : 𝓢(Vector n, ℝ)) :
        (∫ x, a.toLp 2 volume x * b x) = ∫ x, a x * b x := by
      apply integral_congr_ae
      filter_upwards [a.coeFn_toLp 2 volume] with x hx
      rw [hx]
    rw [hreplace, hreplace]
    have h₁ := (dw.memLp 2 volume).integrable_mul (φ.memLp 2 volume)
    have h₂ := ((w i).memLp 2 volume).integrable_mul (d.memLp 2 volume)
    have h₃ := ((w i).memLp 2 volume).integrable_mul (φ.memLp 2 volume)
    exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (v := (Pi.single j (1 : ℝ) : Vector n))
      (h₁.congr (ae_of_all _ fun x => by
        change dw x * φ x = _
        rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]))
      (h₂.congr (ae_of_all _ fun x => by
        change w i x * d x = _
        rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]))
      h₃ (fun x _ => ((w i).smooth 1).differentiable one_ne_zero x)
      (fun x _ => (φ.smooth 1).differentiable one_ne_zero x)
  change A U = B U at he
  simpa only [A, B, hInner, d] using he

/-- On any open set where a displacement component has a continuously differentiable
representative, its graph derivative agrees with the classical derivative. -/
theorem grad_ae_eq_partialDeriv_of_contDiffOn {U : G n} (hU : U ∈ H10 (univ : Set (Vector n)))
    {Ω : Set (Vector n)} (hΩ : IsOpen Ω) (i j : Fin n) {f : Vector n → ℝ}
    (hf : ContDiffOn ℝ 1 f Ω) (hrep : (disp U i : Vector n → ℝ) =ᵐ[volume.restrict Ω] f) :
    (grad U i j : Vector n → ℝ) =ᵐ[volume.restrict Ω] partialDeriv f j := by
  let D := partialDeriv f j
  have hD : ContinuousOn D Ω :=
    (hf.continuousOn_fderiv_of_isOpen hΩ le_rfl).clm_apply continuousOn_const
  have hloc : LocallyIntegrableOn (fun x => grad U i j x - D x) Ω volume :=
    (((Lp.memLp (grad U i j)).locallyIntegrable (by norm_num)).locallyIntegrableOn Ω).sub
      (hD.locallyIntegrableOn hΩ.measurableSet)
  have hz := hΩ.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc (fun g hg hgc hgs => by
    let φ := hgc.toSchwartzMap hg
    have hφ (x : Vector n) : φ x = g x := rfl
    have hp (x : Vector n) : (∂_{(Pi.single j (1 : ℝ) : Vector n)} φ) x = partialDeriv g j x :=
      SchwartzMap.lineDerivOp_apply_eq_fderiv _ _ _
    have hw := grad_weakDerivative hU i j φ
    simp only [hp, hφ] at hw
    have hcomp : (∫ x, disp U i x * partialDeriv g j x) =
        ∫ x, f x * partialDeriv g j x := by
      apply integral_congr_ae
      filter_upwards [(ae_restrict_iff' hΩ.measurableSet).mp hrep] with x hx
      by_cases hm : x ∈ Ω
      · rw [hx hm]
      · have hzero : partialDeriv g j x = 0 := by
          unfold partialDeriv
          rw [fderiv_of_notMem_tsupport ℝ (fun h => hm (hgs h))]
          rfl
        simp [hzero]
    rw [hcomp] at hw
    have hprod {a b : Vector n → ℝ} (ha : ContinuousOn a Ω) (hb : Continuous b)
        (hbc : HasCompactSupport b) (hbs : tsupport b ⊆ Ω) :
        Integrable (fun x => a x * b x) := by
      apply Continuous.integrable_of_hasCompactSupport _ hbc.mul_left
      apply continuous_iff_continuousAt.mpr
      intro x
      by_cases hx : x ∈ Ω
      · exact (ha.continuousAt (hΩ.mem_nhds hx)).mul hb.continuousAt
      · have hb0 : b =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp (fun h => hx (hbs h))
        have hz : ContinuousAt (fun _ : Vector n => (0 : ℝ)) x := continuousAt_const
        apply hz.congr
        filter_upwards [hb0] with y hy
        change (0 : ℝ) = a y * b y
        change b y = 0 at hy
        simp [hy]
    have hg1 : ContDiff ℝ 1 g := hg.of_le (by simp)
    have hgs' : tsupport (partialDeriv g j) ⊆ Ω :=
      (tsupport_fderiv_apply_subset ℝ (Pi.single j 1)).trans hgs
    have h₂ : Integrable (fun x => g x * D x) := by
      simpa only [mul_comm] using hprod hD hg.continuous hgc hgs
    have hclassical : (∫ x, g x * D x) = -(∫ x, partialDeriv g j x * f x) := by
      apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      · simpa only [partialDeriv, mul_comm] using
          hprod hf.continuousOn (Korn.continuous_pd hg1 j) (Korn.hasCompactSupport_pd hgc j) hgs'
      · exact h₂
      · simpa only [mul_comm] using hprod hf.continuousOn hg.continuous hgc hgs
      · exact fun x _ => hg1.differentiable one_ne_zero x
      · exact fun x hx => (hf.contDiffAt (hΩ.mem_nhds (hgs hx))).differentiableAt one_ne_zero
    have h₁ : Integrable (fun x => g x * grad U i j x) :=
      ((φ.memLp 2 volume).integrable_mul (Lp.memLp (grad U i j)))
    have he : (∫ x, g x * grad U i j x) = ∫ x, g x * D x := by
      calc
        _ = ∫ x, grad U i j x * g x := by simp_rw [mul_comm]
        _ = -(∫ x, f x * partialDeriv g j x) := by rw [hw, neg_neg]
        _ = -(∫ x, partialDeriv g j x * f x) := by simp_rw [mul_comm]
        _ = _ := hclassical.symm
    simp only [smul_eq_mul, mul_sub, integral_sub h₁ h₂, he, sub_self])
  apply (ae_restrict_iff' hΩ.measurableSet).mpr
  filter_upwards [hz] with x hx hmem
  exact sub_eq_zero.mp (hx hmem)

/-- Global smoothness is sufficient for identifying the graph derivative
on an open set. -/
theorem grad_ae_eq_partialDeriv {U : G n} (hU : U ∈ H10 (univ : Set (Vector n)))
    {Ω : Set (Vector n)} (hΩ : IsOpen Ω) (i j : Fin n) {f : Vector n → ℝ}
    (hf : ContDiff ℝ 1 f) (hrep : (disp U i : Vector n → ℝ) =ᵐ[volume.restrict Ω] f) :
    (grad U i j : Vector n → ℝ) =ᵐ[volume.restrict Ω] partialDeriv f j :=
  grad_ae_eq_partialDeriv_of_contDiffOn hU hΩ i j hf.contDiffOn hrep

end LeanSolid.Elastostatics.Sobolev
