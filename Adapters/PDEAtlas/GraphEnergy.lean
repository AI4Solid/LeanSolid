import Adapters.PDEAtlas.TraceEstimate
import Adapters.PDEAtlas.Graph

open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open LeanSolid.Elastostatics.Sobolev.Domain
noncomputable section
namespace LeanSolid.PDEAtlas
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
  (hb : Bornology.IsBounded (coordinates '' Ω))

def directionRow (i : Fin n) (v : EuclideanSpace ℝ (Fin n)) :
    Jet (coordinates '' Ω) →L[ℝ] DerivLp n 2 Ω :=
  ∑ j, v j • rowMap Ω i (singleDerivIndex n j)

theorem directionRow_smooth (w : smoothFields n) (i : Fin n) (v : EuclideanSpace ℝ (Fin n)) :
    (directionRow Ω i v (smoothGraph hb w) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω]
      fun x => fderiv ℝ (w.val i ∘ coordinates) x v := by
  let F := w.val i ∘ coordinates
  have hv : ∑ j, v j • EuclideanSpace.single j (1 : ℝ) = v := by
    ext k
    simp [Pi.single_apply]
  simp only [directionRow, sum_apply, smul_apply]
  refine (Lp.coeFn_finsetSum _ _).trans ?_
  have h (j : Fin n) :
      (⇑(v j • rowMap Ω i (singleDerivIndex n j) (smoothGraph hb w))) =ᵐ[volume.restrict Ω]
        fun x => v j • fderiv ℝ F x (EuclideanSpace.single j 1) := by
    refine (Lp.coeFn_smul _ _).trans ?_
    have he := smooth_row Ω hb w i (singleDerivIndex n j)
    rw [singleDerivIndex_toList] at he
    filter_upwards [he] with x hx
    exact congrArg (fun t : ℝ => v j • t) hx
  filter_upwards [ae_all_iff.mpr h] with x hx
  simp only [Finset.sum_apply, hx]
  simpa only [map_sum, map_smul] using congrArg (fderiv ℝ F x) hv

theorem row_sq {α : Type*} [MeasurableSpace α] {μ : Measure α} (u : Lp ℝ 2 μ)
    {f : α → ℝ} (he : ⇑u =ᵐ[μ] f) : (∫ x, f x ^ 2 ∂μ) = ‖u‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [he] with x hx
  rw [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

theorem graph_energy (hΩ : Bornology.IsBounded Ω) (i : Fin n) (v : EuclideanSpace ℝ (Fin n)) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ w : smoothFields n,
      (∫ x in Ω, ((w.val i ∘ coordinates) x)^2 + (fderiv ℝ (w.val i ∘ coordinates) x v)^2)
        ≤ D * ‖smoothGraph hb w‖^2 := by
  let A := rowMap Ω i (baseIndex n 1)
  let B := directionRow Ω i v
  refine ⟨‖A‖^2 + ‖B‖^2, by positivity, ?_⟩
  intro w
  let u := smoothGraph hb w
  have he : ⇑(A u) =ᵐ[volume.restrict Ω] w.val i ∘ coordinates := by
    have h := smooth_row Ω hb w i (baseIndex n 1)
    rw [baseIndex_toList] at h
    exact h
  have hf : ContDiff ℝ 1 (w.val i ∘ coordinates) :=
    ((w.property i).of_le (by simp)).comp coordinates.contDiff
  have int {g : EuclideanSpace ℝ (Fin n) → ℝ} (h : Continuous g) :
      IntegrableOn (fun x => g x ^ 2) Ω :=
    ((h.pow 2).continuousOn.integrableOn_compact hΩ.isCompact_closure).mono_set subset_closure
  rw [integral_add (int hf.continuous)
    (int ((hf.continuous_fderiv one_ne_zero).clm_apply (continuous_const (y := v))))]
  rw [row_sq (A u) he, row_sq (B u) (directionRow_smooth Ω hb w i v), add_mul,
    ← mul_pow, ← mul_pow]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm u) 2)
    (pow_le_pow_left₀ (norm_nonneg _) (B.le_opNorm u) 2)

theorem smooth_trace_sq (ho : IsOpen Ω) (hΩ : Bornology.IsBounded Ω)
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsFiniteMeasure μ]
    {N : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hm : Measurable N)
    (hs : ∀ᵐ x ∂μ, x ∈ frontier Ω ∧ ‖N x‖ = 1)
    (hl : ∀ x ∈ frontier Ω, ∃ p : LeanSolid.Math.LipschitzPatch Ω, x ∈ p.region ∧
      μ.restrict p.region = (graphArea p).restrict p.region ∧
      N =ᵐ[μ.restrict p.region] graphNormal p) (i : Fin n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : smoothFields n,
      (∫ x, (w.val i (coordinates x))^2 ∂μ) ≤ C * ‖smoothGraph hb w‖^2 :=
  trace_estimate ho hΩ hm hs hl (fun w : smoothFields n => w.val i ∘ coordinates)
    (fun w => ((w.property i).of_le (by simp)).comp coordinates.contDiff)
    (fun w => ‖smoothGraph hb w‖^2) (graph_energy Ω hb hΩ i)

end LeanSolid.PDEAtlas
