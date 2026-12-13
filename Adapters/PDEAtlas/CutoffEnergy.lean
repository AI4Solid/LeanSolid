import Adapters.PDEAtlas.GraphEnergy
import Adapters.PDEAtlas.MixedDensity
import LeanSolid.Math.DistanceCutoff
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

open MeasureTheory Set Metric LeanSolid.Elastostatics.Sobolev.Domain
open scoped ContDiff
noncomputable section
namespace LeanSolid.PDEAtlas
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 250000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin n)

def layerMass (Ω D : Set X) (r : ℝ) (f : X → ℝ) : ℝ :=
  ∫ x in Ω, {y | infDist y D ≤ 4*r}.indicator (fun y => f y ^ 2) x

theorem cutoff_integral {Ω D : Set X} (hb : Bornology.IsBounded Ω)
    {χ f : X → ℝ} (hχ : ContDiff ℝ ∞ χ) (hf : ContDiff ℝ ∞ f)
    {r : ℝ} (hc : ∀ x, χ x ∈ Icc (0 : ℝ) 1)
    (hout : ∀ x, 4*r ≤ infDist x D → χ x = 1)
    (hd : ∀ x, ‖fderiv ℝ χ x‖ ≤ r⁻¹) (v : X) (hv : ‖v‖ ≤ 1) :
    (∫ x in Ω, (χ x * f x - f x)^2) ≤ layerMass Ω D r f ∧
    (∫ x in Ω, (χ x * f x)^2) ≤ (∫ x in Ω, f x ^ 2) ∧
    (∫ x in Ω, (fderiv ℝ (χ * f) x v)^2) ≤
      2 * (∫ x in Ω, (fderiv ℝ f x v)^2) + 2 * r⁻¹ ^ 2 * layerMass Ω D r f := by
  have int {g : X → ℝ} (h : Continuous g) : IntegrableOn (fun x => g x ^ 2) Ω :=
    ((h.pow 2).continuousOn.integrableOn_compact hb.isCompact_closure).mono_set subset_closure
  have der {g : X → ℝ} (h : ContDiff ℝ ∞ g) : Continuous (fun x => fderiv ℝ g x v) :=
    (h.continuous_fderiv (by simp)).clm_apply continuous_const
  have im := (int hf.continuous).indicator
    (show MeasurableSet {y | infDist y D ≤ 4*r} from
      measurableSet_le (continuous_infDist_pt D).measurable measurable_const)
  have h := fun x => LeanSolid.Math.cutoff_error_sq hc hout hd f x v hv
  have hmul (x : X) (a : ℝ) : (χ x * a)^2 ≤ a^2 := by
    rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith [(hc x).1,(hc x).2])
  refine ⟨integral_mono (int ((hχ.continuous.mul hf.continuous).sub hf.continuous)) im
    (fun x => (h x).1), integral_mono (int (hχ.continuous.mul hf.continuous))
      (int hf.continuous) (fun x => hmul x _), ?_⟩
  unfold layerMass
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add
    ((int (der hf)).const_mul _) (im.const_mul _)]
  apply integral_mono (int (der (show ContDiff ℝ ∞ (χ * f) from hχ.mul hf)))
    (((int (der hf)).const_mul _).add (im.const_mul _))
  intro x
  have d := ((hχ.differentiable (by simp) x).hasFDerivAt.mul
    (hf.differentiable (by simp) x).hasFDerivAt).fderiv
  simp only [d, add_apply, smul_apply, smul_eq_mul, Pi.add_apply]
  nlinarith only [hmul x (fderiv ℝ f x v), (h x).2,
    sq_nonneg (χ x * fderiv ℝ f x v - f x * fderiv ℝ χ x v)]

def masked (χ : X → ℝ) (hχ : ContDiff ℝ ∞ χ) (w : smoothFields n) : smoothFields n :=
  ⟨fun i => (χ ∘ coordinates.symm) * w.val i, fun i =>
    (hχ.comp coordinates.symm.contDiff).mul (w.property i)⟩

theorem masked_pull (χ : X → ℝ) (hχ : ContDiff ℝ ∞ χ) (w : smoothFields n) (i : Fin n) :
    (masked χ hχ w).val i ∘ coordinates = χ * (w.val i ∘ coordinates) := by
  funext x
  simp [masked]

variable {Ω : Set (EuclideanSpace ℝ (Fin n))} (b : Bornology.IsBounded (coordinates '' Ω))

theorem value_sq (w : smoothFields n) (i : Fin n) :
    ‖(smoothGraph b w).fst i‖ ^ 2 = ∫ x in Ω, ((w.val i ∘ coordinates) x)^2 := by
  refine (row_sq _ (smoothComponent b w i).coeFn_toLp).symm.trans ?_
  rw [← (coordinates_measurePreservingOn Ω).integral_comp
      coordinates.toHomeomorph.toMeasurableEquiv.measurableEmbedding]
  rfl

theorem derivative_sq (w : smoothFields n) (i j : Fin n) :
    ‖(smoothGraph b w).snd i j‖ ^ 2 =
      ∫ x in Ω, (fderiv ℝ (w.val i ∘ coordinates) x (EuclideanSpace.single j 1))^2 := by
  refine (row_sq _ (smoothDerivative b w i j).coeFn_toLp).symm.trans ?_
  rw [← (coordinates_measurePreservingOn Ω).integral_comp
      coordinates.toHomeomorph.toMeasurableEquiv.measurableEmbedding]
  simp only [coordinates_partial _ _ ((w.property i).differentiable (by simp) _)]

theorem masked_estimates (hb : Bornology.IsBounded Ω) {D : Set X} {χ : X → ℝ}
    (hχ : ContDiff ℝ ∞ χ) {r : ℝ} (hr : 0 < r)
    (hc : ∀ x, χ x ∈ Icc (0 : ℝ) 1)
    (hout : ∀ x, 4*r ≤ infDist x D → χ x = 1)
    (hd : ∀ x, ‖fderiv ℝ χ x‖ ≤ r⁻¹)
    (w : smoothFields n) (M : ℝ)
    (hl : ∀ i, layerMass Ω D r (w.val i ∘ coordinates) ≤ M*r^2) :
    dist (smoothGraph b (masked χ hχ w)).fst (smoothGraph b w).fst ^ 2 ≤ n * (M*r^2) ∧
    ‖smoothGraph b (masked χ hχ w)‖ ^ 2 ≤
      2 * ‖smoothGraph b w‖ ^ 2 + n * (n * (2*M)) := by
  let u := masked χ hχ w
  have he (i : Fin n) (v : X) (hv : ‖v‖ ≤ 1) :=
    cutoff_integral hb hχ ((w.property i).comp coordinates.contDiff) hc hout hd v hv
  constructor
  · rw [dist_eq_norm, PiLp.norm_sq_eq_of_L2]
    have hdif (i : Fin n) :
        ‖((smoothGraph b u).fst - (smoothGraph b w).fst) i‖^2 ≤ M*r^2 := by
      have hh := value_sq b (u - w) i
      rw [map_sub] at hh
      refine hh.trans_le ?_
      have hfun : (u - w).val i ∘ coordinates =
          χ * (w.val i ∘ coordinates) - (w.val i ∘ coordinates) := by
        change u.val i ∘ coordinates - w.val i ∘ coordinates = _
        rw [masked_pull]
      rw [hfun]
      exact (he i 0 (by simp)).1.trans (hl i)
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hdif i)
  · have hval (i : Fin n) : ‖(smoothGraph b u).fst i‖^2 ≤ ‖(smoothGraph b w).fst i‖^2 := by
      rw [value_sq, value_sq, masked_pull]
      exact (he i 0 (by simp)).2.1
    have hgrad (i j : Fin n) : ‖(smoothGraph b u).snd i j‖^2 ≤
        2 * ‖(smoothGraph b w).snd i j‖^2 + 2*M := by
      rw [derivative_sq, derivative_sq, masked_pull]
      refine (he i (EuclideanSpace.single j 1) (by simp [EuclideanSpace.single,
        PiLp.norm_single])).2.2.trans ?_
      apply add_le_add le_rfl
      refine (mul_le_mul_of_nonneg_left (hl i) (by positivity : 0 ≤ 2 * r⁻¹^2)).trans ?_
      exact le_of_eq (by field_simp)
    have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
      Finset.sum_le_sum (s := Finset.univ) (fun j _ => hgrad i j))
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2, mul_add, add_assoc]
    apply add_le_add
    · rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      exact (Finset.sum_le_sum (fun i _ => hval i)).trans
        (le_mul_of_one_le_left (by positivity) (by norm_num))
    · simpa only [PiLp.norm_sq_eq_of_L2, mul_left_comm, u] using hs

end LeanSolid.PDEAtlas
