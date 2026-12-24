module

public import LeanSolid.Constitutive.Hyperelasticity.Ericksen.Definitions
import LeanSolid.Math.Calculus.Theorems
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Local Cartesian calculus. Ambient derivatives at an interior point depend only
on the germ there, so no regularity outside the body is needed. -/

public section

noncomputable section

namespace LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen

open LeanSolid.Math LeanSolid.ContinuumMechanics
open scoped ContDiff Topology Matrix
open Filter

variable {Ω : Set V} {χ : V → V} {X : V}

variable {f g : V → ℝ} {ι : Type} [Fintype ι]

/-- Local product rule in a material coordinate direction. -/
theorem partial_mul_at (hf : DifferentiableAt ℝ f X) (hg : DifferentiableAt ℝ g X)
    (k : Fin 3) :
    partialDeriv (fun Y => f Y * g Y) k X =
      f X * partialDeriv g k X + g X * partialDeriv f k X := by
  unfold partialDeriv
  rw [fderiv_fun_mul hf hg]
  rfl

/-- Commute a material derivative with a finite sum at a point. -/
theorem partial_sum_at {u : ι → V → ℝ} (hu : ∀ i, DifferentiableAt ℝ (u i) X)
    (k : Fin 3) :
    partialDeriv (fun Y => ∑ i, u i Y) k X = ∑ i, partialDeriv (u i) k X := by
  unfold partialDeriv
  rw [fderiv_fun_sum (A := u) (fun i _ => hu i), sum_apply]

/-- Replace a scalar field by an equal field on a neighborhood before differentiating. -/
theorem partial_congr_at (h : f =ᶠ[𝓝 X] g) (k : Fin 3) :
    partialDeriv f k X = partialDeriv g k X := by
  unfold partialDeriv
  rw [h.fderiv_eq]

/-- A C² scalar field has differentiable first partials at that point. -/
theorem partial_diff_at (h : ContDiffAt ℝ 2 f X) (k : Fin 3) :
    DifferentiableAt ℝ (partialDeriv f k) X :=
  ((h.fderiv_right (m := 1) (by norm_num)).clm_apply
    (contDiffAt_const (c := (Pi.single k (1 : ℝ) : V)))).differentiableAt one_ne_zero

/-- C³ gives the two derivatives of each gradient entry needed below. -/
theorem partial_c2_at (h : ContDiffAt ℝ 3 f X) (k : Fin 3) :
    ContDiffAt ℝ 2 (partialDeriv f k) X :=
  (h.fderiv_right (by norm_num : (2 : ℕ∞ω) + 1 ≤ 3)).clm_apply contDiffAt_const

/-- On an open set, the first partials of a C³ harmonic function are harmonic. -/
theorem harmonic_partial (ho : IsOpen Ω) (hf : ∀ Y ∈ Ω, ContDiffAt ℝ 3 f Y)
    (hh : ∀ Y ∈ Ω, laplacian f Y = 0) (hx : X ∈ Ω) (j : Fin 3) :
    laplacian (partialDeriv f j) X = 0 := by
  have hz : laplacian f =ᶠ[𝓝 X] fun _ => 0 :=
    Filter.eventually_of_mem (ho.mem_nhds hx) hh
  have hdiff (k : Fin 3) : DifferentiableAt ℝ (partialDeriv (partialDeriv f k) k) X :=
    partial_diff_at (partial_c2_at (hf X hx) k) k
  calc
    _ = ∑ k, partialDeriv (partialDeriv (partialDeriv f k) k) j X := by
      apply Finset.sum_congr rfl
      intro k _
      have he : partialDeriv (partialDeriv f j) k =ᶠ[𝓝 X]
          partialDeriv (partialDeriv f k) j := by
        filter_upwards [ho.mem_nhds hx] with Y hy
        exact partial_partial_comm_at ((hf Y hy).of_le (by norm_num)) j k
      rw [partial_congr_at he k, partial_partial_comm_at (partial_c2_at (hf X hx) k) j k]
    _ = partialDeriv (laplacian f) j X :=
      (partial_sum_at (u := fun k => partialDeriv (partialDeriv f k) k) hdiff j).symm
    _ = 0 := by rw [partial_congr_at hz j, partial_const]

/-- The Laplacian of the square of a harmonic scalar field is twice its gradient norm squared. -/
theorem laplacian_square (ho : IsOpen Ω) (hf : ∀ Y ∈ Ω, ContDiffAt ℝ 2 f Y)
    (hx : X ∈ Ω) (hh : laplacian f X = 0) :
    laplacian (fun Y => (f Y) ^ 2) X = 2 * ∑ k, (partialDeriv f k X) ^ 2 := by
  have hd (Y) (hy : Y ∈ Ω) := (hf Y hy).differentiableAt (by norm_num)
  calc
    _ = ∑ k, (2 * (partialDeriv f k X) ^ 2 +
          (2 * f X) * partialDeriv (partialDeriv f k) k X) := by
      apply Finset.sum_congr rfl
      intro k _
      have he : partialDeriv (fun Y => (f Y) ^ 2) k =ᶠ[𝓝 X]
          fun Y => 2 * (f Y * partialDeriv f k Y) := by
        filter_upwards [ho.mem_nhds hx] with Y hy
        simp only [pow_two, partial_mul_at (hd Y hy) (hd Y hy), two_mul]
      have hk := partial_diff_at (hf X hx) k
      rw [partial_congr_at he k, partial_const_mul_at (f := fun Y => f Y * partialDeriv f k Y)
        2 ((hd X hx).mul hk) k,
        partial_mul_at (hd X hx) hk]
      ring
    _ = _ := by
      unfold laplacian at hh
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hh, mul_zero, add_zero]

/-- The Cartesian Laplacian distributes over finite sums on an open set. -/
theorem laplacian_sum (ho : IsOpen Ω) {u : ι → V → ℝ}
    (hu : ∀ i Y, Y ∈ Ω → ContDiffAt ℝ 2 (u i) Y) (hx : X ∈ Ω) :
    laplacian (fun Y => ∑ i, u i Y) X = ∑ i, laplacian (u i) X := by
  unfold laplacian
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  have he : partialDeriv (fun Y => ∑ i, u i Y) k =ᶠ[𝓝 X]
      fun Y => ∑ i, partialDeriv (u i) k Y := by
    filter_upwards [ho.mem_nhds hx] with Y hy
    exact partial_sum_at (fun i => (hu i Y hy).differentiableAt (by norm_num)) k
  rw [partial_congr_at he k]
  exact partial_sum_at (u := fun i => partialDeriv (u i) k)
    (fun i => partial_diff_at (hu i X hx) k) k

/-- On a connected open set, zero coordinate partials suffice for global constancy. -/
theorem constant_of_partials (hΩ : IsBody Ω) (hf : ∀ Y ∈ Ω, DifferentiableAt ℝ f Y)
    (hp : ∀ Y ∈ Ω, ∀ k, partialDeriv f k Y = 0) :
    ∃ a, ∀ Y ∈ Ω, f Y = a := by
  apply hΩ.1.exists_is_const_of_fderiv_eq_zero hΩ.2.isPreconnected
    (fun Y hy => (hf Y hy).differentiableWithinAt)
  intro Y hy
  change fderiv ℝ f Y = 0
  apply ContinuousLinearMap.coe_injective
  apply (Pi.basisFun ℝ (Fin 3)).ext
  intro k
  rw [Pi.basisFun_apply]
  exact hp Y hy k

/-- A scalar function constant on an open set has zero Laplacian there. -/
theorem laplacian_of_constant_on (ho : IsOpen Ω) {a : ℝ}
    (hf : ∀ Y ∈ Ω, f Y = a) (hx : X ∈ Ω) : laplacian f X = 0 := by
  apply Finset.sum_eq_zero
  intro k _
  have he : partialDeriv f k =ᶠ[𝓝 X] fun _ => 0 := by
    filter_upwards [ho.mem_nhds hx] with Y hy
    have h : f =ᶠ[𝓝 Y] fun _ => a := Filter.eventually_of_mem (ho.mem_nhds hy) hf
    rw [partial_congr_at h k, partial_const]
  rw [partial_congr_at he k, partial_const]

/-- A harmonic family with constant sum of squares has vanishing first derivatives. -/
theorem flat_harmonic_family (ho : IsOpen Ω) {u : ι → V → ℝ} {a : ℝ}
    (hu : ∀ i Y, Y ∈ Ω → ContDiffAt ℝ 2 (u i) Y)
    (hh : ∀ i Y, Y ∈ Ω → laplacian (u i) Y = 0)
    (hc : ∀ Y ∈ Ω, ∑ i, (u i Y) ^ 2 = a) (hx : X ∈ Ω) (i : ι) (k : Fin 3) :
    partialDeriv (u i) k X = 0 := by
  have hz := laplacian_of_constant_on (f := fun Y => ∑ i, (u i Y) ^ 2) ho hc hx
  rw [laplacian_sum (u := fun i Y => (u i Y) ^ 2) ho
    (fun l Y hy => (hu l Y hy).pow 2) hx] at hz
  have he (l : ι) := laplacian_square ho (hu l) hx (hh l X hx)
  simp only [he, ← Finset.mul_sum] at hz
  have hsum := (mul_eq_zero.mp hz).resolve_left (by norm_num)
  have hi := (Finset.sum_eq_zero_iff_of_nonneg
    (fun l _ => Finset.sum_nonneg (fun j _ => sq_nonneg (partialDeriv (u l) j X)))).mp
    hsum i (Finset.mem_univ _)
  exact (Finset.sum_sq_eq_zero_iff _ (fun j => partialDeriv (u i) j X)).mp hi k
    (Finset.mem_univ _)

end LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen
