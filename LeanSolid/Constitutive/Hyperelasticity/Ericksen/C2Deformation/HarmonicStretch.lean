module

public import LeanSolid.Constitutive.Hyperelasticity.Ericksen.C2Deformation.Differences
import LeanSolid.Math.Calculus.Theorems
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Vanishing second partials for harmonic maps with constant stretch -/

@[expose] public section

noncomputable section
namespace LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen

open LeanSolid.Math LeanSolid.ContinuumMechanics
open LeanSolid.ContinuumMechanics.Hyperelasticity
open Spatial.Representation.Finite
open scoped ContDiff Matrix.Norms.Operator Topology Matrix
open Filter

theorem sum_sq_close {ι : Type*} [Fintype ι] [Nonempty ι] {a ε : ℝ}
    (ha0 : 0 ≤ a) (hε : 0 < ε) :
    ∃ δ > 0, ∀ u v : ι → ℝ, (∑ i, (v i)^2 = a) → (∀ i, |u i - v i| < δ) → |(∑ i, (u i)^2) - a| < ε := by
  let M : ℝ := 2 * (a+1) + 1
  let N : ℝ := Fintype.card ι
  have hM : 0 < M := by dsimp [M]; positivity
  have hN : 0 < N := by dsimp [N]; exact_mod_cast Fintype.card_pos
  let δ := min 1 (ε / (N*M))
  refine ⟨δ, lt_min (by norm_num) (div_pos hε (mul_pos hN hM)), fun u v ha h => ?_⟩
  have ht (i : ι) : |(u i)^2 - (v i)^2| < ε / N := by
    have hs : (v i)^2 ≤ a := by
      rw [← ha]
      exact Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i)
    have hv : |v i| ≤ a+1 := by nlinarith [sq_nonneg (|v i|-1), sq_abs (v i)]
    have hu : |u i| ≤ |u i - v i| + |v i| := by
      simpa using abs_add_le (u i-v i) (v i)
    have hsum : |u i+v i| ≤ M := by
      unfold M
      have hδ := (h i).trans_le (min_le_left _ _)
      linarith [abs_add_le (u i) (v i)]
    rw [show (u i)^2 - (v i)^2 = (u i-v i)*(u i+v i) by ring, abs_mul]
    calc
      _ ≤ |u i-v i| * M := mul_le_mul_of_nonneg_left hsum (abs_nonneg _)
      _ < ε / (N*M) * M := mul_lt_mul_of_pos_right ((h i).trans_le (min_le_right _ _)) hM
      _ = ε / N := by field_simp
  rw [← ha, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans_lt ?_
  calc
    _ < ∑ i : ι, ε/N := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => ht i)
    _ = ε := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      change N * (ε / N) = ε
      field_simp

theorem entry_c1_of_contDiffAt {χ : V → V} {X : V} (hχ : ContDiffAt ℝ 2 χ X)
    (p : Fin 3 × Fin 3) : ContDiffAt ℝ 1 (entry χ p) X := by
  have hc := (contDiffAt_pi.mp hχ) p.1
  exact (hc.fderiv_right (m := 1) (by norm_num)).clm_apply
    (contDiffAt_const (c := (Pi.single p.2 1 : V)))

/-- Difference quotient with step h of placement component `p.1` along reference axis `p.2`. -/
def placementDifference (χ : V → V) (h : ℝ) (p : Fin 3 × Fin 3) :=
  cartesianDifference (fun Y => χ Y p.1) p.2 h

theorem harmonic_placementDifference {Ω : Set V} {χ : V → V}
    (ho : IsOpen Ω) (hχ : ContDiffOn ℝ 2 χ Ω)
    (hF : ∀ Y ∈ Ω, tensorDivergence (deformationGradient χ) Y = 0)
    {X Y : V} {r h : ℝ} (he : Metric.closedBall X (r+r) ⊆ Ω)
    (h₀ : 0 < h) (hh : h < r) (hy : Y ∈ Metric.closedBall X r)
    (p : Fin 3 × Fin 3) :
    ContDiffAt ℝ 2 (placementDifference χ h p) Y ∧ laplacian (placementDifference χ h p) Y = 0 := by
  have hY : Y ∈ Ω := he (Metric.closedBall_subset_closedBall (by linarith) hy)
  have hZ : cartesianLine Y p.2 h ∈ Ω := by
    apply he
    have hT := dist_triangle (cartesianLine Y p.2 h) Y X
    rw [dist_cartesianLine, abs_of_pos h₀] at hT
    exact hT.trans (add_le_add hh.le hy)
  exact harmonic_cartesianDifference
    ((contDiffAt_pi.mp (hχ.contDiffAt (ho.mem_nhds hY))) p.1)
    ((contDiffAt_pi.mp (hχ.contDiffAt (ho.mem_nhds hZ))) p.1)
    (congrFun (hF Y hY) p.1) (congrFun (hF _ hZ) p.1)

theorem placementDifference_uniform {Ω : Set V} {χ : V → V} (ho : IsOpen Ω)
    (hχ : ContDiffOn ℝ 2 χ Ω) {X : V} {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε)
    (he : Metric.closedBall X (r+r) ⊆ Ω) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ Y ∈ Metric.closedBall X r, ∀ p,
      |placementDifference χ h p Y - entry χ p Y| < ε := by
  have hd (p : Fin 3 × Fin 3) : DifferentiableOn ℝ (fun Y => χ Y p.1) Ω :=
    fun Y hy => ((contDiffAt_pi.mp (hχ.contDiffAt (ho.mem_nhds hy)) p.1).differentiableAt
      (by norm_num)).differentiableWithinAt
  have hc (p : Fin 3 × Fin 3) : ContinuousOn (entry χ p) Ω :=
    fun Y hy => (entry_c1_of_contDiffAt (hχ.contDiffAt (ho.mem_nhds hy)) p).continuousAt.continuousWithinAt
  have h := Filter.eventually_all.mpr (fun p : Fin 3 × Fin 3 =>
    cartesianDifference_uniform hr ho he (hd p) p.2 (hc p) hε)
  exact h.mono fun _ hh _ hy p => hh p _ hy

theorem partial_placementDifference_uniform {Ω : Set V} {χ : V → V} (ho : IsOpen Ω)
    (hχ : ContDiffOn ℝ 2 χ Ω) {X : V} {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε)
    (he : Metric.closedBall X (r+r) ⊆ Ω) (p : Fin 3 × Fin 3) (k : Fin 3) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ Y ∈ Metric.closedBall X r,
      |partialDeriv (placementDifference χ h p) k Y - partialDeriv (entry χ p) k Y| < ε := by
  let f (Y : V) := χ Y p.1
  have hc (Y : V) (hy : Y ∈ Ω) : ContDiffAt ℝ 2 f Y :=
    (contDiffAt_pi.mp (hχ.contDiffAt (ho.mem_nhds hy))) p.1
  have he1 (Y : V) (hy : Y ∈ Ω) :
      ContDiffAt ℝ 1 (partialDeriv f k) Y :=
    (hc Y hy).fderiv_right (m := 1) (by norm_num) |>.clm_apply
      (contDiffAt_const (c := (Pi.single k 1 : V)))
  have hD : DifferentiableOn ℝ (partialDeriv f k) Ω := fun Y hy =>
    ((he1 Y hy).differentiableAt one_ne_zero).differentiableWithinAt
  have hC : ContinuousOn (partialDeriv (partialDeriv f k) p.2) Ω := by
    intro Y hy
    exact (((he1 Y hy).fderiv_right (m := 0) (by norm_num)).clm_apply
      (contDiffAt_const (c := (Pi.single p.2 1 : V)))).continuousAt.continuousWithinAt
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr),
    cartesianDifference_uniform hr ho he hD p.2 hC hε] with h hh hh' hclose Y hy
  have hY : Y ∈ Ω := he (Metric.closedBall_subset_closedBall (by linarith) hy)
  have hZ : cartesianLine Y p.2 h ∈ Ω := by
    apply he
    have hT := dist_triangle (cartesianLine Y p.2 h) Y X
    rw [dist_cartesianLine, abs_of_pos hh] at hT
    exact hT.trans (add_le_add hh'.le hy)
  unfold placementDifference
  change |partialDeriv (cartesianDifference f p.2 h) k Y - partialDeriv (partialDeriv f p.2) k Y| < ε
  rw [partial_cartesianDifference ((hc Y hY).differentiableAt (by norm_num))
    ((hc _ hZ).differentiableAt (by norm_num)), partial_partial_comm_at (hc Y hY)]
  exact hclose Y hy

theorem gradient_partials_zero_of_harmonic_stretch
    {Ω : Set V} {χ : V → V} (ho : IsOpen Ω) (hχ : ContDiffOn ℝ 2 χ Ω)
    (hF : ∀ X ∈ Ω, tensorDivergence (deformationGradient χ) X = 0)
    {a : ℝ} (ha : ∀ X ∈ Ω, stretchSq χ X = a) :
    ∀ X ∈ Ω, ∀ (p : Fin 3 × Fin 3) (k : Fin 3), partialDeriv (entry χ p) k X = 0 := by
  intro X hx p k
  by_contra hn
  let G := partialDeriv (entry χ p) k
  let s := |G X| / 4
  have hs : 0 < s := div_pos (abs_pos.mpr hn) (by norm_num)
  have hC : ContinuousAt G X :=
    (((entry_c1_of_contDiffAt (hχ.contDiffAt (ho.mem_nhds hx)) p).fderiv_right (m := 0)
      (by norm_num)).clm_apply (contDiffAt_const (c := (Pi.single k 1 : V)))).continuousAt
  have hnear : ∀ᶠ Y in 𝓝 X, Y ∈ Ω ∧ |G Y - G X| < s := by
    have hmem : ∀ᶠ Y in 𝓝 X, Y ∈ Ω := ho.mem_nhds hx
    exact hmem.and (hC.eventually (Metric.ball_mem_nhds (G X) hs))
  obtain ⟨R, hR, hR'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hnear
  let r := R/2
  have hr : 0 < r := by dsimp [r]; positivity
  have hb : r+r = R := by dsimp [r]; ring
  have he : Metric.closedBall X (r+r) ⊆ Ω := by
    rw [hb]
    exact fun Y hy => (hR' hy).1
  have hnear' (Y : V) (hy : Y ∈ Metric.closedBall X r) : |G Y - G X| < s :=
    (hR' (Metric.closedBall_subset_closedBall (show r ≤ R by linarith) hy)).2
  let b := 2*s^2
  have hb' : 0 < b := by dsimp [b]; positivity
  have hsq (Y : V) (hy : Y ∈ Ω) : ∑ l, (entry χ l Y)^2 = a :=
    (stretchSq_eq_sum χ Y).symm.trans (ha Y hy)
  have ha0 : 0 ≤ a := by rw [← hsq X hx]; positivity
  obtain ⟨δ, hδ, hδ'⟩ := sum_sq_close (ι := Fin 3 × Fin 3) ha0
    (show 0 < (b/12)*r^2/4 by positivity)
  have hchoose : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < h ∧ h < r ∧
      (∀ Y ∈ Metric.closedBall X r, ∀ l,
        |placementDifference χ h l Y - entry χ l Y| < δ) ∧
      ∀ Y ∈ Metric.closedBall X r,
        |partialDeriv (placementDifference χ h p) k Y - G Y| < s := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr),
      placementDifference_uniform ho hχ hr hδ he,
      partial_placementDifference_uniform ho hχ hr hs he p k] with h h₀ h₁ h₂ h₃
    exact ⟨h₀, h₁, h₂, h₃⟩
  obtain ⟨h, h₀, hh, hclose, hclose'⟩ := hchoose.exists
  let U := placementDifference χ h
  let S (Y : V) := ∑ l, (U l Y)^2
  have hU (Y : V) (hy : Y ∈ Metric.closedBall X r) (l : Fin 3 × Fin 3) :=
    harmonic_placementDifference ho hχ hF he h₀ hh hy l
  apply laplacian_barrier (f := S) (a := a) hr hb'
  · exact fun Y hy => ContDiffAt.sum (fun l _ => (hU Y hy l).1.pow 2)
  · intro Y hy
    have hy' := Metric.ball_subset_closedBall hy
    have hf (l : Fin 3 × Fin 3) (Z : V) (hz : Z ∈ Metric.ball X r) :
        ContDiffAt ℝ 2 (U l) Z := (hU Z (Metric.ball_subset_closedBall hz) l).1
    have heq : laplacian S Y = 2 * ∑ l, ∑ i, (partialDeriv (U l) i Y)^2 := by
      unfold S
      rw [laplacian_sum Metric.isOpen_ball (u := fun l Z => (U l Z)^2)
        (fun l Z hz => (hf l Z hz).pow 2) hy, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ =>
        laplacian_square Metric.isOpen_ball (hf l) hy (hU Y hy' l).2
    have hs' : s ≤ |partialDeriv (U p) k Y| := by
      have ha := abs_add_le (G X - G Y) (G Y - partialDeriv (U p) k Y)
      rw [sub_add_sub_cancel, abs_sub_comm (G X) (G Y),
        abs_sub_comm (G Y) (partialDeriv (U p) k Y)] at ha
      have h1 := hnear' Y hy'
      have h2 := hclose' Y hy'
      change |partialDeriv (U p) k Y - G Y| < s at h2
      have h3 : |G X| = 4*s := by dsimp [s]; ring
      have h4 : |G X| ≤ |G X - partialDeriv (U p) k Y| + |partialDeriv (U p) k Y| := by
        simpa using abs_add_le (G X - partialDeriv (U p) k Y) (partialDeriv (U p) k Y)
      linarith only [ha, h1, h2, h3, h4, hs]
    have hsq' : s^2 ≤ (partialDeriv (U p) k Y)^2 := by
      nlinarith [sq_abs (partialDeriv (U p) k Y), abs_nonneg (partialDeriv (U p) k Y)]
    have hi := Finset.single_le_sum (fun i (_ : i ∈ Finset.univ) =>
      sq_nonneg (partialDeriv (U p) i Y)) (Finset.mem_univ k)
    have hl : (∑ i, (partialDeriv (U p) i Y)^2) ≤
        ∑ l, ∑ i, (partialDeriv (U l) i Y)^2 :=
      Finset.single_le_sum (fun l _ =>
        Finset.sum_nonneg (fun i _ => sq_nonneg (partialDeriv (U l) i Y))) (Finset.mem_univ p)
    rw [heq]
    exact mul_le_mul_of_nonneg_left (hsq'.trans (hi.trans hl)) (by norm_num)
  · intro Y hy
    have hY := he (Metric.closedBall_subset_closedBall (by linarith) hy)
    exact hδ' (fun l => U l Y) (fun l => entry χ l Y) (hsq Y hY) (hclose Y hy)

end LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen
