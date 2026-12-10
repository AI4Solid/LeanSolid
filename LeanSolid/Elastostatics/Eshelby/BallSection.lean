module

public import LeanSolid.Math.Definitions
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-! # Transverse sections of the normalized three-dimensional ball -/

@[expose] public section

namespace LeanSolid.Elastostatics.Eshelby

open LeanSolid.Math MeasureTheory Set

/-- The section at axial distance `s` is a disk with squared radius `1-s²`
when `|s| < 1`. Its area vanishes otherwise. -/
theorem volume_ballSection (s : ℝ) :
    volume {y : Vector 2 | s ^ 2 + ∑ i, (y i) ^ 2 < 1} =
      ENNReal.ofReal ((1 - s ^ 2) * Real.pi) := by
  by_cases h : 0 < 1 - s ^ 2
  · have hset : {y : Vector 2 | s ^ 2 + ∑ i, (y i) ^ 2 < 1} =
        (WithLp.toLp 2) ⁻¹' (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt (1 - s ^ 2))) := by
      ext y
      change (s ^ 2 + ∑ i, (y i) ^ 2 < 1) ↔ _
      rw [mem_preimage, Metric.mem_ball, dist_zero_right,
        ← sq_lt_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _),
        Real.sq_sqrt h.le, EuclideanSpace.real_norm_sq_eq]
      change (s ^ 2 + ∑ i, (y i) ^ 2 < 1) ↔ (∑ i, (y i) ^ 2) < 1 - s ^ 2
      constructor <;> intro hy <;> linarith
    rw [hset, (PiLp.volume_preserving_toLp (Fin 2)).measure_preimage
      Metric.isOpen_ball.measurableSet.nullMeasurableSet,
      EuclideanSpace.volume_ball_fin_two, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
      Real.sq_sqrt h.le, ← ENNReal.ofReal_mul h.le]
  · have hn : 1 - s ^ 2 ≤ 0 := le_of_not_gt h
    have hempty : {y : Vector 2 | s ^ 2 + ∑ i, (y i) ^ 2 < 1} = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro y hy
      have hy₀ : 0 ≤ ∑ i, (y i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg (y i)
      change s ^ 2 + ∑ i, (y i) ^ 2 < 1 at hy
      linarith
    rw [hempty, measure_empty, ENNReal.ofReal_eq_zero.mpr (mul_nonpos_of_nonpos_of_nonneg hn Real.pi_pos.le)]

/-- The Cartesian marginal of uniform volume on the unit ball has the
parabolic disk-area density. This is the aligned slice formula used for
the Fourier construction. -/
theorem map_coordinate_volume_unitBall (i : Fin 3) :
    Measure.map (fun x : Vector 3 => x i) (volume.restrict {x | ∑ j, (x j) ^ 2 < 1}) =
      volume.withDensity (fun s : ℝ => ENNReal.ofReal ((1 - s ^ 2) * Real.pi)) := by
  ext t ht
  let E := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) i
  let D : Set (ℝ × Vector 2) := {p | p.1 ∈ t ∧ p.1 ^ 2 + ∑ j, (p.2 j) ^ 2 < 1}
  have hcont : Continuous (fun p : ℝ × Vector 2 => p.1 ^ 2 + ∑ j, (p.2 j) ^ 2) := by
    exact (continuous_fst.pow 2).add (continuous_finsetSum _ fun j _ =>
      ((continuous_apply j).comp continuous_snd).pow 2)
  have hD : MeasurableSet D := (measurable_fst ht).inter
    (isOpen_lt hcont continuous_const).measurableSet
  have hpre : E ⁻¹' D = (fun x : Vector 3 => x i) ⁻¹' t ∩ {x | ∑ j, (x j) ^ 2 < 1} := by
    ext x
    change (x i ∈ t ∧ (x i) ^ 2 + ∑ j, (x (i.succAbove j)) ^ 2 < 1) ↔
      (x i ∈ t ∧ ∑ j, (x j) ^ 2 < 1)
    rw [Fin.sum_univ_succAbove (fun j => (x j) ^ 2) i]
  have hE : MeasurePreserving E volume
      ((volume : Measure ℝ).prod (volume : Measure (Vector 2))) :=
    volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) i
  rw [Measure.map_apply (measurable_pi_apply i) ht,
    Measure.restrict_apply (measurable_pi_apply i ht), ← hpre,
    hE.measure_preimage hD.nullMeasurableSet, Measure.prod_apply hD,
    withDensity_apply _ ht, ← lintegral_indicator ht]
  apply lintegral_congr
  intro s
  change volume {y : Vector 2 | s ∈ t ∧ s ^ 2 + ∑ j, (y j) ^ 2 < 1} =
    t.indicator (fun s : ℝ => ENNReal.ofReal ((1 - s ^ 2) * Real.pi)) s
  by_cases hs : s ∈ t
  · simpa [hs] using volume_ballSection s
  · simp [hs]

/-- The unit-ball section density in any unit direction, obtained by an
orthogonal change of coordinates. -/
theorem map_unitProjection_volume_unitBall (n : EuclideanSpace ℝ (Fin 3)) (hn : ‖n‖ = 1) :
    Measure.map (fun x => inner ℝ n x) (volume.restrict (Metric.ball 0 1)) =
      volume.withDensity (fun s : ℝ => ENNReal.ofReal ((1 - s ^ 2) * Real.pi)) := by
  let u : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  have hu : ‖u‖ = ‖n‖ := by simp [u, hn, EuclideanSpace.single, PiLp.norm_single]
  let T := (ℝ ∙ (u - n))ᗮ.reflection
  have hT : T u = n := Submodule.reflection_sub hu
  have hpre : T ⁻¹' Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1 = Metric.ball 0 1 := by
    ext x
    simp [Metric.mem_ball, dist_zero_right]
  have hp := T.measurePreserving.restrict_preimage
    (s := Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) Metric.isOpen_ball.measurableSet
  rw [hpre] at hp
  have hinter : Measurable (fun x => inner ℝ n x) := by fun_prop
  rw [← hp.map_eq, Measure.map_map hinter T.continuous.measurable]
  have hc : (fun x => inner ℝ n x) ∘ T = fun x => (WithLp.ofLp x) (0 : Fin 3) := by
    funext x
    change inner ℝ n (T x) = _
    rw [← hT, T.inner_map_map]
    simp [u, EuclideanSpace.inner_single_left]
  rw [hc]
  let B : Set (Vector 3) := {x | ∑ j, (x j) ^ 2 < 1}
  have hB : IsOpen B := isOpen_lt
    (continuous_finsetSum _ fun j _ => (continuous_apply j).pow 2) continuous_const
  have hpreB : WithLp.ofLp ⁻¹' B = Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    ext x
    change (∑ j, (x j) ^ 2 < 1) ↔ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1
    rw [Metric.mem_ball, dist_zero_right, ← sq_lt_sq₀ (norm_nonneg _) (by norm_num),
      EuclideanSpace.real_norm_sq_eq]
    norm_num
  have hBmap := (PiLp.volume_preserving_ofLp (Fin 3)).restrict_preimage hB.measurableSet
  rw [hpreB] at hBmap
  change Measure.map ((fun y : Vector 3 => y 0) ∘ WithLp.ofLp)
    (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1)) = _
  rw [← Measure.map_map (measurable_pi_apply (0 : Fin 3)) hBmap.measurable, hBmap.map_eq]
  exact map_coordinate_volume_unitBall 0

/-- Integrating a plane wave or another scalar-profile field over the unit
ball reduces to a one-dimensional integral against the section area. -/
theorem integral_unitProjection_ball {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (n : EuclideanSpace ℝ (Fin 3)) (hn : ‖n‖ = 1)
    (f : ℝ → F) (hf : Continuous f) :
    (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1, f (inner ℝ n x)) =
      ∫ s : ℝ, (ENNReal.ofReal ((1 - s ^ 2) * Real.pi)).toReal • f s := by
  have hm : Measurable (fun x => inner ℝ n x) := by fun_prop
  rw [← integral_map hm.aemeasurable hf.aestronglyMeasurable, map_unitProjection_volume_unitBall n hn]
  exact integral_withDensity_eq_integral_toReal_smul
    (by fun_prop) (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) f

end LeanSolid.Elastostatics.Eshelby
