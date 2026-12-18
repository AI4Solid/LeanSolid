module

public import LeanSolid.Noether.Second
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! # Noether II from the moving coordinate and value generators

The two generators may depend on any finite array of derivatives of the
parameters. Only their first rates are linear in these slots. The actual
paths of graphs and moving domains can be nonlinear. -/

@[expose] public section
noncomputable section
open Filter Set MeasureTheory LeanSolid.Math
open scoped Topology ContDiff
namespace LeanSolid.Noether

variable {d m ρ : ℕ} {κ : Type*} [Fintype κ]

/-- Coefficients in Noether's fixed-coordinate variation (9), column by
column. X takes values in the base coordinates and Y in field coordinates.
The arrays can be evaluated on the jets of the chosen smooth field u. -/
def fixedGauge (u : Vector d → Vector m)
    (X : Fin ρ → Fin d → κ → Vector d → ℝ)
    (Y : Fin ρ → Fin m → κ → Vector d → ℝ)
    (b : Fin ρ) (a : Fin m) (k : κ) (x : Vector d) : ℝ :=
  Y b a k x - fderiv ℝ u x (fun j => X b j k x) a

omit [Fintype κ] in
theorem fixedGauge_smooth {u : Vector d → Vector m}
    {X : Fin ρ → Fin d → κ → Vector d → ℝ} {Y : Fin ρ → Fin m → κ → Vector d → ℝ}
    (hu : ContDiff ℝ ∞ u) (hx : ∀ b j k, ContDiff ℝ ∞ (X b j k))
    (hy : ∀ b a k, ContDiff ℝ ∞ (Y b a k)) (b a k) :
    ContDiff ℝ ∞ (fixedGauge u X Y b a k) :=
  (hy b a k).sub (contDiff_pi.mp ((hu.fderiv_right (by simp)).clm_apply
    (show ContDiff ℝ ∞ (fun x j => X b j k x) from contDiff_pi.mpr fun j => hx b j k)) a)

theorem fixedGauge_rate (u : Vector d → Vector m)
    (ds : Fin ρ → κ → List (Fin d)) (X : Fin ρ → Fin d → κ → Vector d → ℝ)
    (Y : Fin ρ → Fin m → κ → Vector d → ℝ)
    (f : Fin ρ → Vector d → ℝ) (x : Vector d) (a : Fin m) :
    gaugeFamily ds Y f a x - fderiv ℝ u x (fun j => gaugeFamily ds X f j x) a =
    gaugeFamily ds (fixedGauge u X Y) f a x := by
  have he : (fun j => gaugeFamily ds X f j x) =
      ∑ b, ∑ k, iteratedPartial (ds b k) (f b) x • (fun j => X b j k x) := by
    ext j
    simp [gaugeFamily, gaugeRate, Finset.sum_apply, mul_comm]
  rw [he]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    gaugeFamily, gaugeRate, fixedGauge, mul_sub, Finset.sum_sub_distrib, mul_comm]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A graph deformation with prescribed coordinate and value generators.
The identity for the action is required on moving balls for transformed
field germs. A germ representative exists by local inversion, independently
of invariance. -/
structure GaugeGraph (L : Vector d × (ι → ℝ) → ℝ) (owner : ι → Fin m)
    (dirs : ι → List (Fin d)) (u : Vector d → Vector m)
    (ξ : Fin d → Vector d → ℝ) (η : Fin m → Vector d → ℝ) where
  χ : ℝ × Vector d → Vector d
  V : ℝ × Vector d → Vector m
  base : ∀ x, χ (0, x) = x
  field : ∀ x, V (0, x) = u x
  coordSmooth : ContDiff ℝ ∞ χ
  valueSmooth : ContDiff ℝ ∞ V
  coordRate : ∀ x, fderiv ℝ χ (0,x) (1,0) = fun j => ξ j x
  valueRate : ∀ x, fderiv ℝ V (0,x) (1,0) = fun a => η a x
  invariant : ∀ U : ℝ × Vector d → Vector m,
    (∀ x, ContDiffAt ℝ ∞ U (0,x) ∧
      ∀ᶠ p : ℝ × Vector d in 𝓝 (0,x), U (p.1,χ p) = V p) →
    ∀ c r, ∀ᶠ ε : ℝ in 𝓝 0,
    (∫ y in (fun x => χ (ε,x)) '' Metric.closedBall c r,
      L (y, fieldSlots owner dirs (fun z => U (ε,z)) y)) =
    ∫ y in (fun x => χ (0,x)) '' Metric.closedBall c r,
      L (y, fieldSlots owner dirs (fun z => U (0,z)) y)

variable {L : Vector d × (ι → ℝ) → ℝ} {owner : ι → Fin m}
    {dirs : ι → List (Fin d)} {u : Vector d → Vector m}
    {ds : Fin ρ → κ → List (Fin d)} {X : Fin ρ → Fin d → κ → Vector d → ℝ}
    {Y : Fin ρ → Fin m → κ → Vector d → ℝ}

omit [Fintype ι] [DecidableEq ι] in
theorem GaugeGraph.toMovingGauge {f : Fin ρ → Vector d → ℝ}
    (g : GaugeGraph L owner dirs u (gaugeFamily ds X f) (gaugeFamily ds Y f))
    (hc : ∀ b, HasCompactSupport (f b)) :
    Nonempty (MovingGauge L owner dirs u (gaugeFamily ds (fixedGauge u X Y) f)) := by
  obtain ⟨U,hU⟩ := exists_transformedField_along_zero g.χ g.V g.base g.coordSmooth g.valueSmooth
  refine ⟨⟨g.χ,g.V,U,g.base,g.field,g.coordSmooth,g.valueSmooth,fun x => (hU x).1,
    fun x => (hU x).2,?_,?_,g.invariant U hU⟩⟩
  · intro j
    simp only [g.coordRate]
    classical
    have h (s : Finset (Fin ρ)) :
        HasCompactSupport (fun x => ∑ b ∈ s, gaugeRate (ds b) (X b) (f b) j x) := by
      induction s using Finset.induction_on with
      | empty => simp only [Finset.sum_empty]; exact HasCompactSupport.zero
      | @insert b s hb ih =>
        simp only [Finset.sum_insert hb]
        exact (gaugeRate_compact _ _ (hc b) j).add ih
    exact h Finset.univ
  · intro x a
    rw [g.valueRate, g.coordRate]
    exact fixedGauge_rate u ds X Y f x a

/-- Noether II directly from finite graph transformations. The conclusion
holds for every base point without imposing the Euler equations. -/
theorem second_noether_of_graph_action
    (hL : ContDiff ℝ ∞ L) (hu : ContDiff ℝ ∞ u)
    (hx : ∀ b j k, ContDiff ℝ ∞ (X b j k)) (hy : ∀ b a k, ContDiff ℝ ∞ (Y b a k))
    (h : ∀ f : Fin ρ → Vector d → ℝ, (∀ b, ContDiff ℝ ∞ (f b)) →
      (∀ b, HasCompactSupport (f b)) →
      Nonempty (GaugeGraph L owner dirs u (gaugeFamily ds X f) (gaugeFamily ds Y f))) :
    ∀ b x, gaugeAdjoint (ds b) (fixedGauge u X Y b) (eulerField L owner dirs u) x = 0 := by
  refine second_noether_of_moving_action ds _ hL hu (fixedGauge_smooth hu hx hy) ?_
  intro f hf hc
  exact (h f hf hc).elim fun g => g.toMovingGauge hc

end LeanSolid.Noether
