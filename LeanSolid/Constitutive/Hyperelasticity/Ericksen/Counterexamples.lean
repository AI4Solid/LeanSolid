module

public import LeanSolid.Constitutive.Hyperelasticity.Ericksen.Spatial.Classification.Constant
public import LeanSolid.Constitutive.Hyperelasticity.Ericksen.Spatial.Homogeneity
public import LeanSolid.ContinuumMechanics.Tetrahedron
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# Connectedness and orientation in the Ericksen classification

On two disjoint open balls the translations can differ even for one common
gradient. An independent admissible metric can also take two distinct values.
A coordinate reflection illustrates the sign lost by forming the metric.
-/

@[expose] public section

noncomputable section
namespace LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Counterexamples

open LeanSolid.Math LeanSolid.ContinuumMechanics
open Spatial Spatial.Classification
open scoped ContDiff Matrix Topology Classical

/-- Center of the second ball, at distance three along the first axis. -/
def offset : V := ![3, 0, 0]

/-- Unit ball centered at the origin. -/
def firstBall : Set V := Metric.ball (0 : V) 1

/-- Unit ball centered at `offset`, disjoint from the first ball. -/
def secondBall : Set V := Metric.ball offset 1

/-- A disconnected open reference set made of two disjoint unit balls. -/
def twoBalls : Set V := firstBall ∪ secondBall

theorem balls_disjoint : Disjoint firstBall secondBall := by
  apply Metric.ball_disjoint_ball
  refine le_trans ?_ (dist_le_pi_dist (0 : V) offset 0)
  norm_num [offset, Real.dist_eq]

theorem centers_mem : (0 : V) ∈ firstBall ∧ offset ∈ secondBall :=
  ⟨Metric.mem_ball_self zero_lt_one, Metric.mem_ball_self zero_lt_one⟩

theorem twoBalls_topology :
    IsOpen twoBalls ∧ twoBalls.Nonempty ∧ ¬ IsConnected twoBalls := by
  have h₁ : IsOpen firstBall := Metric.isOpen_ball
  have h₂ : IsOpen secondBall := Metric.isOpen_ball
  have h₀ : (0 : V) ∈ twoBalls := Or.inl centers_mem.1
  have ht : offset ∈ twoBalls := Or.inr centers_mem.2
  refine ⟨h₁.union h₂, ⟨0, h₀⟩, ?_⟩
  intro h
  rcases h.isPreconnected.subset_or_subset h₁ h₂ balls_disjoint (Set.Subset.refl _) with h | h
  · exact Set.disjoint_left.mp balls_disjoint (h ht) centers_mem.2
  · exact Set.disjoint_left.mp balls_disjoint centers_mem.1 (h h₀)

/-- Fix the first ball and translate the second farther away. -/
def piecewiseTranslation (X : V) : V :=
  if X ∈ firstBall then X else X + offset

theorem local_translation {X : V} (hx : X ∈ twoBalls) :
    ∃ (U : Set V) (b : V), IsOpen U ∧ X ∈ U ∧
      ∀ Y ∈ U, piecewiseTranslation Y = Y + b := by
  rcases hx with h | h
  · refine ⟨firstBall, 0, Metric.isOpen_ball, h, ?_⟩
    intro Y hy
    simp [piecewiseTranslation, hy]
  · refine ⟨secondBall, offset, Metric.isOpen_ball, h, ?_⟩
    intro Y hy
    exact ite_eq_right (Set.disjoint_right.mp balls_disjoint hy)

theorem translation_gradient {X : V} (hx : X ∈ twoBalls) :
    deformationGradient piecewiseTranslation X = 1 := by
  obtain ⟨U, b, ho, hu, he⟩ := local_translation hx
  apply gradient_of_affine_on ho (b := b) _ hu
  intro Y hy
  rw [Matrix.one_mulVec, he Y hy]

theorem translation_deformation : IsDeformationOn twoBalls piecewiseTranslation := by
  constructor
  · intro X hx
    obtain ⟨U, b, ho, hu, he⟩ := local_translation hx
    have hnear : piecewiseTranslation =ᶠ[𝓝 X] fun Y => Y + b :=
      Filter.eventually_of_mem (ho.mem_nhds hu) he
    apply ContDiffAt.contDiffWithinAt
    apply ContDiffAt.congr_of_eventuallyEq _ hnear
    exact contDiffAt_id.add contDiffAt_const
  · intro X hx
    simp [translation_gradient hx, jacobian]

/-- The equilibrium predicate does not impose a sign on the Jacobian. -/
theorem universal_of_constant_gradient {Ω : Set V} {χ : V → V} {A : Mat}
    (ho : IsOpen Ω) (h : ∀ X ∈ Ω, deformationGradient χ X = A) :
    IsUniversalOn Ω χ := by
  intro W _
  apply equilibrium_of_constant_on ho (S := Hyperelasticity.firstPiolaStress (storedEnergy W) A)
  intro X hx
  rw [piolaField, h X hx]

/-- Even allowing a singular or orientation-reversing matrix cannot repair the
mismatch of the translation parameters at the two centers. -/
theorem no_affine_formula :
    ¬ ∃ (A : Mat) (b : V), ∀ X ∈ twoBalls, piecewiseTranslation X = A.mulVec X + b := by
  rintro ⟨A, b, he⟩
  have h₀ : (0 : V) ∈ twoBalls := Or.inl centers_mem.1
  have ht : offset ∈ twoBalls := Or.inr centers_mem.2
  have ha := (gradient_of_affine_on twoBalls_topology.1 he h₀).symm.trans
    (translation_gradient h₀)
  subst A
  have hb := he 0 h₀
  simp [piecewiseTranslation, centers_mem.1] at hb
  have ht' := he offset ht
  rw [Matrix.one_mulVec, ← hb, add_zero, piecewiseTranslation,
    ite_eq_right (Set.disjoint_right.mp balls_disjoint centers_mem.2)] at ht'
  have e := congrFun ht' 0
  norm_num [offset] at e

/-- Removing connectedness from the reference and constant-metric classifications. -/
theorem disconnected_deformation_counterexample :
    IsOpen twoBalls ∧ twoBalls.Nonempty ∧ ¬ IsConnected twoBalls ∧
    IsDeformationOn twoBalls piecewiseTranslation ∧
    IsUniversalOn twoBalls piecewiseTranslation ∧
    (∀ X ∈ twoBalls, (leftCauchyGreen (deformationGradient piecewiseTranslation X))⁻¹ = 1) ∧
    ¬ IsAffineOn twoBalls piecewiseTranslation := by
  obtain ⟨ho, hn, hd⟩ := twoBalls_topology
  refine ⟨ho, hn, hd, translation_deformation,
    universal_of_constant_gradient ho (A := 1) (fun _ hx => translation_gradient hx), ?_, ?_⟩
  · intro X hx
    simp [translation_gradient hx, leftCauchyGreen]
  · rintro ⟨A, b, _, he⟩
    exact no_affine_formula ⟨A, b, he⟩

/-- An independent spatial field, unrelated to the placement above. -/
def piecewiseMetric (x : V) : Mat :=
  if x ∈ firstBall then 1 else Matrix.diagonal ![2, 1, 1]

theorem local_metric_admissible {x : V} (hx : x ∈ twoBalls) :
    ∃ U : Set V, x ∈ U ∧ IsAdmissibleOn U piecewiseMetric := by
  rcases hx with h | h
  · refine ⟨firstBall, h, admissible_of_constant Metric.isOpen_ball Matrix.PosDef.one ?_⟩
    intro y hy
    simp [piecewiseMetric, hy]
  · refine ⟨secondBall, h, admissible_of_constant Metric.isOpen_ball
      (a := Matrix.diagonal ![2, 1, 1]) (Matrix.PosDef.diagonal ?_) ?_⟩
    · intro i
      fin_cases i <;> norm_num
    · intro y hy
      exact ite_eq_right (Set.disjoint_right.mp balls_disjoint hy)

theorem piecewiseMetric_admissible : IsAdmissibleOn twoBalls piecewiseMetric := by
  refine ⟨⟨twoBalls_topology.1, ?_, ?_⟩, ?_, ?_⟩
  · intro x hx
    obtain ⟨U, hu, h⟩ := local_metric_admissible hx
    exact h.1.2.1 x hu
  · intro i j x hx
    obtain ⟨U, hu, h⟩ := local_metric_admissible hx
    exact ((h.1.2.2 i j).contDiffAt (h.1.1.mem_nhds hu)).contDiffWithinAt
  · intro x hx
    obtain ⟨U, hu, h⟩ := local_metric_admissible hx
    exact h.2.1 x hu
  · intro W hw x hx
    obtain ⟨U, hu, h⟩ := local_metric_admissible hx
    exact h.2.2 W hw x hu

theorem center_invariants :
    invariant₃ (piecewiseMetric 0) = 1 ∧ invariant₃ (piecewiseMetric offset) = 2 := by
  simp [piecewiseMetric, centers_mem.1, Set.disjoint_right.mp balls_disjoint centers_mem.2,
    invariant₃, Matrix.det_diagonal, Fin.prod_univ_three]

/-- The independent field satisfies both (2.4) and (2.8) throughout the open set.
Neither its determinant nor its matrix has a single global value. -/
theorem disconnected_metric_counterexample :
    IsOpen twoBalls ∧ twoBalls.Nonempty ∧ ¬ IsConnected twoBalls ∧
    IsAdmissibleOn twoBalls piecewiseMetric ∧
    (¬ ∃ d : ℝ, ∀ x ∈ twoBalls, invariant₃ (piecewiseMetric x) = d) ∧
    ¬ ∃ a : Mat, ∀ x ∈ twoBalls, piecewiseMetric x = a := by
  obtain ⟨ho, hn, hd⟩ := twoBalls_topology
  have hdet : ¬ ∃ d : ℝ, ∀ x ∈ twoBalls, invariant₃ (piecewiseMetric x) = d := by
    rintro ⟨d, he⟩
    have e := (he 0 (Or.inl centers_mem.1)).trans (he offset (Or.inr centers_mem.2)).symm
    rw [center_invariants.1, center_invariants.2] at e
    norm_num at e
  refine ⟨ho, hn, hd, piecewiseMetric_admissible, hdet, ?_⟩
  rintro ⟨a, ha⟩
  exact hdet ⟨invariant₃ a, fun x hx => congrArg invariant₃ (ha x hx)⟩

/-- Reverse just the first Cartesian coordinate. -/
def signs : V := ![-1, 1, 1]

/-- Reflection of the first Cartesian coordinate, which reverses orientation. -/
def reflection : V → V := coordinateReflection signs

/-- Constant gradient of `reflection`, with determinant minus one. -/
def reflectionMatrix : Mat := Matrix.diagonal signs

theorem reflection_linear (X : V) : reflection X = reflectionMatrix.mulVec X := by
  funext i
  rw [reflection, coordinateReflection_apply, reflectionMatrix, Matrix.mulVec_diagonal]

theorem reflection_gradient (X : V) : deformationGradient reflection X = reflectionMatrix := by
  apply gradient_of_affine_on isOpen_univ (b := 0) _ (Set.mem_univ X)
  intro Y _
  rw [reflection_linear, add_zero]

theorem reflection_jacobian (X : V) : jacobian (deformationGradient reflection X) = -1 := by
  simp [reflection_gradient, jacobian, reflectionMatrix, Matrix.det_diagonal,
    Fin.prod_univ_three, signs]

theorem reflection_chart : IsInverseChart Set.univ reflection reflection := by
  have hinv : Function.Involutive reflection := by
    apply coordinateReflection_involutive
    intro i
    fin_cases i <;> norm_num [signs]
  unfold IsInverseChart
  rw [Set.image_univ_of_surjective hinv.surjective]
  exact ⟨isOpen_univ, isOpen_univ, ⟨fun x _ => hinv x, fun x _ => hinv x⟩,
    (coordinateReflection signs).contDiff.contDiffOn⟩

/-- Compute directly, without invoking a change of variables that assumes positive J. -/
theorem reflection_metric (x : V) :
    spatialMetric reflection x = 1 ∧
    (leftCauchyGreen (deformationGradient reflection x))⁻¹ = 1 := by
  have hs : (fun i => signs i * signs i) = fun _ => (1 : ℝ) := by
    funext i
    fin_cases i <;> norm_num [signs]
  simp [spatialMetric, reflection_gradient, rightCauchyGreen, leftCauchyGreen,
    reflectionMatrix, hs]

theorem reflection_same_metric :
    spatialMetric reflection = spatialMetric id ∧
    IsAdmissibleOn Set.univ (spatialMetric reflection) := by
  constructor
  · funext x
    rw [(reflection_metric x).1]
    simp [spatialMetric, deformationGradient_id, rightCauchyGreen]
  · exact admissible_of_constant isOpen_univ Matrix.PosDef.one
      (fun x _ => (reflection_metric x).1)

theorem reflection_not_positive_affine : ¬ IsAffineOn Set.univ reflection := by
  rintro ⟨A, b, ha, he⟩
  have hj := reflection_jacobian 0
  rw [gradient_of_affine_on isOpen_univ he (Set.mem_univ 0), jacobian] at hj
  rw [hj] at ha
  norm_num at ha

/-- An ordinary linear isometry with the metric of the identity. Its Jacobian
precludes both of the project's orientation-preserving predicates. -/
theorem reflection_counterexample :
    IsBody Set.univ ∧ IsInverseChart Set.univ reflection reflection ∧
    spatialMetric reflection = spatialMetric id ∧
    IsAdmissibleOn Set.univ (spatialMetric reflection) ∧
    IsUniversalOn Set.univ reflection ∧
    (∀ X, jacobian (deformationGradient reflection X) = -1) ∧
    ¬ IsDeformationOn Set.univ reflection ∧ ¬ IsAffineOn Set.univ reflection := by
  refine ⟨isBody_univ, reflection_chart, reflection_same_metric.1, reflection_same_metric.2,
    universal_of_constant_gradient isOpen_univ (A := reflectionMatrix)
      (fun X _ => reflection_gradient X), reflection_jacobian, ?_, reflection_not_positive_affine⟩
  intro h
  have hj := h.2 0 (Set.mem_univ _)
  rw [reflection_jacobian] at hj
  norm_num at hj

end LeanSolid.ContinuumMechanics.Hyperelasticity.Ericksen.Counterexamples
