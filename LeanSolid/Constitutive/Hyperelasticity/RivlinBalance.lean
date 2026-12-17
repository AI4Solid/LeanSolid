module

public import LeanSolid.Constitutive.Hyperelasticity.RivlinStress
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-! Rivlin (1948), Part IV. Balance in fixed Cartesian coordinates.
Using squared radius as parameter avoids a singular frame at the axis. -/

@[expose] public section
noncomputable section
namespace LeanSolid.ContinuumMechanics.Hyperelasticity
open LeanSolid.Math Cylindrical MeasureTheory
open scoped Matrix

/-- Squared distance of the current point from the cylinder axis. -/
def twistRadiusSq (x : Vector 3) : ℝ := x 0 ^ 2 + x 1 ^ 2

/-- Cartesian Cauchy stress with profiles evaluated at squared current radius.
q is radial stress, A multiplies the square of the rotation generator,
B gives circumferential shear per radius and D is axial stress. -/
def cylinderStress (q A B D : ℝ → ℝ) (x : Vector 3) : Tensor 3 :=
  let s := twistRadiusSq x
  !![q s + A s * x 1 ^ 2, -(A s * x 0 * x 1), -(B s * x 1);
    -(A s * x 0 * x 1), q s + A s * x 0 ^ 2, B s * x 0;
    -(B s * x 1), B s * x 0, D s]

theorem cylinder_divergence (q A B D : ℝ → ℝ) (x : Vector 3)
    (hq : DifferentiableAt ℝ q (twistRadiusSq x))
    (ha : DifferentiableAt ℝ A (twistRadiusSq x))
    (hb : DifferentiableAt ℝ B (twistRadiusSq x))
    (hd : DifferentiableAt ℝ D (twistRadiusSq x)) :
    tensorDivergence (cylinderStress q A B D) x =
      (2 * deriv q (twistRadiusSq x) - A (twistRadiusSq x)) • ![x 0, x 1, 0] := by
  have h0 := hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 3) x
  have h1 := hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 3) x
  have hs := (h0.pow 2).add (h1.pow 2)
  change HasFDerivAt twistRadiusSq _ x at hs
  have hQ := hq.hasDerivAt.comp_hasFDerivAt x hs
  have hA := ha.hasDerivAt.comp_hasFDerivAt x hs
  have hB := hb.hasDerivAt.comp_hasFDerivAt x hs
  have hD := hd.hasDerivAt.comp_hasFDerivAt x hs
  have h00 := hQ.add (hA.mul (h1.pow 2))
  have h11 := hQ.add (hA.mul (h0.pow 2))
  have h01 := ((hA.mul h0).mul h1).neg
  have h02 := (hB.mul h1).neg
  have h12 := hB.mul h0
  change HasFDerivAt (fun y : Vector 3 => q (twistRadiusSq y) + A (twistRadiusSq y) * y 1 ^ 2) _ x at h00
  change HasFDerivAt (fun y : Vector 3 => q (twistRadiusSq y) + A (twistRadiusSq y) * y 0 ^ 2) _ x at h11
  change HasFDerivAt (fun y : Vector 3 => -(A (twistRadiusSq y) * y 0 * y 1)) _ x at h01
  change HasFDerivAt (fun y : Vector 3 => -(B (twistRadiusSq y) * y 1)) _ x at h02
  change HasFDerivAt (fun y : Vector 3 => B (twistRadiusSq y) * y 0) _ x at h12
  change HasFDerivAt (fun y : Vector 3 => D (twistRadiusSq y)) _ x at hD
  ext i
  fin_cases i <;>
    simp [tensorDivergence, cylinderStress, partialDeriv, Fin.sum_univ_three,
      h00.fderiv, h11.fderiv, h01.fderiv, h02.fderiv, h12.fderiv, hD.fderiv] <;> ring



/-- Radial stress for prescribed side traction L at radius R. The integral
uses squared radius, with A the hoop excess stress per squared radius. -/
def cylinderRadial (A : ℝ → ℝ) (R L s : ℝ) : ℝ :=
  L + ∫ t in R^2..s, A t / 2

theorem cylinderRadial_side (A : ℝ → ℝ) (R L : ℝ) :
    cylinderRadial A R L (R^2) = L := by simp [cylinderRadial]

theorem cylinderRadial_deriv (A : ℝ → ℝ) (R L s : ℝ)
    (ha : ContinuousOn A (Set.uIcc (R^2) s)) (hs : ContinuousAt A s)
    (hm : StronglyMeasurableAtFilter (fun t => A t / 2) (nhds s)) :
    HasDerivAt (cylinderRadial A R L) (A s / 2) s := by
  have hi : IntervalIntegrable (fun t => A t / 2) volume (R^2) s :=
    (ha.div_const 2).intervalIntegrable
  exact (intervalIntegral.integral_hasDerivAt_right hi hm (hs.div_const 2)).const_add L

theorem cylinder_equilibrium (A B D : ℝ → ℝ) (R L : ℝ) (x : Vector 3)
    (hc : Continuous A)
    (ha : DifferentiableAt ℝ A (twistRadiusSq x))
    (hb : DifferentiableAt ℝ B (twistRadiusSq x))
    (hd : DifferentiableAt ℝ D (twistRadiusSq x)) :
    tensorDivergence (cylinderStress (cylinderRadial A R L) A B D) x = 0 := by
  have hq := cylinderRadial_deriv A R L (twistRadiusSq x) hc.continuousOn hc.continuousAt
    ((hc.div_const 2).aestronglyMeasurable (μ := volume)).stronglyMeasurableAtFilter
  rw [cylinder_divergence _ _ _ _ _ hq.differentiableAt ha hb hd, hq.deriv,
    show 2 * (A (twistRadiusSq x) / 2) - A (twistRadiusSq x) = 0 by ring, zero_smul]


/-- Invariant derivatives along torsion, parameterized by squared current radius s. -/
def twistPartials (W : Vector 3 → ℝ) (k s : ℝ) : Vector 3 :=
  fun i => partialDeriv W i ![3 + k^2 * s, 3 + k^2 * s, 1]

/-- Excess hoop stress over radial stress per squared radius. -/
def twistA (W : Vector 3 → ℝ) (k s : ℝ) : ℝ :=
  2 * k^2 * twistPartials W k s 0

/-- Circumferential shear stress per radius. -/
def twistB (W : Vector 3 → ℝ) (k s : ℝ) : ℝ :=
  2 * k * (twistPartials W k s 0 + twistPartials W k s 1)

/-- Axial stress as a function of squared radius for radial stress profile q. -/
def twistD (W : Vector 3 → ℝ) (k : ℝ) (q : ℝ → ℝ) (s : ℝ) : ℝ :=
  q s - 2 * k^2 * s * twistPartials W k s 1

theorem twistRadiusSq_position (r a z : ℝ) : twistRadiusSq (position r a z) = r^2 := by
  simp [twistRadiusSq, position, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq]

theorem twistPartials_radius (W : Vector 3 → ℝ) (k r : ℝ) :
    twistPartials W k (r^2) = shearPartials W (k * r) := by
  unfold twistPartials shearPartials
  rw [rivlin_shear_invariants, mul_pow]

theorem cylinderStress_position (W : Vector 3 → ℝ) (k r a z : ℝ) (q : ℝ → ℝ) :
    cylinderStress q (twistA W k) (twistB W k) (twistD W k q) (position r a z) =
      conjugate (twistFrame a) (twistComponents (shearPartials W (k * r)) (k * r) (q (r^2))) := by
  unfold cylinderStress
  rw [twistRadiusSq_position]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [twistA, twistB, twistD, twistPartials_radius, position, conjugate, twistFrame,
      twistComponents, Matrix.mul_apply, Fin.sum_univ_three] <;> ring_nf
  all_goals rw [Real.sin_sq]; ring

theorem twist_stress_field {W : Vector 3 → ℝ} (k r a z : ℝ) (q : ℝ → ℝ)
    (hw : DifferentiableAt ℝ W ![3 + (k * r)^2, 3 + (k * r)^2, 1]) :
    rivlinStress W (twistPressure (shearPartials W (k * r)) (k * r) (q (r^2)))
      (deformationGradient (twistPlacement k) (position r a z)) =
    cylinderStress q (twistA W k) (twistB W k) (twistD W k q)
      (twistPlacement k (position r a z)) := by
  rw [twist_position, cylinderStress_position, twist_stress k r a z _ hw]


/-- Cartesian stress in the deformed cylinder with prescribed radial side load L.
The physical domain has squared radius at most R². -/
def twistField (W : Vector 3 → ℝ) (k R L : ℝ) : Vector 3 → Tensor 3 :=
  let q := cylinderRadial (twistA W k) R L
  cylinderStress q (twistA W k) (twistB W k) (twistD W k q)

theorem twist_equilibrium (W : Vector 3 → ℝ) (k R L : ℝ) (x : Vector 3)
    (hc : Continuous (twistA W k))
    (hw : ∀ i : Fin 3, DifferentiableAt ℝ (fun s => twistPartials W k s i) (twistRadiusSq x)) :
    tensorDivergence (twistField W k R L) x = 0 := by
  have hq := cylinderRadial_deriv (twistA W k) R L (twistRadiusSq x) hc.continuousOn hc.continuousAt
    ((hc.div_const 2).aestronglyMeasurable (μ := volume)).stronglyMeasurableAtFilter
  apply cylinder_equilibrium _ _ _ _ _ _ hc
  · exact (hw 0).const_mul _
  · exact ((hw 0).add (hw 1)).const_mul _
  · exact hq.differentiableAt.sub ((differentiableAt_id.const_mul _).mul (hw 1))

theorem twist_side_load (W : Vector 3 → ℝ) (k R L a z : ℝ) :
    spatialTraction (twistField W k R L (position R a z)) (radial a) = L • radial a := by
  unfold twistField

  rw [cylinderStress_position, cylinderRadial_side, twist_radial_traction]

theorem twist_end_load (W : Vector 3 → ℝ) (k R L r a z : ℝ) :
    let w := shearPartials W (k * r)
    let q := cylinderRadial (twistA W k) R L (r^2)
    spatialTraction (twistField W k R L (position r a z)) axial =
      (2 * (w 0 + w 1) * (k * r)) • circumferential a +
        (q - 2 * w 1 * (k * r)^2) • axial := by
  unfold twistField
  dsimp only
  rw [cylinderStress_position, twist_end_traction]

end LeanSolid.ContinuumMechanics.Hyperelasticity
