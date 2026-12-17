module

public import LeanSolid.Constitutive.Hyperelasticity.RivlinCylinder
public import LeanSolid.Constitutive.Hyperelasticity.RivlinMotion
import LeanSolid.Math.Calculus.Theorems
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-! Pressure and end forces in Rivlin (1948), Part IV, §14.
Here s denotes squared radius, k is twist per length and L is tensile
radial stress at the wall. The multiplier uses the article's sign. -/

@[expose] public section
noncomputable section
namespace LeanSolid.ContinuumMechanics.Hyperelasticity
open LeanSolid.Math Cylindrical
open scoped Matrix

/-- Equation (14.12) after absorbing the derivative normal to I₃ = 1. -/
def twistMultiplier (W : Vector 3 → ℝ) (k R L s : ℝ) : ℝ :=
  cylinderRadial (twistA W k) R L s -
    2 * (twistPartials W k s 0 + (2 + k^2 * s) * twistPartials W k s 1)

theorem twist_multiplier_conversion (W : Vector 3 → ℝ) (k R L r : ℝ) :
    twistMultiplier W k R L (r^2) =
      2 * shearPartials W (k*r) 2 - twistPressure (shearPartials W (k*r)) (k*r)
        (cylinderRadial (twistA W k) R L (r^2)) := by
  simp only [twistMultiplier, twistPressure, shearPartials, twistPartials,
    rivlin_shear_invariants, mul_pow]
  ring

theorem twist_partial_deriv {W : Vector 3 → ℝ} {k s : ℝ} (i : Fin 3)
    (hw : DifferentiableAt ℝ (partialDeriv W i) ![3+k^2*s, 3+k^2*s, 1]) :
    HasDerivAt (fun t => twistPartials W k t i)
      (k^2 * (twistPartials (partialDeriv W i) k s 0 +
        twistPartials (partialDeriv W i) k s 1)) s := by
  have hc : HasDerivAt (fun t : ℝ => ![3+k^2*t, 3+k^2*t, (1 : ℝ)])
      (![k^2, k^2, 0] : Vector 3) s := by
    apply hasDerivAt_pi.mpr
    intro j
    fin_cases j
    · simpa using (((hasDerivAt_id' s).const_mul (k^2)).const_add 3)
    · simpa using (((hasDerivAt_id' s).const_mul (k^2)).const_add 3)
    · exact hasDerivAt_const _ _
  have h := hw.hasFDerivAt.comp_hasDerivAt_of_eq s hc rfl
  have he : (![k^2,k^2,0] : Vector 3) =
      (k^2) • (Pi.single 0 1 + Pi.single 1 1 : Vector 3) := by
    ext j
    fin_cases j <;> simp
  rw [he, map_smul, map_add] at h
  exact h

/-- Radial equation (14.7) with the two mixed derivatives kept separate.
It extends to r = 0 without dividing by r. -/
theorem twist_multiplier_deriv {W : Vector 3 → ℝ} {k R L r : ℝ}
    (hq : HasDerivAt (cylinderRadial (twistA W k) R L) (twistA W k (r^2) / 2) (r^2))
    (hw : ∀ i, DifferentiableAt ℝ (partialDeriv W i)
      ![3+k^2*r^2, 3+k^2*r^2, 1]) :
    let w := twistPartials W k (r^2)
    let H := fun i => twistPartials (partialDeriv W i) k (r^2)
    HasDerivAt (fun t => twistMultiplier W k R L (t^2))
      (2*k^2*r*(w 0 - 2*w 1) - 4*k^2*r*
        (H 0 0 + H 0 1 + (2+k^2*r^2)*(H 1 0 + H 1 1))) r := by
  intro w H
  have hb := (((hasDerivAt_id' (r^2)).const_mul (k^2)).const_add 2).mul
    (twist_partial_deriv 1 (hw 1))
  have hp := hq.sub (((twist_partial_deriv 0 (hw 0)).add hb).const_mul 2)
  have h := hp.comp_of_eq r ((hasDerivAt_id' r).pow 2) rfl
  convert h using 1 <;> try rfl
  simp only [H, w, twistA, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  ring


/-- Mooney energy on invariant space with zero energy in the natural state. -/
def twistMooney (a b : ℝ) (v : Vector 3) : ℝ :=
  a * (v 0 - 3) + b * (v 1 - 3)

theorem twist_mooney_partials (a b k s : ℝ) :
    twistPartials (twistMooney a b) k s = ![a,b,0] := by
  have h (i : Fin 3) : Differentiable ℝ (fun v : Vector 3 => v i) := by fun_prop
  have d (i : Fin 3) : Differentiable ℝ (fun v : Vector 3 => v i - 3) := by fun_prop
  have da : Differentiable ℝ (fun v : Vector 3 => a * (v 0 - 3)) := by fun_prop
  have db : Differentiable ℝ (fun v : Vector 3 => b * (v 1 - 3)) := by fun_prop
  ext i
  unfold twistPartials twistMooney
  simp only [partial_add da db, partial_const_mul a (d 0),
    partial_const_mul b (d 1), partial_sub (h 0) (differentiable_const (3 : ℝ)),
    partial_sub (h 1) (differentiable_const (3 : ℝ)), partial_coord, partial_const]
  fin_cases i <;> simp

/-- Equation (14.16), free wall. Setting b to zero gives the neo-Hookean law. -/
theorem twist_mooney_end (a b k R r θ z e : ℝ) :
    let W := twistMooney a b
    let q := cylinderRadial (twistA W k) R 0 (r^2)
    let p := twistPressure (shearPartials W (k*r)) (k*r) q
    let F := deformationGradient (twistPlacement k) (position r θ z)
    spatialTraction (rivlinStress W p F) (e • axial) =
      e • ((2*k*r*(a+b)) • circumferential (θ+k*z) +
        (-(k^2)*((a-2*b)*(R^2-r^2)+2*R^2*b)) • axial) := by
  dsimp only
  have hw : Differentiable ℝ (twistMooney a b) := by unfold twistMooney; fun_prop
  rw [twist_end_from_energy k R 0 r θ z e (hw _)]
  have h : shearPartials (twistMooney a b) (k*r) = ![a,b,0] := by
    unfold shearPartials
    rw [rivlin_shear_invariants, mul_pow]
    exact
      twist_mooney_partials a b k (r^2)
  simp only [h, cylinderRadial, twistA, twist_mooney_partials, intervalIntegral.integral_const,
    smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
  congr 3 <;> ring



/-- Unit area ratios on both types of boundary in (14.8)–(14.15).
The lateral normal turns with the material and the axial normal is fixed. -/
theorem twist_area_vectors (k r a z : ℝ) :
    let F := deformationGradient (twistPlacement k) (position r a z)
    F.adjugate.transpose *ᵥ axial = axial ∧
    F.adjugate.transpose *ᵥ radial a = radial (a+k*z) := by
  dsimp only
  rw [twist_gradient]
  constructor
  · ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, axial,
      Matrix.adjugate_fin_three, position]
    nlinarith [Real.sin_sq_add_cos_sq (k*z)]
  · ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, radial,
      Matrix.adjugate_fin_three, twistPlacement, position, Real.cos_add, Real.sin_add] <;> ring

/-- Transport of the actual constitutive loads to the original faces. -/
theorem twist_nominal_loads {W : Vector 3 → ℝ} (k r a z e p : ℝ)
    (hw : DifferentiableAt ℝ W ![3+(k*r)^2,3+(k*r)^2,1]) :
    let F := deformationGradient (twistPlacement k) (position r a z)
    let P := rivlinNominal W p F
    let σ := rivlinStress W p F
    nominalTraction P (e • axial) = spatialTraction σ (e • axial) ∧
    nominalTraction P (radial a) = spatialTraction σ (radial (a+k*z)) := by
  dsimp only
  rw [← twist_invariants k r a z] at hw
  have hj := (twist_jacobian k (position r a z)).trans_ne one_ne_zero
  have he : rivlinStress W p (deformationGradient (twistPlacement k) (position r a z)) =
      rivlinPolynomial W p (deformationGradient (twistPlacement k) (position r a z)) :=
    rivlin_spatial_law hw hj p
  rw [rivlin_nominal_pullback hw hj, ← he,
    nominalTraction_firstPiola, nominalTraction_firstPiola, Matrix.mulVec_smul,
    (twist_area_vectors k r a z).1, (twist_area_vectors k r a z).2]
  exact ⟨rfl,rfl⟩

end LeanSolid.ContinuumMechanics.Hyperelasticity
