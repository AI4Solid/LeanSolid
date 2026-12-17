module

public import LeanSolid.Constitutive.Hyperelasticity.RivlinBalance
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum

/-! Rivlin (1948), Part IV. Strong spatial balance on the solid cylinder,
including its axis. Regularity is local to the invariant states sampled in torsion. -/

@[expose] public section
noncomputable section
namespace LeanSolid.ContinuumMechanics.Hyperelasticity
open LeanSolid.Math Cylindrical
open scoped Matrix

/-- Open current cylinder with radius R and ends at heights 0 and H.
Positive R and H give the physical interpretation. -/
def twistInterior (R H : ℝ) : Set (Vector 3) :=
  {x | twistRadiusSq x < R^2 ∧ 0 < x 2 ∧ x 2 < H}

theorem twistInterior_open (R H : ℝ) : IsOpen (twistInterior R H) := by
  have hs : Continuous twistRadiusSq := by unfold twistRadiusSq; fun_prop
  exact (isOpen_lt hs continuous_const).inter
    ((isOpen_lt continuous_const (continuous_apply 2)).inter
      (isOpen_lt (continuous_apply 2) continuous_const))

theorem twistPartials_diff {W : Vector 3 → ℝ} {k s : ℝ}
    (hw : ContDiffAt ℝ 2 W ![3 + k^2 * s, 3 + k^2 * s, 1]) (i : Fin 3) :
    DifferentiableAt ℝ (fun t => twistPartials W k t i) s := by
  have hp : ContDiffAt ℝ 1 (partialDeriv W i) ![3 + k^2 * s, 3 + k^2 * s, 1] :=
    (hw.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
  have hc : DifferentiableAt ℝ (fun t : ℝ => ![3 + k^2 * t, 3 + k^2 * t, (1 : ℝ)]) s := by
    apply differentiableAt_pi.mpr
    intro j
    fin_cases j <;> simp <;> fun_prop
  exact (hp.differentiableAt one_ne_zero).comp s hc

theorem cylinder_components_diff (q A B D : ℝ → ℝ) (x : Vector 3)
    (hq : DifferentiableAt ℝ q (twistRadiusSq x))
    (ha : DifferentiableAt ℝ A (twistRadiusSq x))
    (hb : DifferentiableAt ℝ B (twistRadiusSq x))
    (hd : DifferentiableAt ℝ D (twistRadiusSq x)) (i j : Fin 3) :
    DifferentiableAt ℝ (fun y => cylinderStress q A B D y i j) x := by
  have hs : DifferentiableAt ℝ twistRadiusSq x := by unfold twistRadiusSq; fun_prop
  fin_cases i <;> fin_cases j <;> simp [cylinderStress] <;> fun_prop


/-- The open parameter set I need only contain the squared radii of the closed
cylinder. No assumption on W at other invariant triples is required. -/
theorem twist_spatial_equilibrium {W : Vector 3 → ℝ} {k R : ℝ} (H L : ℝ)
    {I : Set ℝ} (ho : IsOpen I) (hi : Set.Icc 0 (R^2) ⊆ I)
    (hw : ∀ s ∈ I, ContDiffAt ℝ 2 W ![3 + k^2 * s, 3 + k^2 * s, 1]) :
    IsSpatialEquilibriumOn (twistInterior R H) (twistField W k R L) (fun _ => 0) := by
  have ha : ∀ s ∈ I, DifferentiableAt ℝ (twistA W k) s :=
    fun s h => (twistPartials_diff (hw s h) 0).const_mul _
  have hc : ContinuousOn (twistA W k) I :=
    continuousOn_of_forall_continuousAt fun s h => (ha s h).continuousAt
  have point (x : Vector 3) (hx : x ∈ twistInterior R H) :
      (∀ i j, DifferentiableAt ℝ (fun y => twistField W k R L y i j) x) ∧
      tensorDivergence (twistField W k R L) x = 0 := by
    let s := twistRadiusSq x
    have hs : s ∈ Set.Icc 0 (R^2) :=
      ⟨add_nonneg (sq_nonneg _) (sq_nonneg _), hx.1.le⟩
    have hsub : Set.uIcc (R^2) s ⊆ I := by
      rw [Set.uIcc_comm, Set.uIcc_of_le hs.2]
      exact fun t ht => hi ⟨hs.1.trans ht.1, ht.2⟩
    have hq := cylinderRadial_deriv (twistA W k) R L s (hc.mono hsub)
      (ha s (hi hs)).continuousAt ((hc.div_const 2).stronglyMeasurableAtFilter ho s (hi hs))
    have hp := twistPartials_diff (hw s (hi hs))
    have hb : DifferentiableAt ℝ (twistB W k) s := ((hp 0).add (hp 1)).const_mul _
    have hd : DifferentiableAt ℝ (twistD W k (cylinderRadial (twistA W k) R L)) s :=
      hq.differentiableAt.sub ((differentiableAt_id.const_mul _).mul (hp 1))
    refine ⟨cylinder_components_diff _ _ _ _ x hq.differentiableAt (ha s (hi hs)) hb hd, ?_⟩
    unfold twistField
    rw [cylinder_divergence _ _ _ _ _ hq.differentiableAt (ha s (hi hs)) hb hd,
      hq.deriv, show 2 * (twistA W k s / 2) - twistA W k s = 0 by ring, zero_smul]
  refine ⟨twistInterior_open R H, fun i j x hx => ((point x hx).1 i j).differentiableWithinAt, ?_⟩
  intro x hx
  exact (add_zero _).trans (point x hx).2


/-- The reference angle a advances to a + k z. Both end normals are covered
by taking e = ±1. Surface forces here are per unit current area. -/
theorem twist_end_from_energy {W : Vector 3 → ℝ} (k R L r a z e : ℝ)
    (hw : DifferentiableAt ℝ W ![3 + (k * r)^2, 3 + (k * r)^2, 1]) :
    let w := shearPartials W (k * r)
    let q := cylinderRadial (twistA W k) R L (r^2)
    let p := twistPressure w (k * r) q
    let F := deformationGradient (twistPlacement k) (position r a z)
    spatialTraction (rivlinStress W p F) (e • axial) =
      e • ((2 * (w 0 + w 1) * (k * r)) • circumferential (a + k * z) +
        (q - 2 * w 1 * (k * r)^2) • axial) := by
  dsimp only
  rw [twist_stress k r a z _ hw, spatialTraction, Matrix.mulVec_smul]
  exact congrArg (fun v : Vector 3 => e • v) (twist_end_traction _ _ _ _)

/-- Direct constitutive verification of the side loading. L = 0 gives a free wall. -/
theorem twist_wall_from_energy {W : Vector 3 → ℝ} (k R L a z : ℝ)
    (hw : DifferentiableAt ℝ W ![3 + (k * R)^2, 3 + (k * R)^2, 1]) :
    let w := shearPartials W (k * R)
    let q := cylinderRadial (twistA W k) R L (R^2)
    let p := twistPressure w (k * R) q
    let F := deformationGradient (twistPlacement k) (position R a z)
    spatialTraction (rivlinStress W p F) (radial (a + k * z)) =
      L • radial (a + k * z) := by
  dsimp only
  rw [twist_stress k R a z _ hw, cylinderRadial_side, twist_radial_traction]

end LeanSolid.ContinuumMechanics.Hyperelasticity
