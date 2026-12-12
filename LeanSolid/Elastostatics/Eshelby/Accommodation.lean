module

public import LeanSolid.Elastostatics.Eshelby.SpheroidLimits
public import LeanSolid.Elastostatics.Eshelby.StoredEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Shear accommodation and total elastic energy -/

@[expose] public section
namespace LeanSolid.Elastostatics.Eshelby
open LeanSolid.Math MeasureTheory Filter
open scoped Topology

/-- Residual fraction of an imposed principal shear, equal to 1 - 2 Sᵢⱼᵢⱼ
in the symmetric tensor convention for distinct indices. -/
noncomputable def shearAccommodation (e : Ellipsoid) (lam mu : ℝ) (i j : Fin 3) : ℝ :=
  1 - (axisWeight e i + axisWeight e j -
    4 * (lam + mu) / (lam + 2 * mu) * axisPairWeight e i j)

/-- Symmetric tensor shear of amplitude b in the i,j plane. -/
noncomputable def principalShear (i j : Fin 3) (b : ℝ) : Tensor 3 :=
  Matrix.of fun k l => (if k = i ∧ l = j then b else 0) +
    (if k = j ∧ l = i then b else 0)

theorem principalShear_symm (i j : Fin 3) (b : ℝ) :
    (principalShear i j b).transpose = principalShear i j b := by
  ext k l
  simp [principalShear, and_comm, add_comm]

private theorem contract_principalShear (T : Tensor 3) (i j : Fin 3) (b : ℝ) :
    contract T (principalShear i j b) = (T i j + T j i) * b := by
  simp [contract, principalShear, mul_add, mul_ite, ite_and, Finset.sum_add_distrib, add_mul]

theorem shearAccommodation_comm (e : Ellipsoid) (lam mu : ℝ) (i j : Fin 3) :
    shearAccommodation e lam mu i j = shearAccommodation e lam mu j i := by
  rw [shearAccommodation, shearAccommodation, axisPairWeight_comm e i j, add_comm (axisWeight e i)]

theorem constrained_shear_residual (e : Ellipsoid) (lam mu : ℝ)
    (hm : mu ≠ 0) (hl : lam + 2 * mu ≠ 0) (E : Tensor 3) (hs : E.transpose = E)
    (i j : Fin 3) (h : i ≠ j) :
    (angularEshelby e lam mu E - E) i j = -shearAccommodation e lam mu i j * E i j := by
  have hij : E j i = E i j := congrArg (fun A : Tensor 3 => A i j) hs
  rw [Matrix.sub_apply, angularEshelby_shear e lam mu hm hl E i j h hij, shearAccommodation]
  ring

/-- The energy of the whole elastic body, including the exterior matrix,
is the rigid-matrix energy times the shear accommodation factor. -/
theorem wholeSpaceStoredEnergy_shear (e : Ellipsoid) (lam mu b : ℝ)
    (i j : Fin 3) (h : i ≠ j) (hm : 0 < mu) (hb : 0 < 3 * lam + 2 * mu) :
    let hl : lam + 2 * mu ≠ 0 := by linarith
    let E := principalShear i j b
    wholeSpaceStoredEnergy e lam mu E (fourierEigenstrainDisplacement e lam mu E hm.ne' hl) =
      volume.real e.interior * (2 * mu * b ^ 2) * shearAccommodation e lam mu i j := by
  intro hl E
  have hs : E.transpose = E := principalShear_symm i j b
  rw [wholeSpaceStoredEnergy_fourier e lam mu E hs hm hb]

  rw [contract_principalShear, LinearElasticity.stress]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
    ite_eq_right h, ite_eq_right h.symm, mul_zero, zero_add,
    constrained_shear_residual e lam mu hm.ne' hl E hs i j h,
    constrained_shear_residual e lam mu hm.ne' hl E hs j i h.symm,
    shearAccommodation_comm e lam mu j i]
  simp [E, principalShear, h, h.symm]
  ring

theorem axisPairWeight_nonneg (e : Ellipsoid) (i j : Fin 3) :
    0 ≤ axisPairWeight e i j := by
  have hp : 0 < ∏ a, e.semiaxis a :=
    Finset.prod_pos fun a _ => e.semiaxis_pos a
  have hd (s : ℝ) : 0 ≤ semiaxisDelta e s :=
    Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _
  by_cases h : i = j
  · subst j
    rw [axisPairWeight_self_integral]
    apply setIntegral_nonneg measurableSet_Ioi
    intro s hs
    change 0 < s at hs
    have := hd s
    positivity
  rw [axisPairWeight_integral e i j h]
  apply setIntegral_nonneg measurableSet_Ioi
  intro s hs
  change 0 < s at hs
  have := hd s
  positivity

theorem axisPairWeight_le (e : Ellipsoid) (i j : Fin 3) :
    axisPairWeight e i j ≤ axisWeight e i := by
  rw [← sum_axisPairWeight]
  exact Finset.single_le_sum (fun k _ => axisPairWeight_nonneg e i k) (Finset.mem_univ j)

variable {ι : Type*} {l : Filter ι}

/-- If one directional weight vanishes, the mixed fourth moment also vanishes. -/
theorem tendsto_shearAccommodation_of_axisWeight_zero (e : ι → Ellipsoid)
    (lam mu : ℝ) (i j : Fin 3) {w : ℝ}
    (hi : Tendsto (fun n => axisWeight (e n) i) l (𝓝 0))
    (hj : Tendsto (fun n => axisWeight (e n) j) l (𝓝 w)) :
    Tendsto (fun n => shearAccommodation (e n) lam mu i j) l (𝓝 (1 - w)) := by
  have hp : Tendsto (fun n => axisPairWeight (e n) i j) l (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hi
      (fun n => axisPairWeight_nonneg (e n) i j) (fun n => axisPairWeight_le (e n) i j)
  have ht := (tendsto_const_nhds (x := (1 : ℝ))).sub
    ((hi.add hj).sub (hp.const_mul (4 * (lam + mu) / (lam + 2 * mu))))
  simpa only [shearAccommodation, zero_add, mul_zero, sub_zero] using ht

/-- Thin circular plates fully accommodate transverse shear but retain the
rigid-matrix energy for in-plane shear. -/
theorem tendsto_shearAccommodation_oblate (e : ι → Ellipsoid) (lam mu : ℝ)
    (h : ∀ᶠ n in l, (e n).semiaxis 0 = (e n).semiaxis 1)
    (hr : Tendsto (fun n => (e n).semiaxis 2 / (e n).semiaxis 0) l (𝓝 0)) :
    Tendsto (fun n => shearAccommodation (e n) lam mu 0 2) l (𝓝 0) ∧
    Tendsto (fun n => shearAccommodation (e n) lam mu 1 2) l (𝓝 0) ∧
    Tendsto (fun n => shearAccommodation (e n) lam mu 0 1) l (𝓝 1) := by
  have hz := tendsto_axisWeight_oblate e h hr
  obtain ⟨hx, hy⟩ := tendsto_axisWeight_equatorial e h hz
  norm_num at hx hy
  refine ⟨?_, ?_, ?_⟩
  · simpa using tendsto_shearAccommodation_of_axisWeight_zero e lam mu 0 2 hx hz
  · simpa using tendsto_shearAccommodation_of_axisWeight_zero e lam mu 1 2 hy hz
  · simpa using tendsto_shearAccommodation_of_axisWeight_zero e lam mu 0 1 hx hy


end LeanSolid.Elastostatics.Eshelby
