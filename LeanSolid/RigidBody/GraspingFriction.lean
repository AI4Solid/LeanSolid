module

public import LeanSolid.RigidBody.Grasping
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Coulomb friction and positive normal preload -/

@[expose] public section

noncomputable section

namespace LeanSolid.RigidBody.Grasping

open LeanSolid.Math Matrix

variable {ι W T : Type*} [Fintype ι] [AddCommGroup W] [Module ℝ W]

/-- Wrench balance with nonnegative normal loads and independently supplied
tangential forces. `admissible` specifies the tangential directions. -/
def IsUnboundedFrictionClosure (normal : ι → W) (tangent : ι → T → W)
    (admissible : ι → T → Prop) : Prop :=
  ∀ external : W, ∃ load : ι → ℝ, ∃ slip : ι → T,
    (∀ i, 0 ≤ load i) ∧ (∀ i, admissible i (slip i)) ∧
    Fintype.linearCombination ℝ normal load + (∑ i, tangent i (slip i)) = -external

/-- Coulomb wrench balance. The tangential force magnitude cannot exceed the
coefficient of friction times the corresponding normal load. -/
def IsCoulombClosure (normal : ι → W) (tangent : ι → T → W)
    (admissible : ι → T → Prop) (size : T → ℝ) (μ : ℝ) : Prop :=
  ∀ external : W, ∃ load : ι → ℝ, ∃ slip : ι → T,
    (∀ i, 0 ≤ load i) ∧ (∀ i, admissible i (slip i)) ∧
    (∀ i, size (slip i) ≤ μ * load i) ∧
    Fintype.linearCombination ℝ normal load + (∑ i, tangent i (slip i)) = -external

/-- Lemma 9 of Markenscoff, Ni and Papadimitriou. A strictly positive normal
preload with zero net wrench makes the Coulomb bound irrelevant to the set
of attainable external wrenches, for every positive friction coefficient. -/
theorem coulombClosure_iff_unbounded_of_preload
    (normal : ι → W) (tangent : ι → T → W) (admissible : ι → T → Prop)
    (size : T → ℝ) (hsize : ∀ v, 0 ≤ size v) {μ : ℝ} (hμ : 0 < μ)
    (preload : ι → ℝ) (hpos : ∀ i, 0 < preload i)
    (hzero : Fintype.linearCombination ℝ normal preload = 0) :
    IsCoulombClosure normal tangent admissible size μ ↔
      IsUnboundedFrictionClosure normal tangent admissible := by
  constructor
  · intro h external
    obtain ⟨load, slip, hload, htangent, _, hbalance⟩ := h external
    exact ⟨load, slip, hload, htangent, hbalance⟩
  · intro h external
    obtain ⟨load, slip, hload, htangent, hbalance⟩ := h external
    let scale : ℝ := ∑ i, size (slip i) / (μ * preload i)
    have hterm (i : ι) : 0 ≤ size (slip i) / (μ * preload i) :=
      div_nonneg (hsize _) (mul_nonneg hμ.le (hpos i).le)
    have hscale : 0 ≤ scale := Finset.sum_nonneg fun i _ => hterm i
    refine ⟨load + scale • preload, slip, ?_, htangent, ?_, ?_⟩
    · intro i
      exact add_nonneg (hload i) (mul_nonneg hscale (hpos i).le)
    · intro i
      have hle : size (slip i) / (μ * preload i) ≤ scale :=
        Finset.single_le_sum (fun j _ => hterm j) (Finset.mem_univ i)
      have hcapacity := (div_le_iff₀ (mul_pos hμ (hpos i))).mp hle
      change size (slip i) ≤ μ * (load i + scale * preload i)
      calc
        size (slip i) ≤ scale * (μ * preload i) := hcapacity
        _ = μ * (scale * preload i) := mul_left_comm _ _ _
        _ ≤ μ * (load i + scale * preload i) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (hload i)) hμ.le
    · rw [map_add, map_smul, hzero, smul_zero, add_zero]
      exact hbalance

/-- Positive changes of normal scale preserve force balance and invert the
change of normal load. -/
theorem IsCoulombClosure.rescale
    (normal : ι → W) (tangent : ι → T → W) (admissible : ι → T → Prop) (size : T → ℝ)
    (scale : ι → ℝ) {μold μnew : ℝ}
    (hscale : ∀ i, 0 < scale i) (hcoeff : ∀ i, μold * scale i ≤ μnew)
    (h : IsCoulombClosure normal tangent admissible size μold) :
    IsCoulombClosure (fun i => scale i • normal i) tangent admissible size μnew := by
  intro external
  obtain ⟨load, slip, hload, htangent, hcap, hbalance⟩ := h external
  let newLoad (i : ι) := load i / scale i
  refine ⟨newLoad, slip, fun i => div_nonneg (hload i) (hscale i).le, htangent, ?_, ?_⟩
  · intro i
    apply (hcap i).trans
    change μold * load i ≤ μnew * (load i / scale i)
    rw [← mul_div_assoc]
    apply (le_div_iff₀ (hscale i)).mpr
    rw [mul_right_comm μold]
    exact mul_le_mul_of_nonneg_right (hcoeff i) (hload i)
  · have hw (i : ι) : newLoad i • (scale i • normal i) = load i • normal i := by
      rw [smul_smul]
      have he : newLoad i * scale i = load i := div_mul_cancel₀ _ (hscale i).ne'
      rw [he]
    simp only [Fintype.linearCombination_apply] at hbalance ⊢
    simpa only [hw] using hbalance

/-- Spatial Coulomb closure, using the Euclidean magnitude of tangent forces. -/
def IsSpatialCoulombClosure (origin : Vector 3) (point inward : ι → Vector 3) (μ : ℝ) : Prop :=
  IsCoulombClosure (fun i => spatialFinger origin (point i) (inward i))
    (fun i => spatialFinger origin (point i))
    (fun i tangent => inward i ⬝ᵥ tangent = 0)
    (fun tangent => Real.sqrt (tangent ⬝ᵥ tangent)) μ

/-- Rescaling a normal by a positive factor divides its load by the same
factor. The coefficient inequality ensures that the old tangential force
still fits the new Coulomb bound. -/
theorem IsSpatialCoulombClosure.rescale_normals
    (origin : Vector 3) (point inward : ι → Vector 3) (scale : ι → ℝ)
    {μold μnew : ℝ} (hscale : ∀ i, 0 < scale i)
    (hcoeff : ∀ i, μold * scale i ≤ μnew)
    (h : IsSpatialCoulombClosure origin point inward μold) :
    IsSpatialCoulombClosure origin point (fun i => scale i • inward i) μnew := by
  have he (i : ι) (v : Vector 3) : (scale i • inward i) ⬝ᵥ v = 0 ↔ inward i ⬝ᵥ v = 0 := by
    rw [smul_dotProduct, smul_eq_mul, mul_eq_zero]
    simp [(hscale i).ne']
  have hw (i : ι) : spatialFinger origin (point i) (scale i • inward i) =
      scale i • spatialFinger origin (point i) (inward i) := by
    simp only [spatialFinger, torque, map_smul, Prod.smul_mk]
  simpa only [IsSpatialCoulombClosure, hw, he] using
    IsCoulombClosure.rescale _ _ _ _ scale hscale hcoeff h

/-- If fixed contacts close for every positive coefficient, they retain
that property after any positive rescaling of the normals, including
normalization to unit length. -/
theorem spatialCoulombClosure_all_pos_rescale_normals
    (origin : Vector 3) (point inward : ι → Vector 3) (scale : ι → ℝ)
    (hscale : ∀ i, 0 < scale i)
    (h : ∀ μ > (0 : ℝ), IsSpatialCoulombClosure origin point inward μ)
    (μ : ℝ) (hμ : 0 < μ) :
    IsSpatialCoulombClosure origin point (fun i => scale i • inward i) μ := by
  let bound := 1 + ∑ i, scale i
  have hb : 0 < bound := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun i _ => (hscale i).le)
  have hle (i : ι) : scale i ≤ bound := by
    exact (Finset.single_le_sum (fun j _ => (hscale j).le) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left zero_le_one)
  apply IsSpatialCoulombClosure.rescale_normals origin point inward scale hscale ?_
    (h (μ / bound) (div_pos hμ hb))
  intro i
  calc
    μ / bound * scale i ≤ μ / bound * bound :=
      mul_le_mul_of_nonneg_left (hle i) (div_nonneg hμ.le hb.le)
    _ = μ := div_mul_cancel₀ _ hb.ne'

/-- Planar Coulomb closure, using the Euclidean magnitude of tangent forces. -/
def IsPlanarCoulombClosure (origin : Vector 2) (point inward : ι → Vector 2) (μ : ℝ) : Prop :=
  IsCoulombClosure (fun i => planarFinger origin (point i) (inward i))
    (fun i => planarFinger origin (point i))
    (fun i tangent => inward i ⬝ᵥ tangent = 0)
    (fun tangent => Real.sqrt (tangent ⬝ᵥ tangent)) μ

/-- Planar closure for every positive coefficient is invariant under
positive normal rescalings. -/
theorem planarCoulombClosure_all_pos_rescale_normals
    (origin : Vector 2) (point inward : ι → Vector 2) (scale : ι → ℝ)
    (hscale : ∀ i, 0 < scale i)
    (h : ∀ μ > (0 : ℝ), IsPlanarCoulombClosure origin point inward μ)
    (μ : ℝ) (hμ : 0 < μ) :
    IsPlanarCoulombClosure origin point (fun i => scale i • inward i) μ := by
  let bound := 1 + ∑ i, scale i
  have hb : 0 < bound := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun i _ => (hscale i).le)
  have hcoeff (i : ι) : μ / bound * scale i ≤ μ := by
    have hle : scale i ≤ bound :=
      (Finset.single_le_sum (fun j _ => (hscale j).le) (Finset.mem_univ i)).trans
        (le_add_of_nonneg_left zero_le_one)
    calc
      μ / bound * scale i ≤ μ / bound * bound :=
        mul_le_mul_of_nonneg_left hle (div_nonneg hμ.le hb.le)
      _ = μ := div_mul_cancel₀ _ hb.ne'
  have he (i : ι) (v : Vector 2) : (scale i • inward i) ⬝ᵥ v = 0 ↔ inward i ⬝ᵥ v = 0 := by
    rw [smul_dotProduct, smul_eq_mul, mul_eq_zero]
    simp [(hscale i).ne']
  have hw (i : ι) : planarFinger origin (point i) (scale i • inward i) =
      scale i • planarFinger origin (point i) (inward i) := by
    simp only [planarFinger, Prod.smul_mk, Pi.smul_apply, smul_eq_mul]
    congr 1
    ring
  simpa only [IsPlanarCoulombClosure, hw, he] using
    IsCoulombClosure.rescale _ _ _ _ scale hscale hcoeff (h (μ / bound) (div_pos hμ hb))

end LeanSolid.RigidBody.Grasping
