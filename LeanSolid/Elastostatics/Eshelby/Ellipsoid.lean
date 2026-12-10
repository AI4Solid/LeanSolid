module

public import LeanSolid.Math.Definitions
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Tactic.FieldSimp

/-! # Principal coordinates for a three-dimensional ellipsoid

The semiaxes are lengths along an orthonormal Cartesian frame. Translation is
specified by the center; a rotated ellipsoid uses its principal frame.
-/

@[expose] public section

namespace LeanSolid.Elastostatics.Eshelby

open LeanSolid.Math Set

/-- The position and positive semiaxes of an ellipsoid in principal coordinates. -/
structure Ellipsoid where
  center : Vector 3
  semiaxis : Vector 3
  semiaxis_pos : ∀ i, 0 < semiaxis i

/-- Coordinates relative to the center, divided by the corresponding semiaxes. -/
noncomputable def Ellipsoid.normalized (e : Ellipsoid) (x : Vector 3) : Vector 3 :=
  fun i => (x i - e.center i) / e.semiaxis i

/-- Affine coordinate change from the unit ball to the ellipsoid. -/
noncomputable def Ellipsoid.denormalized (e : Ellipsoid) (y : Vector 3) : Vector 3 :=
  fun i => e.center i + e.semiaxis i * y i

@[simp]
theorem Ellipsoid.normalized_denormalized (e : Ellipsoid) (y : Vector 3) :
    e.normalized (e.denormalized y) = y := by
  funext i
  simp [Ellipsoid.normalized, Ellipsoid.denormalized, e.semiaxis_pos i |>.ne', mul_comm]

@[simp]
theorem Ellipsoid.denormalized_normalized (e : Ellipsoid) (x : Vector 3) :
    e.denormalized (e.normalized x) = x := by
  funext i
  simp [Ellipsoid.normalized, Ellipsoid.denormalized, e.semiaxis_pos i |>.ne',
    mul_comm (e.semiaxis i) _, sub_add_cancel, add_comm (e.center i) _]

/-- The open interior of the ellipsoid. -/
def Ellipsoid.interior (e : Ellipsoid) : Set (Vector 3) :=
  {x | ∑ i, (e.normalized x i) ^ 2 < 1}

/-- Unit normalized directions whose projections reach either endpoint at a
boundary point must be the radial direction or its negative. -/
theorem eq_or_eq_neg_of_abs_unit_dot {u v : Vector 3}
    (hu : ∑ i, (u i) ^ 2 = 1) (hv : ∑ i, (v i) ^ 2 = 1)
    (h : |∑ i, u i * v i| = 1) : u = v ∨ u = -v := by
  have hunit (w : Vector 3) (hw : ∑ i, (w i) ^ 2 = 1)
      (hd : ∑ i, u i * w i = 1) : u = w := by
    have hz : ∑ i, (u i - w i) ^ 2 = 0 := by
      calc
        _ = (∑ i, (u i) ^ 2) + (∑ i, (w i) ^ 2) - 2 * ∑ i, u i * w i := by
          rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro i _
          ring
        _ = _ := by rw [hu, hw, hd]; norm_num
    have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (u i - w i))).mp hz
    funext i
    apply sub_eq_zero.mp
    by_contra hne
    exact (pow_ne_zero 2 hne) (hall i (Finset.mem_univ i))
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp h with hp | hn
  · exact Or.inl (hunit v hv hp)
  · apply Or.inr
    apply hunit (-v)
    · simpa only [Pi.neg_apply, neg_sq] using hv
    · simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, hn, neg_neg]

theorem Ellipsoid.interior_eq_image (e : Ellipsoid) :
    e.interior = e.denormalized '' {y | ∑ i, (y i) ^ 2 < 1} := by
  ext x
  constructor
  · exact fun hx => ⟨e.normalized x, hx, e.denormalized_normalized x⟩
  · rintro ⟨y, hy, rfl⟩
    change (∑ i, (e.normalized (e.denormalized y) i) ^ 2) < 1
    rw [e.normalized_denormalized]
    exact hy

theorem Ellipsoid.isOpen_interior (e : Ellipsoid) : IsOpen e.interior := by
  apply isOpen_lt _ continuous_const
  exact continuous_finsetSum _ fun i _ =>
    (((continuous_apply i).sub continuous_const).div_const _).pow 2

theorem Ellipsoid.center_mem_interior (e : Ellipsoid) : e.center ∈ e.interior := by
  change (∑ i, ((e.center i - e.center i) / e.semiaxis i) ^ 2) < 1
  simp

/-- Each principal coordinate lies strictly between its supporting planes. -/
theorem Ellipsoid.abs_sub_center_lt_semiaxis (e : Ellipsoid) {x : Vector 3}
    (hx : x ∈ e.interior) (i : Fin 3) : |x i - e.center i| < e.semiaxis i := by
  change (∑ j, (e.normalized x j) ^ 2) < 1 at hx
  have hi : (e.normalized x i) ^ 2 < 1 :=
    (Finset.single_le_sum (fun j _ => sq_nonneg (e.normalized x j)) (Finset.mem_univ i)).trans_lt hx
  have hi' : |e.normalized x i| < 1 := by
    rw [abs_lt]
    constructor <;> nlinarith
  rw [Ellipsoid.normalized, abs_div, abs_of_pos (e.semiaxis_pos i),
    div_lt_iff₀ (e.semiaxis_pos i), one_mul] at hi'
  exact hi'

theorem Ellipsoid.isBounded_interior (e : Ellipsoid) : Bornology.IsBounded e.interior := by
  let R := ‖e.center‖ + ∑ i, e.semiaxis i
  have hR : 0 ≤ R := add_nonneg (norm_nonneg _) (Finset.sum_nonneg fun i _ => (e.semiaxis_pos i).le)
  refine isBounded_iff_forall_norm_le.mpr ⟨R, fun x hx => (pi_norm_le_iff_of_nonneg hR).mpr ?_⟩
  intro i
  have ha : e.semiaxis i ≤ ∑ j, e.semiaxis j :=
    Finset.single_le_sum (fun j _ => (e.semiaxis_pos j).le) (Finset.mem_univ i)
  calc
    ‖x i‖ = ‖(x i - e.center i) + e.center i‖ := by rw [sub_add_cancel]
    _ ≤ ‖x i - e.center i‖ + ‖e.center i‖ := norm_add_le _ _
    _ ≤ R := by
      change ‖x i - e.center i‖ + ‖e.center i‖ ≤ ‖e.center‖ + ∑ j, e.semiaxis j
      rw [add_comm ‖x i - e.center i‖]
      exact add_le_add (norm_le_pi_norm e.center i)
        (((Real.norm_eq_abs _).trans_lt (e.abs_sub_center_lt_semiaxis hx i)).le.trans ha)

/-- Every unit direction gives a plane coordinate strictly between the two
supporting planes of the normalized unit ball at an interior point. -/
theorem Ellipsoid.abs_projection_lt_one (e : Ellipsoid) {x n : Vector 3}
    (hx : x ∈ e.interior) (hn : ∑ i, (n i) ^ 2 = 1) :
    |∑ i, n i * e.normalized x i| < 1 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ n (e.normalized x)
  rw [hn, one_mul] at h
  change (∑ i, (e.normalized x i) ^ 2) < 1 at hx
  have hsq := h.trans_lt hx
  rw [abs_lt]
  constructor <;> nlinarith

end LeanSolid.Elastostatics.Eshelby
