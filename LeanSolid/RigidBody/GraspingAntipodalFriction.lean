module

public import LeanSolid.RigidBody.GraspingFriction
public import LeanSolid.RigidBody.GraspingSelection
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Spatial friction closure with an antipodal pair -/

@[expose] public section

noncomputable section

namespace LeanSolid.RigidBody.Grasping

open LeanSolid.Math Matrix

/-- Euclidean length of a spatial contact force. -/
def contactForceMagnitude (f : Vector 3) : ℝ := Real.sqrt (f ⬝ᵥ f)

/-- Two antipodal radial contacts can balance every spatial wrench with
zero moment component along their common axis, with any positive Coulomb
coefficient. A common positive increment of the normal loads supplies the
friction capacity without changing the resultant wrench. -/
theorem antipodal_pair_balance
    (origin n : Vector 3) (hn : n ≠ 0) (radius : ℝ) (hr : 0 < radius)
    (p q : Vector 3) (hp : p - origin = -(radius • n)) (hq : q - origin = radius • n)
    (force moment : Vector 3) (hmoment : n ⬝ᵥ moment = 0) {μ : ℝ} (hμ : 0 < μ) :
    ∃ (a b : ℝ) (u v : Vector 3), 0 ≤ a ∧ 0 ≤ b ∧
      n ⬝ᵥ u = 0 ∧ (-n) ⬝ᵥ v = 0 ∧
      contactForceMagnitude u ≤ μ * a ∧ contactForceMagnitude v ≤ μ * b ∧
      (a • spatialFinger origin p n + b • spatialFinger origin q (-n)) +
        (spatialFinger origin p u + spatialFinger origin q v) = (force, moment) := by
  let square := n ⬝ᵥ n
  have hsq : square ≠ 0 := fun hz => hn (dotProduct_self_eq_zero.mp hz)
  let axial := (n ⬝ᵥ force) / square
  let parallel := axial • n
  let lateral := force - parallel
  let diff := (-(radius * square)⁻¹ : ℝ) • crossProduct n moment
  let u := (1 / 2 : ℝ) • (lateral - diff)
  let v := (1 / 2 : ℝ) • (lateral + diff)
  let pad := max (contactForceMagnitude u) (contactForceMagnitude v) / μ
  let a := pad + max axial 0
  let b := pad + max (-axial) 0
  have hpad : 0 ≤ pad :=
    div_nonneg ((Real.sqrt_nonneg _).trans (le_max_left _ _)) hμ.le
  have ha : 0 ≤ a := add_nonneg hpad (le_max_right _ _)
  have hb : 0 ≤ b := add_nonneg hpad (le_max_right _ _)
  have hl : n ⬝ᵥ lateral = 0 := by
    dsimp only [lateral, parallel, axial]
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ hsq, sub_self]
  have hd : n ⬝ᵥ diff = 0 := by
    simp only [diff, dotProduct_smul, dot_self_cross, smul_zero]
  have hu : n ⬝ᵥ u = 0 := by simp only [u, dotProduct_smul, dotProduct_sub, hl, hd, sub_zero, smul_zero]
  have hv : (-n) ⬝ᵥ v = 0 := by
    simp only [v, neg_dotProduct, dotProduct_smul, dotProduct_add, hl, hd, add_zero,
      smul_zero, neg_zero]
  have hpadCapacity : μ * pad = max (contactForceMagnitude u) (contactForceMagnitude v) := by
    dsimp only [pad]
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ hμ.ne']
  have hca : contactForceMagnitude u ≤ μ * a := by
    refine (le_max_left (contactForceMagnitude u) (contactForceMagnitude v)).trans ?_
    rw [← hpadCapacity]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (le_max_right _ _)) hμ.le
  have hcb : contactForceMagnitude v ≤ μ * b := by
    refine (le_max_right (contactForceMagnitude u) (contactForceMagnitude v)).trans ?_
    rw [← hpadCapacity]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (le_max_right _ _)) hμ.le
  have hab : a - b = axial := by
    dsimp only [a, b]
    by_cases h : 0 ≤ axial
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
      ring
    · rw [max_eq_right (le_of_not_ge h), max_eq_left (neg_nonneg.mpr (le_of_not_ge h))]
      ring
  have huv : u + v = lateral := by
    rw [show u = (1 / 2 : ℝ) • (lateral - diff) from rfl,
      show v = (1 / 2 : ℝ) • (lateral + diff) from rfl, ← smul_add]
    have h : (lateral - diff) + (lateral + diff) = (2 : ℝ) • lateral := by rw [two_smul]; abel
    rw [h, smul_smul]
    norm_num
  have hvu : v - u = diff := by
    rw [show v = (1 / 2 : ℝ) • (lateral + diff) from rfl,
      show u = (1 / 2 : ℝ) • (lateral - diff) from rfl, ← smul_sub]
    have h : (lateral + diff) - (lateral - diff) = (2 : ℝ) • diff := by rw [two_smul]; abel
    rw [h, smul_smul]
    norm_num
  have htorque : radius • crossProduct n diff = moment := by
    dsimp only [diff]
    rw [map_smul, cross_cross_eq_smul_sub_smul', hmoment, zero_smul, zero_sub,
      smul_neg, neg_smul, neg_neg, smul_smul, smul_smul]
    have hcancel : radius * (radius * square)⁻¹ * square = 1 := by
      rw [show radius * (radius * square)⁻¹ * square = (radius * square) * (radius * square)⁻¹ by ring,
        mul_inv_cancel₀ (mul_ne_zero hr.ne' hsq)]
    change (radius * (radius * square)⁻¹ * square) • moment = moment
    rw [hcancel, one_smul]
  refine ⟨a, b, u, v, ha, hb, hu, hv, hca, hcb, ?_⟩
  apply Prod.ext
  · change (a • n + b • (-n)) + (u + v) = force
    rw [smul_neg, ← sub_eq_add_neg, ← sub_smul, hab, huv]
    change parallel + (force - parallel) = force
    abel
  · change (a • torque origin p n + b • torque origin q (-n)) +
      (torque origin p u + torque origin q v) = moment
    simp only [torque, hp, hq, map_neg, map_smul, LinearMap.neg_apply, LinearMap.smul_apply,
      cross_self, smul_zero, neg_zero, zero_add]
    rw [add_comm (-(radius • (crossProduct n) u)), ← sub_eq_add_neg, ← smul_sub,
      ← map_sub, hvu]
    exact htorque

/-- The antipodal subcase of the four-contact construction. Two additional
normal-only contacts provide opposite signs of moment about the pair axis.
The two original contacts supply all remaining force and moment components. -/
theorem spatialCoulombClosure_of_antipodal_pair_and_opposite_axial_moments
    (origin : Vector 3) (point inward : Fin 4 → Vector 3) (radius : ℝ) (hr : 0 < radius)
    (hn : inward 0 ≠ 0) (hopposite : inward 1 = -inward 0)
    (h0 : point 0 - origin = -(radius • inward 0))
    (h1 : point 1 - origin = radius • inward 0)
    (hplus : 0 < inward 0 ⬝ᵥ torque origin (point 2) (inward 2))
    (hminus : inward 0 ⬝ᵥ torque origin (point 3) (inward 3) < 0)
    {μ : ℝ} (hμ : 0 < μ) :
    IsSpatialCoulombClosure origin point inward μ := by
  intro external
  let target := -external
  let n := inward 0
  let plus := spatialFinger origin (point 2) (inward 2)
  let minus := spatialFinger origin (point 3) (inward 3)
  let axial := n ⬝ᵥ target.2
  let cp := max axial 0 / (n ⬝ᵥ plus.2)
  let cm := min axial 0 / (n ⬝ᵥ minus.2)
  have hcp : 0 ≤ cp := div_nonneg (le_max_right _ _) hplus.le
  have hcm : 0 ≤ cm := by
    dsimp only [cm]
    rw [div_eq_mul_inv]
    exact mul_nonneg_of_nonpos_of_nonpos (min_le_right _ _) (inv_nonpos.mpr hminus.le)
  let remainder := target - (cp • plus + cm • minus)
  have hperp : n ⬝ᵥ remainder.2 = 0 := by
    change n ⬝ᵥ (target.2 - (cp • plus.2 + cm • minus.2)) = 0
    rw [dotProduct_sub, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    change axial - (cp * (n ⬝ᵥ plus.2) + cm * (n ⬝ᵥ minus.2)) = 0
    dsimp only [cp, cm]
    have hpn : n ⬝ᵥ plus.2 ≠ 0 := hplus.ne'
    have hmn : n ⬝ᵥ minus.2 ≠ 0 := hminus.ne
    rw [div_mul_cancel₀ _ hpn, div_mul_cancel₀ _ hmn]
    by_cases h : 0 ≤ axial
    · rw [max_eq_left h, min_eq_right h, add_zero, sub_self]
    · rw [max_eq_right (le_of_not_ge h), min_eq_left (le_of_not_ge h), zero_add, sub_self]
  obtain ⟨a, b, u, v, ha, hb, hu, hv, hca, hcb, hbalance⟩ :=
    antipodal_pair_balance origin n hn radius hr (point 0) (point 1) h0 h1
      remainder.1 remainder.2 hperp hμ
  have hbalance' :
      (a • spatialFinger origin (point 0) (inward 0) +
        b • spatialFinger origin (point 1) (inward 1)) +
      (spatialFinger origin (point 0) u + spatialFinger origin (point 1) v) = remainder := by
    rw [hopposite]
    exact hbalance
  refine ⟨![a, b, cp, cm], ![u, v, 0, 0], ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact ha
    · exact hb
    · exact hcp
    · exact hcm
  · intro i
    fin_cases i
    · exact hu
    · change inward 1 ⬝ᵥ v = 0
      rw [hopposite]
      exact hv
    · exact dotProduct_zero _
    · exact dotProduct_zero _
  · intro i
    fin_cases i
    · exact hca
    · exact hcb
    · change Real.sqrt ((0 : Vector 3) ⬝ᵥ 0) ≤ μ * cp
      simpa only [dotProduct_zero, Real.sqrt_zero] using mul_nonneg hμ.le hcp
    · change Real.sqrt ((0 : Vector 3) ⬝ᵥ 0) ≤ μ * cm
      simpa only [dotProduct_zero, Real.sqrt_zero] using mul_nonneg hμ.le hcm
  · have hzero (x : Vector 3) : spatialFinger origin x 0 = 0 := by
      change (0, crossProduct (x - origin) 0) = 0
      rw [map_zero]
      rfl
    simp only [Fintype.linearCombination_apply, Fin.sum_univ_four]
    change
      (a • spatialFinger origin (point 0) (inward 0) +
        b • spatialFinger origin (point 1) (inward 1) + cp • plus + cm • minus) +
        (spatialFinger origin (point 0) u + spatialFinger origin (point 1) v +
          spatialFinger origin (point 2) 0 + spatialFinger origin (point 3) 0) = target
    simp only [hzero, add_zero]
    calc
      _ = ((a • spatialFinger origin (point 0) (inward 0) +
          b • spatialFinger origin (point 1) (inward 1)) +
          (spatialFinger origin (point 0) u + spatialFinger origin (point 1) v)) +
          (cp • plus + cm • minus) := by abel
      _ = target := by rw [hbalance']; dsimp only [remainder]; abel

/-- One additional contact suffices if its normal produces no axial moment
and a tangent direction produces a nonzero axial moment. The original pair
balances the supplemental normal load as well as the remaining wrench. -/
theorem spatialCoulombClosure_of_antipodal_pair_and_tangential_axial_moment
    (origin : Vector 3) (point inward : Fin 3 → Vector 3) (radius : ℝ)
    (hr : 0 < radius) (hn : inward 0 ≠ 0) (hOpp : inward 1 = -inward 0)
    (h0 : point 0 - origin = -(radius • inward 0))
    (h1 : point 1 - origin = radius • inward 0)
    (hNormal : inward 0 ⬝ᵥ torque origin (point 2) (inward 2) = 0)
    (t : Vector 3) (hTangent : inward 2 ⬝ᵥ t = 0)
    (hMoment : inward 0 ⬝ᵥ torque origin (point 2) t ≠ 0)
    {μ : ℝ} (hμ : 0 < μ) : IsSpatialCoulombClosure origin point inward μ := by
  intro external
  let target := -external
  let n := inward 0
  let k := (n ⬝ᵥ target.2) / (n ⬝ᵥ torque origin (point 2) t)
  let w := k • t
  let c := contactForceMagnitude w / μ
  let extra := c • spatialFinger origin (point 2) (inward 2) + spatialFinger origin (point 2) w
  let remainder := target - extra
  have hc : 0 ≤ c := div_nonneg (Real.sqrt_nonneg _) hμ.le
  have hw : inward 2 ⬝ᵥ w = 0 := by
    dsimp only [w]
    rw [dotProduct_smul, hTangent, smul_zero]
  have hcap : contactForceMagnitude w ≤ μ * c := by
    dsimp only [c]
    rw [mul_comm, div_mul_cancel₀ _ hμ.ne']
  have hperp : n ⬝ᵥ remainder.2 = 0 := by
    change n ⬝ᵥ (target.2 - (c • torque origin (point 2) (inward 2) +
      torque origin (point 2) (k • t))) = 0
    change n ⬝ᵥ (target.2 - (c • crossProduct (point 2 - origin) (inward 2) +
      crossProduct (point 2 - origin) (k • t))) = 0
    rw [map_smul, dotProduct_sub, dotProduct_add, dotProduct_smul, dotProduct_smul]
    change n ⬝ᵥ target.2 - (c * (n ⬝ᵥ torque origin (point 2) (inward 2)) +
      k * (n ⬝ᵥ torque origin (point 2) t)) = 0
    rw [hNormal, mul_zero, zero_add]
    dsimp only [k]
    rw [div_mul_cancel₀ _ hMoment, sub_self]
  obtain ⟨a, b, u, v, ha, hb, hu, hv, hca, hcb, hbalance⟩ :=
    antipodal_pair_balance origin n hn radius hr (point 0) (point 1) h0 h1
      remainder.1 remainder.2 hperp hμ
  refine ⟨![a, b, c], ![u, v, w], ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact ha
    · exact hb
    · exact hc
  · intro i
    fin_cases i
    · exact hu
    · change inward 1 ⬝ᵥ v = 0
      rwa [hOpp]
    · exact hw
  · intro i
    fin_cases i
    · exact hca
    · exact hcb
    · exact hcap
  · simp only [Fintype.linearCombination_apply, Fin.sum_univ_three]
    change (a • spatialFinger origin (point 0) n +
        b • spatialFinger origin (point 1) (inward 1) +
        c • spatialFinger origin (point 2) (inward 2)) +
      (spatialFinger origin (point 0) u + spatialFinger origin (point 1) v +
        spatialFinger origin (point 2) w) = target
    rw [hOpp]
    calc
      _ = ((a • spatialFinger origin (point 0) n +
            b • spatialFinger origin (point 1) (-n)) +
          (spatialFinger origin (point 0) u + spatialFinger origin (point 1) v)) +
          extra := by dsimp only [extra]; abel
      _ = target := by
        rw [hbalance]
        change remainder + extra = target
        exact sub_add_cancel target extra

/-- An off-axis contact whose inward normal lies in the meridian plane
supplies the missing axial moment by azimuthal friction. -/
theorem spatialCoulombClosure_of_antipodal_pair_and_meridian_contact
    (origin : Vector 3) (point inward : Fin 3 → Vector 3) (radius : ℝ)
    (hr : 0 < radius) (hn : inward 0 ≠ 0) (hOpp : inward 1 = -inward 0)
    (h0 : point 0 - origin = -(radius • inward 0))
    (h1 : point 1 - origin = radius • inward 0)
    (hoff : crossProduct (inward 0) (point 2 - origin) ≠ 0)
    (hmeridian : inward 2 ⬝ᵥ crossProduct (inward 0) (point 2 - origin) = 0)
    {μ : ℝ} (hμ : 0 < μ) :
    IsSpatialCoulombClosure origin point inward μ := by
  let t := crossProduct (inward 0) (point 2 - origin)
  have axial (f : Vector 3) : inward 0 ⬝ᵥ torque origin (point 2) f = f ⬝ᵥ t := by
    rw [torque, triple_product_permutation (inward 0),
      triple_product_permutation (point 2 - origin)]
  apply spatialCoulombClosure_of_antipodal_pair_and_tangential_axial_moment
    origin point inward radius hr hn hOpp h0 h1 (by rw [axial]; exact hmeridian)
    t hmeridian ?_ hμ
  rw [axial]
  exact fun he => hoff (dotProduct_self_eq_zero.mp he)

/-- Coordinate specialization allowing a tilted incident face normal. Here
`a` and `b` are its radial and axial components. -/
theorem spatialCoulombClosure_of_axial_contacts_and_tilted_normal
    (r d z a b : ℝ) (hr : 0 < r) (hd : d ≠ 0) {μ : ℝ} (hμ : 0 < μ) :
    IsSpatialCoulombClosure (0 : Vector 3)
      ![![0, 0, -r], ![0, 0, r], ![d, 0, z]]
      ![![0, 0, 1], ![0, 0, -1], ![a, 0, b]] μ := by
  have hcross : crossProduct (![0, 0, 1] : Vector 3) (![d, 0, z] : Vector 3) =
      ![0, d, 0] := by
    rw [cross_apply]
    simp
  apply spatialCoulombClosure_of_antipodal_pair_and_meridian_contact
    _ _ _ r hr ?_ ?_ ?_ ?_ ?_ ?_ hμ
  · intro he
    have hz := congrFun he (2 : Fin 3)
    norm_num at hz
  · ext j
    fin_cases j <;> simp
  · ext j
    fin_cases j <;> simp
  · ext j
    fin_cases j <;> simp
  · change crossProduct (![0, 0, 1] : Vector 3) (![d, 0, z] - 0) ≠ 0
    rw [sub_zero, hcross]
    intro he
    exact hd (congrFun he (1 : Fin 3))
  · change (![a, 0, b] : Vector 3) ⬝ᵥ crossProduct (![0, 0, 1] : Vector 3) (![d, 0, z] - 0) = 0
    rw [sub_zero, hcross]
    simp [dotProduct, Fin.sum_univ_three]

private def translateWrenchOrigin (offset : Vector 3) : SpatialWrench →ₗ[ℝ] SpatialWrench :=
  let force := LinearMap.fst ℝ (Vector 3) (Vector 3)
  force.prod (LinearMap.snd ℝ (Vector 3) (Vector 3) + (crossProduct offset).comp force)

/-- Two perpendicular antipodal pairs achieve spatial Coulomb closure. Their
pair centers may differ. The second pair supplies the missing pure moment,
which is independent of the choice of moment origin because its force is zero. -/
theorem spatialCoulombClosure_of_two_antipodal_pairs
    (origin reference : Vector 3) (point inward : Fin 4 → Vector 3)
    (r s : ℝ) (hr : 0 < r) (hs : 0 < s)
    (h0 : point 0 - origin = -(r • inward 0))
    (h1 : point 1 - origin = r • inward 0)
    (h2 : point 2 - reference = -(s • inward 2))
    (h3 : point 3 - reference = s • inward 2)
    (hOpp₁ : inward 1 = -inward 0) (hOpp₂ : inward 3 = -inward 2)
    (hn : inward 0 ≠ 0) (hm : inward 2 ≠ 0) (hPerp : inward 2 ⬝ᵥ inward 0 = 0)
    {μ : ℝ} (hμ : 0 < μ) : IsSpatialCoulombClosure origin point inward μ := by
  intro external
  let target := -external
  let n := inward 0
  let m := inward 2
  let axial := ((n ⬝ᵥ target.2) / (n ⬝ᵥ n)) • n
  have hsq : n ⬝ᵥ n ≠ 0 := fun hz => hn (dotProduct_self_eq_zero.mp hz)
  have hperp1 : n ⬝ᵥ (target.2 - axial) = 0 := by
    dsimp only [axial]
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ hsq, sub_self]
  have hperp2 : m ⬝ᵥ axial = 0 := by
    dsimp only [axial]
    have he : m ⬝ᵥ n = 0 := hPerp
    rw [dotProduct_smul, he, smul_zero]
  obtain ⟨a, b, u, v, ha, hb, hu, hv, hca, hcb, hbal1⟩ :=
    antipodal_pair_balance origin n hn r hr (point 0) (point 1) h0 h1
      target.1 (target.2 - axial) hperp1 hμ
  obtain ⟨c, d, w, z, hc, hd, hw, hz, hcc, hcd, hbal2⟩ :=
    antipodal_pair_balance reference m hm s hs (point 2) (point 3) h2 h3
      0 axial hperp2 hμ
  have hbal1' :
      (a • spatialFinger origin (point 0) (inward 0) +
        b • spatialFinger origin (point 1) (inward 1)) +
      (spatialFinger origin (point 0) u + spatialFinger origin (point 1) v) =
        (target.1, target.2 - axial) := by
    rw [hOpp₁]
    exact hbal1
  have hbal2' :
      (c • spatialFinger origin (point 2) (inward 2) +
        d • spatialFinger origin (point 3) (inward 3)) +
      (spatialFinger origin (point 2) w + spatialFinger origin (point 3) z) =
        ((0 : Vector 3), axial) := by
    rw [hOpp₂]
    have he := congrArg (translateWrenchOrigin (reference - origin)) hbal2
    have translateWrenchOrigin_spatialFinger (origin reference p f : Vector 3) :
        translateWrenchOrigin (reference - origin) (spatialFinger reference p f) =
          spatialFinger origin p f := by
      apply Prod.ext
      · rfl
      · change crossProduct (p - reference) f + crossProduct (reference - origin) f =
          crossProduct (p - origin) f
        rw [← LinearMap.add_apply, ← map_add]
        congr 2
        abel
    simp only [map_add, map_smul, translateWrenchOrigin_spatialFinger] at he
    have hzero : translateWrenchOrigin (reference - origin) ((0 : Vector 3), axial) =
        (0, axial) := by
      apply Prod.ext
      · rfl
      · change axial + crossProduct (reference - origin) 0 = axial
        rw [map_zero, add_zero]
    rw [hzero] at he
    exact he
  refine ⟨![a, b, c, d], ![u, v, w, z], ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact ha
    · exact hb
    · exact hc
    · exact hd
  · intro i
    fin_cases i
    · exact hu
    · change inward 1 ⬝ᵥ v = 0
      rwa [hOpp₁]
    · exact hw
    · change inward 3 ⬝ᵥ z = 0
      rwa [hOpp₂]
  · intro i
    fin_cases i
    · exact hca
    · exact hcb
    · exact hcc
    · exact hcd
  · simp only [Fintype.linearCombination_apply, Fin.sum_univ_four]
    change
      (a • spatialFinger origin (point 0) (inward 0) +
        b • spatialFinger origin (point 1) (inward 1) +
        c • spatialFinger origin (point 2) (inward 2) +
        d • spatialFinger origin (point 3) (inward 3)) +
      (spatialFinger origin (point 0) u + spatialFinger origin (point 1) v +
        spatialFinger origin (point 2) w + spatialFinger origin (point 3) z) = target
    calc
      _ = ((a • spatialFinger origin (point 0) (inward 0) +
              b • spatialFinger origin (point 1) (inward 1)) +
            (spatialFinger origin (point 0) u + spatialFinger origin (point 1) v)) +
          ((c • spatialFinger origin (point 2) (inward 2) +
              d • spatialFinger origin (point 3) (inward 3)) +
            (spatialFinger origin (point 2) w + spatialFinger origin (point 3) z)) := by abel
      _ = target := by
        rw [hbal1', hbal2']
        exact Prod.ext (add_zero _) (sub_add_cancel _ _)

/-- Positive spanning of the available normal wrenches supplies contacts of
both signs of moment about any nonzero axis. -/
theorem exists_opposite_axial_moment_contacts_of_positiveSpanning {ι : Type*}
    (origin axis : Vector 3) (hAxis : axis ≠ 0) (point inward : ι → Vector 3)
    (hspan : IsPositiveSpanning (fun i => spatialFinger origin (point i) (inward i))) :
    (∃ i, 0 < axis ⬝ᵥ torque origin (point i) (inward i)) ∧
      (∃ i, axis ⬝ᵥ torque origin (point i) (inward i) < 0) := by
  have hpositive (n : Vector 3) (hne : n ≠ 0) :
      ∃ i, 0 < n ⬝ᵥ torque origin (point i) (inward i) := by
    by_contra! hnonpos
    let project : SpatialWrench →ₗ[ℝ] ℝ :=
      { toFun := fun w => n ⬝ᵥ w.2
        map_add' := fun _ _ => dotProduct_add _ _ _
        map_smul' := fun r _ => dotProduct_smul r _ _ }
    obtain ⟨s, a, ha, he⟩ := hspan ((0 : Vector 3), n)
    have hh := congrArg project he
    rw [map_sum] at hh
    have hs : (∑ i ∈ s, project (a i • spatialFinger origin (point i) (inward i))) ≤ 0 := by
      apply Finset.sum_nonpos
      intro i hi
      rw [map_smul]
      exact mul_nonpos_of_nonneg_of_nonpos (ha i hi) (hnonpos i)
    have hsq : 0 < n ⬝ᵥ n :=
      lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (n i))
        (fun hz => hne (dotProduct_self_eq_zero.mp hz.symm))
    rw [hh] at hs
    exact (not_le_of_gt hsq) hs
  refine ⟨hpositive axis hAxis, ?_⟩
  obtain ⟨i, hi⟩ := hpositive (-axis) (neg_ne_zero.mpr hAxis)
  rw [neg_dotProduct] at hi
  exact ⟨i, neg_pos.mp hi⟩

/-- If the available normal wrenches positively span, the two missing
axial-moment signs for a given antipodal pair can be selected from the
available boundary contacts. -/
theorem exists_antipodal_four_contact_coulombClosure_of_positiveSpanning {ι : Type*}
    (origin : Vector 3) (point inward : ι → Vector 3) (radius : ℝ) (hr : 0 < radius)
    (p q : ι) (hn : inward p ≠ 0) (hopposite : inward q = -inward p)
    (hp : point p - origin = -(radius • inward p))
    (hq : point q - origin = radius • inward p)
    (hspan : IsPositiveSpanning (fun i => spatialFinger origin (point i) (inward i)))
    {μ : ℝ} (hμ : 0 < μ) :
    ∃ contact : Fin 4 → ι, contact 0 = p ∧ contact 1 = q ∧
      IsSpatialCoulombClosure origin (fun i => point (contact i)) (fun i => inward (contact i)) μ := by
  obtain ⟨⟨pos, hpos⟩, ⟨neg, hneg⟩⟩ :=
    exists_opposite_axial_moment_contacts_of_positiveSpanning origin (inward p) hn point inward hspan
  let contact : Fin 4 → ι := ![p, q, pos, neg]
  exact ⟨contact, rfl, rfl,
    spatialCoulombClosure_of_antipodal_pair_and_opposite_axial_moments origin _ _ radius hr
      hn hopposite hp hq hpos hneg hμ⟩

end LeanSolid.RigidBody.Grasping
