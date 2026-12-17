module

public import LeanSolid.ContinuumMechanics.Hyperelasticity.BiotTransport
public import LeanSolid.ContinuumMechanics.Hyperelasticity.BiotConverse
public import LeanSolid.ContinuumMechanics.Hyperelasticity.BiotRigidity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace LeanSolid.ContinuumMechanics.Hyperelasticity
open LeanSolid.Math

open scoped Matrix

/-- Plane strain (3.21)–(3.25), (4.1)–(4.2), (4.11). The pressure
multiplier makes the transverse surface traction vanish. -/
theorem biot_plane_path {m x : ℝ} (hm : 0 < m) (hx : 0 < x) :
    let a : Vector 3 := ![x,1/x,1]
    let σ := incompressibleNeoHookeanCauchy m (m/x^2) (Matrix.diagonal a)
    let μ := biotModulus m a 0 1
    jacobian (Matrix.diagonal a) = 1 ∧ σ 1 1 = 0 ∧
    σ 0 0 = m*biotPlaneLaw x ∧ μ = m/2*(x^2+1/x^2) ∧
    -σ 0 0 / (2*μ) = biotZeta (x^4) ∧
    a 0 ^ 2 = x^4 * a 1 ^ 2 ∧
    Real.sqrt ((1 - biotZeta (x^4))/(1 + biotZeta (x^4))) = x^2 := by
  dsimp only
  rw [biot_decay_ratio (by positivity), show x^4 = (x^2)^2 by ring,
    Real.sqrt_sq (sq_nonneg _)]
  simp [jacobian, Matrix.det_diagonal, Fin.prod_univ_three, incompressibleNeoHookeanCauchy,
    leftCauchyGreen, biotModulus, biotPlaneLaw, biotZeta, hx.ne']
  repeat' apply And.intro
  all_goals field_simp
  all_goals ring

/-- Uniaxial prestress (3.26)–(3.29), (4.12)–(4.13). The common
lateral stretch r satisfies x r² = 1. -/
theorem biot_uniaxial_path {m x r : ℝ} (hm : 0 < m) (hx : 0 < x)
    (hj : x*r^2 = 1) :
    let a : Vector 3 := ![x,r,r]
    let σ := incompressibleNeoHookeanCauchy m (m/x) (Matrix.diagonal a)
    let μ := biotModulus m a 0 1
    σ 1 1 = 0 ∧ σ 2 2 = 0 ∧ σ 0 0 = m*(x^2-1/x) ∧
    μ = m/2*(x^2+1/x) ∧ -σ 0 0 / (2*μ) = biotZeta (x^3) ∧
    a 0 ^ 2 = x^3 * a 1 ^ 2 ∧
    Real.sqrt ((1 - biotZeta (x^3))/(1 + biotZeta (x^3))) = Real.sqrt (x^3) := by
  have h := neoHookean_uniaxial m x r (m/x) hx.ne' hj
  obtain ⟨_,h₁,h₂⟩ := h
  have hz := h₁.mpr rfl
  obtain ⟨ha,hb⟩ := h₂ hz
  have hr : r^2 = 1/x := (eq_div_iff hx.ne').mpr (by rw [mul_comm,hj])
  dsimp only
  rw [hz, hb, ha, biot_decay_ratio (by positivity)]
  simp only [biotModulus, Matrix.cons_val_zero, Matrix.cons_val_one, hr, biotZeta]
  repeat' apply And.intro
  all_goals first | trivial | field_simp
  ring


/-- Direct comparison on the two distinct loading paths. -/
theorem biot_threshold_comparison {x u : ℝ}
    (hx : 0 < x) (hc : x < 1) (hp : x^4 - 2*x + 1 = 0)
    (hu : 0 < u) (hl : u < 1) (he : biotCubic (biotZeta (u^3)) = 0) :
    u^3 = x^4 ∧ u < x ∧ 1/u - u^2 < 1/x^2 - x^2 ∧
      2955/10000 < x^2 ∧ x^2 < 2957/10000 := by
  have hz := biot_unique_load.unique
    ⟨biot_zeta_pos (t := u^3) (by positivity) (pow_lt_one₀ hu.le hl (by decide)),he⟩
    ⟨biot_zeta_pos (t := x^4) (by positivity) (pow_lt_one₀ hx.le hc (by decide)),
      (biot_cubic_plane hx hc).mpr hp⟩
  have h₁ := biot_compressed_root_decimal_bounds x hx hc hp
  have h₂ := biot_uniaxial_bounds hu hl he
  have h₃ := biot_plane_pressure_bounds hx hc hp
  have h₄ := biot_uniaxial_pressure_bounds hu hl he
  exact ⟨biot_zeta_injective (by positivity) (by positivity) hz, by linarith, by linarith,
    by linarith [pow_lt_pow_left₀ h₁.1 (by norm_num) (by decide : (2:ℕ) ≠ 0)],
    by linarith [pow_lt_pow_left₀ h₁.2 hx.le (by decide : (2:ℕ) ≠ 0)]⟩


open Filter
open scoped Topology

/-- A nonzero decaying stream profile for a free surface in the compressed
half-space y<0. The squared ratio t of axial to normal stretch is x⁴ for
plane strain and u³ for uniaxial stress. l is positive angular wavenumber. -/
def BiotProfileAtRatio (t l : ℝ) : Prop :=
  ∃ f f₁ f₂ f₃ f₄ : ℝ → ℝ,
    (∀ y ≤ 0, HasDerivAt f (f₁ y) y) ∧ (∀ y ≤ 0, HasDerivAt f₁ (f₂ y) y) ∧
    (∀ y ≤ 0, HasDerivAt f₂ (f₃ y) y) ∧ (∀ y ≤ 0, HasDerivAt f₃ (f₄ y) y) ∧
    (∀ y < 0, f₄ y - (1+t)*l^2*f₂ y + t*l^4*f y = 0) ∧
    Tendsto f atBot (𝓝 0) ∧ (∃ y < 0, f y ≠ 0) ∧
    f₂ 0 + l^2*f 0 = 0 ∧ f₃ 0 = (2+t)*l^2*f₁ 0

/-- Exact neutral-mode criterion for all positive wavenumbers and either
loading path. This eliminates the auxiliary plane-strain stretch. -/
theorem biot_profile_iff_cubic {t l : ℝ} (ht : 0 < t) (hc : t < 1) (hl : 0 < l) :
    BiotProfileAtRatio t l ↔ biotCubic (biotZeta t) = 0 := by
  let x := Real.sqrt (Real.sqrt t)
  have hx : 0 < x := by unfold x; positivity
  have he : x^4 = t := by
    rw [show x^4 = (x^2)^2 by ring]
    unfold x
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt ht.le]
  have hs : x < 1 := by
    by_contra! h
    exact hc.not_ge (he ▸ one_le_pow₀ h (n := 4) : 1 ≤ t)
  rw [← he, biot_cubic_plane hx hs]
  constructor
  · rintro ⟨f,a,b,c,d,ha,hb,hd,hf,hg,hi,hn,hj,hk⟩
    exact (biot_quartic_of_positiveWavenumber_profile x l hx hs.le hl
      f a b c d ha hb hd hf hg hi hn hj hk).2
  · intro hr
    obtain ⟨f,a,b,c,d,ha,hb,hd,hf,hg,hi⟩ :=
      biot_exists_profile_of_quartic_positiveWavenumber x l hx hs hl hr
    exact ⟨f,a,b,c,d,fun y _ => ha y,fun y _ => hb y,fun y _ => hd y,
      fun y _ => hf y,fun y _ => hg y,hi⟩

end LeanSolid.ContinuumMechanics.Hyperelasticity
