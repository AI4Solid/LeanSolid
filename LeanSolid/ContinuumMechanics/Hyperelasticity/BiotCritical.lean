module

public import LeanSolid.ContinuumMechanics.Hyperelasticity.Biot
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

/-- Biot (1963), (4.2), (4.13). Dimensionless compressive stress P/(2μ)
as a function of the squared ratio of surface-parallel to normal principal
stretches. The ratio t is positive and below one in strict compression. -/
def biotZeta (t : ℝ) : ℝ := (1 - t) / (1 + t)

/-- Residual of the characteristic equation (2.9) at dimensionless load z. -/
def biotCubic (z : ℝ) : ℝ := z^3 + 2*z^2 - 2

theorem biot_decay_ratio {t : ℝ} (ht : 0 < t) :
    (1 - biotZeta t) / (1 + biotZeta t) = t := by
  have h : 0 < 1 + biotZeta t := by
    unfold biotZeta
    field_simp
    linarith
  rw [div_eq_iff h.ne']
  unfold biotZeta
  field_simp
  ring

theorem biot_cubic_ratio {t : ℝ} (ht : 0 < t) :
    biotCubic (biotZeta t) = 0 ↔ t^3 + 5*t^2 + 11*t - 1 = 0 := by
  unfold biotCubic biotZeta
  field_simp
  constructor <;> intro h <;> linarith

theorem biot_cubic_plane {x : ℝ} (hx : 0 < x) (hc : x < 1) :
    biotCubic (biotZeta (x^4)) = 0 ↔ x^4 - 2*x + 1 = 0 := by
  have h : x^4 < 1 := pow_lt_one₀ hx.le hc (by decide)
  rw [biot_cubic_ratio (by positivity)]
  have e : (x^4 - 1) * ((x^4)^3 + 5*(x^4)^2 + 11*x^4 - 1) =
      (x^4 - 2*x + 1) * (x^4 + 2*x + 1) * ((1+x^4)^2 + 4*x^2) := by ring
  have hp : 0 < x^4 + 2*x + 1 := by positivity
  have hq : 0 < (1+x^4)^2 + 4*x^2 := by positivity
  simpa only [mul_eq_zero, (sub_ne_zero.mpr h.ne), hp.ne', hq.ne', false_or, or_false] using
    (show _ ↔ _ from Iff.of_eq (congrArg (fun a : ℝ => a = 0) e))


theorem biot_cubic_strictMono : StrictMonoOn biotCubic (Set.Ici 0) := by
  intro a ha b _ hab
  change 0 ≤ a at ha
  unfold biotCubic
  have h₂ := pow_lt_pow_left₀ hab ha (show (2 : ℕ) ≠ 0 by decide)
  have h₃ := pow_lt_pow_left₀ hab ha (show (3 : ℕ) ≠ 0 by decide)
  linarith

theorem biot_zeta_pos {t : ℝ} (ht : 0 < t) (hc : t < 1) :
    0 < biotZeta t :=
  div_pos (sub_pos.mpr hc) (by positivity)

theorem biot_unique_load : ∃! z : ℝ, 0 < z ∧ biotCubic z = 0 := by
  obtain ⟨x, ⟨⟨hx,hc⟩,he⟩, _⟩ := biot_existsUnique_compressed_root
  have hz := biot_zeta_pos (t := x^4) (by positivity)
    (pow_lt_one₀ hx.le hc (by decide))
  have hr := (biot_cubic_plane hx hc).mpr he
  refine ⟨_, ⟨hz,hr⟩, ?_⟩
  intro y hy
  exact biot_cubic_strictMono.injOn hy.1.le hz.le (hy.2.trans hr.symm)

theorem biot_load_bounds {z : ℝ} (hz : 0 < z) (he : biotCubic z = 0) :
    839286/1000000 < z ∧ z < 839287/1000000 := by
  constructor
  · by_contra! h
    have h₁ := biot_cubic_strictMono.monotoneOn hz.le
      (show (839286/1000000 : ℝ) ∈ Set.Ici 0 by norm_num) h
    rw [he] at h₁
    norm_num [biotCubic] at h₁
  · by_contra! h
    have h₁ := biot_cubic_strictMono.monotoneOn
      (show (839287/1000000 : ℝ) ∈ Set.Ici 0 by norm_num) hz.le h
    rw [he] at h₁
    norm_num [biotCubic] at h₁


/-- A general principal plane with squared stretch ratio t uses the same
dimensionless stress matrix as plane strain at effective stretch x, x⁴=t. -/
theorem biot_ratio_modes {t x : ℝ} (hx : 0 < x) (hc : x < 1) (ht : x^4 = t) :
    (∃ A B : ℝ,
      (∃ a y : ℝ, y < 0 ∧ biotModeDisplacement 1 A a y +
        biotModeDisplacement (x ^ 2) B a y ≠ 0) ∧ BiotFreeSurface x A B) ↔
      biotCubic (biotZeta t) = 0 := by
  rw [biot_halfSpace_twoMode_iff x hx hc, ← ht, biot_cubic_plane hx hc]

theorem biot_zeta_injective {t u : ℝ} (ht : 0 < t) (hu : 0 < u)
    (h : biotZeta t = biotZeta u) : t = u := by
  rw [← biot_decay_ratio ht, h, biot_decay_ratio hu]

/-- Equations (4.13)–(4.14). The transverse stretch is free, hence the cube
of the axial stretch replaces the fourth power from plane strain. -/
theorem biot_uniaxial_critical :
    ∃! u : ℝ, (0 < u ∧ u < 1) ∧ biotCubic (biotZeta (u^3)) = 0 := by
  obtain ⟨x, ⟨⟨hx,hc⟩,he⟩, _⟩ := biot_existsUnique_compressed_root
  have ht : 0 < x^4 := by positivity
  have h₁ : x^4 < 1 := pow_lt_one₀ hx.le hc (by decide)
  obtain ⟨u, hu, hux⟩ := intermediate_value_Icc (show (0:ℝ) ≤ 1 by norm_num)
    (show Continuous (fun v : ℝ => v^3) by fun_prop).continuousOn
    (show x^4 ∈ Set.Icc ((0:ℝ)^3) ((1:ℝ)^3) by simpa using And.intro ht.le h₁.le)
  change u^3 = x^4 at hux
  have hp : 0 < u := by
    by_contra! h
    rw [le_antisymm h hu.1] at hux
    norm_num at hux
    linarith
  have hq : u < 1 := by
    by_contra! h
    rw [le_antisymm hu.2 h] at hux
    norm_num at hux
    linarith
  have hr := (biot_cubic_plane hx hc).mpr he
  rw [← hux] at hr
  refine ⟨u, ⟨⟨hp,hq⟩,hr⟩, ?_⟩
  rintro v ⟨⟨hv,hl⟩,hd⟩
  have eq := biot_unique_load.unique
    ⟨biot_zeta_pos (t := v^3) (by positivity) (pow_lt_one₀ hv.le hl (by decide)), hd⟩
    ⟨biot_zeta_pos (t := u^3) (by positivity) (pow_lt_one₀ hp.le hq (by decide)), hr⟩
  have h := biot_zeta_injective (by positivity) (by positivity) eq
  rcases lt_trichotomy v u with hlt | heq | hgt
  · exact (ne_of_lt (pow_lt_pow_left₀ hlt hv.le (by decide : (3:ℕ) ≠ 0)) h).elim
  · exact heq
  · exact (ne_of_lt (pow_lt_pow_left₀ hgt hp.le (by decide : (3:ℕ) ≠ 0)) h.symm).elim


theorem biot_uniaxial_bounds {u : ℝ} (hp : 0 < u) (hc : u < 1)
    (he : biotCubic (biotZeta (u^3)) = 0) :
    44374/100000 < u ∧ u < 44375/100000 := by
  obtain ⟨ha,hb⟩ := biot_load_bounds
    (biot_zeta_pos (by positivity) (pow_lt_one₀ hp.le hc (by decide))) he
  unfold biotZeta at ha hb
  have hd : 0 < 1 + u^3 := by positivity
  rw [lt_div_iff₀ hd] at ha
  rw [div_lt_iff₀ hd] at hb
  constructor
  · by_contra! h
    have := pow_le_pow_left₀ hp.le h 3
    linarith
  · by_contra! h
    have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 44375/100000) h 3
    linarith

/-- Load per undeformed shear modulus in (4.4) for plane strain. -/
theorem biot_plane_pressure_bounds {x : ℝ} (hp : 0 < x) (hc : x < 1)
    (he : x^4 - 2*x + 1 = 0) :
    30873/10000 < 1/x^2 - x^2 ∧ 1/x^2 - x^2 < 30875/10000 := by
  obtain ⟨ha,hb⟩ := biot_compressed_root_decimal_bounds x hp hc he
  have hl := pow_lt_pow_left₀ ha (by norm_num) (by decide : (2:ℕ) ≠ 0)
  have hu := pow_lt_pow_left₀ hb hp.le (by decide : (2:ℕ) ≠ 0)
  have hi := one_div_lt_one_div_of_lt (by positivity) hu
  have hj := one_div_lt_one_div_of_lt (by norm_num) hl
  constructor <;> linarith

/-- Load per undeformed shear modulus in (4.15) for uniaxial compression. -/
theorem biot_uniaxial_pressure_bounds {u : ℝ} (hp : 0 < u) (hc : u < 1)
    (he : biotCubic (biotZeta (u^3)) = 0) :
    20566/10000 < 1/u - u^2 ∧ 1/u - u^2 < 20567/10000 := by
  obtain ⟨ha,hb⟩ := biot_uniaxial_bounds hp hc he
  have hl := pow_lt_pow_left₀ ha (by norm_num) (by decide : (2:ℕ) ≠ 0)
  have hu := pow_lt_pow_left₀ hb hp.le (by decide : (2:ℕ) ≠ 0)
  have hi := one_div_lt_one_div_of_lt hp hb
  have hj := one_div_lt_one_div_of_lt (by norm_num) ha
  constructor <;> linarith

end LeanSolid.ContinuumMechanics.Hyperelasticity
