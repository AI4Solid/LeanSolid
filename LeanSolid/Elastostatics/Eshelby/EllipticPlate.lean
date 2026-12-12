module

public import LeanSolid.Elastostatics.Eshelby.TriaxialIntegrals
public import LeanSolid.Elastostatics.Eshelby.PlateExpansion
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # First-order coefficients of a noncircular elliptical plate -/

@[expose] public section
namespace LeanSolid.Elastostatics.Eshelby
open MeasureTheory Filter
open scoped Topology

variable {ι : Type*} {l : Filter ι}

theorem tendsto_legendreF {m φ : ι → ℝ} {u v : ℝ} (hu : u < 1)
    (hm : Tendsto m l (𝓝 u)) (hφ : Tendsto φ l (𝓝 v)) :
    Tendsto (fun n => legendreF (m n) (φ n)) l (𝓝 (legendreF u v)) := by
  obtain ⟨k, hk, hk₁⟩ := exists_between hu
  let f := fun x θ => 1 / legendreRoot (min x k) θ
  have hf : Continuous (Function.uncurry f) := by
    apply Continuous.div continuous_const
    · unfold legendreRoot
      fun_prop
    · exact fun p => (legendreRoot_pos (lt_of_le_of_lt (min_le_right _ _) hk₁) p.2).ne'
  have ht : Continuous (fun p : ℝ × ℝ => legendreF (min p.1 k) p.2) :=
    intervalIntegral.continuous_parametric_primitive_of_continuous (μ := volume) hf
  have hh := (ht.tendsto (u,v)).comp (hm.prodMk_nhds hφ)
  simp only [min_eq_left hk.le] at hh
  apply hh.congr'
  filter_upwards [hm.eventually (gt_mem_nhds hk)] with n hn
  simp [min_eq_left (le_of_lt hn)]

theorem tendsto_legendreE {m φ : ι → ℝ} {u v : ℝ}
    (hm : Tendsto m l (𝓝 u)) (hφ : Tendsto φ l (𝓝 v)) :
    Tendsto (fun n => legendreE (m n) (φ n)) l (𝓝 (legendreE u v)) := by
  have hf : Continuous (Function.uncurry legendreRoot) := by
    unfold Function.uncurry legendreRoot
    fun_prop
  have ht : Continuous (fun p : ℝ × ℝ => legendreE p.1 p.2) :=
    intervalIntegral.continuous_parametric_primitive_of_continuous (μ := volume) hf
  exact (ht.tendsto (u,v)).comp (hm.prodMk_nhds hφ)

private theorem scaled_deficit {a b c d E : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hd : 0 < d) (hbc : c < b) :
    (1 - a * b * c / (b ^ 2 - c ^ 2) * (b / (a * c) - E / d)) / c =
      (a * b * (E / d) - c) / (b ^ 2 - c ^ 2) := by
  have hp : 0 < b ^ 2 - c ^ 2 := by nlinarith
  field_simp
  ring

noncomputable def plateParameter (a b : ℝ) := (a ^ 2 - b ^ 2) / a ^ 2

/-- Long-axis weight per unit polar semiaxis at zero thickness. -/
noncomputable def plateLong (a b : ℝ) :=
  b / (a ^ 2 - b ^ 2) * (legendreF ((a ^ 2 - b ^ 2) / a ^ 2) (Real.pi / 2) -
    legendreE ((a ^ 2 - b ^ 2) / a ^ 2) (Real.pi / 2))

/-- Sum of the two in-plane coefficients. -/
noncomputable def plateSum (a b : ℝ) := legendreE ((a ^ 2 - b ^ 2) / a ^ 2) (Real.pi / 2) / b

theorem tendsto_ellipticPlate_weights (e : ι → Ellipsoid) {a b : ℝ}
    (hb : 0 < b) (hba : b < a)
    (ha₀ : Tendsto (fun n => (e n).semiaxis 0) l (𝓝 a))
    (hb₀ : Tendsto (fun n => (e n).semiaxis 1) l (𝓝 b))
    (hc₀ : Tendsto (fun n => (e n).semiaxis 2) l (𝓝 0)) :
    Tendsto (fun n => axisWeight (e n) 0 / (e n).semiaxis 2) l (𝓝 (plateLong a b)) ∧
    Tendsto (fun n => (1 - axisWeight (e n) 2) / (e n).semiaxis 2) l (𝓝 (plateSum a b)) := by
  have ha := hb.trans hba
  have hab : 0 < a ^ 2 - b ^ 2 := by nlinarith
  have hd := ((ha₀.pow 2).sub (hc₀.pow 2)).sqrt
  have hm := ((ha₀.pow 2).sub (hb₀.pow 2)).div ((ha₀.pow 2).sub (hc₀.pow 2))
    (by simp [ha.ne'])
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
    Real.sqrt_sq ha.le] at hd hm
  have hlt : plateParameter a b < 1 := (div_lt_one (by positivity : 0 < a ^ 2)).mpr (by nlinarith)
  have hi : Tendsto (fun n => (e n).semiaxis 2) l (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hc₀, Eventually.of_forall fun n => (e n).semiaxis_pos 2⟩
  have hφ := (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp
    (hd.pos_mul_atTop ha hi.inv_tendsto_nhdsGT_zero)
  have hF := tendsto_legendreF hlt hm hφ
  have hE := tendsto_legendreE hm hφ
  unfold plateParameter at hF
  have h₁ := hb₀.eventually_lt ha₀ hba
  have h₂ := hc₀.eventually_lt hb₀ hb
  constructor
  · have ht := ((ha₀.mul hb₀).div ((ha₀.pow 2).sub (hb₀.pow 2)) hab.ne').mul
      ((hF.div hd ha.ne').sub (hE.div hd ha.ne'))
    rw [show a * b / (a ^ 2 - b ^ 2) * (legendreF ((a ^ 2 - b ^ 2) / a ^ 2) (Real.pi / 2) / a -
      legendreE ((a ^ 2 - b ^ 2) / a ^ 2) (Real.pi / 2) / a) = plateLong a b by
        unfold plateLong; field_simp] at ht
    apply ht.congr'
    filter_upwards [h₁, h₂] with n hn hk
    have hc := (e n).semiaxis_pos 2
    rw [(axisWeight_triaxial (e n) hn hk).1]
    simp only [Pi.div_apply, Pi.inv_apply, Function.comp_apply, div_eq_mul_inv]
    field_simp
  · have ht := (((ha₀.mul hb₀).mul (hE.div hd ha.ne')).sub hc₀).div
      ((hb₀.pow 2).sub (hc₀.pow 2)) (by simp [hb.ne'])
    rw [show (a * b * (legendreE ((a ^ 2 - b ^ 2) / a ^ 2) (Real.pi / 2) / a) - 0) /
      (b ^ 2 - 0 ^ 2) = plateSum a b by unfold plateSum; simp; field_simp] at ht
    apply ht.congr'
    filter_upwards [h₁, h₂] with n hn hk
    have hc := (e n).semiaxis_pos 2
    have hp : 0 < (e n).semiaxis 0 ^ 2 - (e n).semiaxis 2 ^ 2 := by nlinarith
    rw [(axisWeight_triaxial (e n) hn hk).2.1, scaled_deficit ((e n).semiaxis_pos 0)
      hc (Real.sqrt_pos.mpr hp) hk]
    simp only [Pi.div_apply, Pi.inv_apply, Function.comp_apply, div_eq_mul_inv]


private theorem polar_pair_limit (e : ι → Ellipsoid) (i : Fin 3) (hi : i ≠ 2)
    {a u : ℝ} (ha : 0 < a) (hx : Tendsto (fun n => (e n).semiaxis i) l (𝓝 a))
    (hc : Tendsto (fun n => (e n).semiaxis 2) l (𝓝 0))
    (hw : Tendsto (fun n => axisWeight (e n) i / (e n).semiaxis 2) l (𝓝 u))
    (hz : Tendsto (fun n => axisWeight (e n) 2) l (𝓝 1)) :
    Tendsto (fun n => axisPairWeight (e n) i 2 / (e n).semiaxis 2) l (𝓝 (u / 2)) := by
  have hr := hc.div hx ha.ne'
  rw [zero_div] at hr
  have ht := hw.mul hx
  have hv : Tendsto (fun n => axisWeight (e n) i /
      ((e n).semiaxis 2 / (e n).semiaxis i)) l (𝓝 (u * a)) := by
    apply ht.congr'
    exact Eventually.of_forall fun n => by simp only [div_div_eq_mul_div]; ring
  have hp := (tendsto_axisPairWeight_div_ratio e i 2 hi _ (fun _ => rfl) hr hv hz).div hx ha.ne'
  rw [show u * a / 2 / a = u / 2 by field_simp] at hp
  apply hp.congr'
  refine Eventually.of_forall fun n => ?_
  simp only [Pi.div_apply]
  have := (e n).semiaxis_pos i
  rw [div_div_eq_mul_div]
  field_simp

/-- First-order transverse accommodation for both principal shear directions.
The limits are per unit polar semiaxis c. -/
theorem tendsto_ellipticPlate_shear (e : ι → Ellipsoid) (lam mu : ℝ) {a b : ℝ}
    (hb : 0 < b) (hba : b < a)
    (ha₀ : Tendsto (fun n => (e n).semiaxis 0) l (𝓝 a))
    (hb₀ : Tendsto (fun n => (e n).semiaxis 1) l (𝓝 b))
    (hc₀ : Tendsto (fun n => (e n).semiaxis 2) l (𝓝 0)) :
    let C := 4 * (lam + mu) / (lam + 2 * mu)
    let X := plateLong a b
    let Y := plateSum a b - X
    Tendsto (fun n => shearAccommodation (e n) lam mu 0 2 / (e n).semiaxis 2)
      l (𝓝 (Y + C * (X / 2))) ∧
    Tendsto (fun n => shearAccommodation (e n) lam mu 1 2 / (e n).semiaxis 2)
      l (𝓝 (X + C * (Y / 2))) := by
  intro C X Y
  have ha := hb.trans hba
  obtain ⟨hx, hs⟩ := tendsto_ellipticPlate_weights e hb hba ha₀ hb₀ hc₀
  have he (n : ι) : axisWeight (e n) 1 = 1 - axisWeight (e n) 2 - axisWeight (e n) 0 := by
    have h := sum_axisWeight (e n)
    rw [Fin.sum_univ_three] at h
    linarith
  have hy : Tendsto (fun n => axisWeight (e n) 1 / (e n).semiaxis 2) l (𝓝 Y) := by
    apply (hs.sub hx).congr'
    exact Eventually.of_forall fun n => by simp only [he n]; ring
  have hz := (tendsto_axisWeight_thinPlate e (by simpa using! hc₀.div ha₀ ha.ne')
    (by simpa using! hc₀.div hb₀ hb.ne')).2.2
  have hp := polar_pair_limit e 0 (by decide) ha ha₀ hc₀ hx hz
  have hq := polar_pair_limit e 1 (by decide) hb hb₀ hc₀ hy hz
  constructor
  · apply (hy.add (hp.const_mul C)).congr'
    exact Eventually.of_forall fun n => by simp only [shearAccommodation, C, he n]; ring
  · apply (hx.add (hq.const_mul C)).congr'
    exact Eventually.of_forall fun n => by simp only [shearAccommodation, C, he n]; ring


private theorem scaled_inPlane (e : Ellipsoid) (lam mu : ℝ)
    (h : e.semiaxis 1 < e.semiaxis 0) :
    let a := e.semiaxis 0
    let b := e.semiaxis 1
    let c := e.semiaxis 2
    let X := axisWeight e 0 / c
    let S := (1 - axisWeight e 2) / c
    (1 - shearAccommodation e lam mu 0 1) / c =
      S - 4 * (lam + mu) / (lam + 2 * mu) *
        ((X - b ^ 2 * ((X - (S - X)) / (b ^ 2 - a ^ 2))) / 2) := by
  intro a b c X S
  have hs := sum_axisWeight e
  rw [Fin.sum_univ_three] at hs
  have hp := axisPairWeight_reduction e 0 1
  rw [ite_eq_right (by decide : (1 : Fin 3) ≠ 0), one_mul,
    axisIntegral₂_quotient e 0 1 h.ne'] at hp
  rw [shearAccommodation, show axisPairWeight e 0 1 = _ from (eq_div_iff (by norm_num : (2 : ℝ) ≠ 0)).mpr
    ((mul_comm _ _).trans hp)]
  rw [show axisWeight e 1 = 1 - axisWeight e 2 - axisWeight e 0 by linarith]
  unfold S X a b c
  ring


theorem tendsto_ellipticPlate_inPlane (e : ι → Ellipsoid) (lam mu : ℝ) {a b : ℝ}
    (hb : 0 < b) (hba : b < a)
    (ha₀ : Tendsto (fun n => (e n).semiaxis 0) l (𝓝 a))
    (hb₀ : Tendsto (fun n => (e n).semiaxis 1) l (𝓝 b))
    (hc₀ : Tendsto (fun n => (e n).semiaxis 2) l (𝓝 0)) :
    let X := plateLong a b
    let S := plateSum a b
    Tendsto (fun n => (1 - shearAccommodation (e n) lam mu 0 1) / (e n).semiaxis 2) l
      (𝓝 (S - 4 * (lam + mu) / (lam + 2 * mu) *
        ((X - b ^ 2 * ((X - (S - X)) / (b ^ 2 - a ^ 2))) / 2))) := by
  intro X S
  obtain ⟨hx, hs⟩ := tendsto_ellipticPlate_weights e hb hba ha₀ hb₀ hc₀
  have hq := (hx.sub (hs.sub hx)).div ((hb₀.pow 2).sub (ha₀.pow 2)) (by nlinarith)
  have hp := (hx.sub ((hb₀.pow 2).mul hq)).div_const 2
  apply (hs.sub (hp.const_mul (4 * (lam + mu) / (lam + 2 * mu)))).congr'
  filter_upwards [hb₀.eventually_lt ha₀ hba] with n hn
  exact (scaled_inPlane (e n) lam mu hn).symm


end LeanSolid.Elastostatics.Eshelby
