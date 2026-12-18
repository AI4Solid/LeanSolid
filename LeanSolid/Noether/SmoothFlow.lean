module

public import LeanSolid.Noether.PathSpace
public import LeanSolid.Noether.PointFlow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FunProp

/-! Joint smoothness of the autonomous flow by the inverse function
theorem on a fixed Banach space of continuous paths. -/

@[expose] public section
noncomputable section
open Set Filter Metric
open scoped ContDiff Topology
namespace LeanSolid.Noether

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The implicit equation w = y + t A(w) is regular at t = 0,
regardless of the size of the derivative of A. -/
theorem smooth_fixed_curve {A : E → E} (ha : ContDiff ℝ ∞ A) (z : E) :
    ∃ w : ℝ × E → E, ContDiffAt ℝ ∞ w (0,z) ∧
      ∀ᶠ p in 𝓝 ((0:ℝ),z), w p = p.2 + p.1 • A (w p) := by
  let G := fun p : ℝ × E => (p.1,p.2 - p.1 • A p.2)
  have hg : ContDiffAt ℝ ∞ G (0,z) := by unfold G; fun_prop
  let e := (ContinuousLinearEquiv.refl ℝ ℝ).skewProd (ContinuousLinearEquiv.refl ℝ E)
    (ContinuousLinearMap.toSpanSingleton ℝ (-A z))
  have hd : HasFDerivAt G (e : ℝ × E →L[ℝ] ℝ × E) (0,z) := by
    have h1 := (ContinuousLinearMap.fst ℝ ℝ E).hasFDerivAt (x := ((0:ℝ),z))
    have h2 := (ContinuousLinearMap.snd ℝ ℝ E).hasFDerivAt (x := ((0:ℝ),z))
    have h := h1.prodMk (h2.sub (h1.smul
      (((ha.differentiable (by simp) z).hasFDerivAt).comp (0,z) h2)))
    convert h using 1
    · rfl
    apply ContinuousLinearMap.ext
    intro p
    apply Prod.ext
    · rfl
    change p.2 + p.1 • (-A z) = _
    simp [sub_eq_add_neg]
  let H := hg.localInverse hd (by simp)
  have hb : G (0,z) = (0,z) := by simp [G]
  have hs : ContDiffAt ℝ ∞ H (0,z) := by
    have h := hg.to_localInverse hd (by simp)
    rwa [hb] at h
  refine ⟨fun p => (H p).2,hs.snd,?_⟩
  have hr := (hg.hasStrictFDerivAt hd (by simp)).eventually_right_inverse
  change ∀ᶠ p in 𝓝 (G (0,z)), G (H p) = p at hr
  rw [hb] at hr
  filter_upwards [hr] with p hp
  have h1 : (H p).1 = p.1 := (congrArg Prod.fst hp : (G (H p)).1 = p.1)
  have h2 : (H p).2 - (H p).1 • A (H p).2 = p.2 := congrArg Prod.snd hp
  rw [h1] at h2
  exact sub_eq_iff_eq_add.mp h2

/-- Fixed rescaled time interval with 0 and 1 in its interior. -/
abbrev FlowTime := Icc (-2:ℝ) 2

/-- Extend a path constantly outside the integration interval. -/
def clampPath (v : C(FlowTime,E)) (s : ℝ) := v (projIcc (-2) 2 (by norm_num) s)

omit [CompleteSpace E] [NormedSpace ℝ E] in
theorem clampPath_continuous (v : C(FlowTime,E)) : Continuous (clampPath v) :=
  v.continuous.comp continuous_projIcc

/-- Indefinite integration based at zero on a fixed compact interval. -/
def pathPrimitive : C(FlowTime,E) →L[ℝ] C(FlowTime,E) := by
  let L : C(FlowTime,E) →ₗ[ℝ] C(FlowTime,E) := {
    toFun := fun v => ⟨fun s => ∫ t in (0:ℝ)..s.val, clampPath v t,
      (continuous_iff_continuousAt.mpr (fun x =>
        ((clampPath_continuous v).integral_hasStrictDerivAt 0 x).hasDerivAt.continuousAt)).comp continuous_subtype_val⟩
    map_add' := by
      intro v w
      ext s
      exact intervalIntegral.integral_add
        ((clampPath_continuous v).intervalIntegrable 0 s.val)
        ((clampPath_continuous w).intervalIntegrable 0 s.val)
    map_smul' := by
      intro c v
      ext s
      exact intervalIntegral.integral_smul c (clampPath v) }
  refine LinearMap.mkContinuous (E := C(FlowTime,E)) (F := C(FlowTime,E))
    (𝕜 := ℝ) L 2 ?_
  intro v
  apply (ContinuousMap.norm_le (L v) (mul_nonneg (by norm_num : (0:ℝ) ≤ 2)
    (norm_nonneg v))).mpr
  intro s
  have hb : |s.val - 0| ≤ 2 := by rw [sub_zero,abs_le]; exact s.property
  exact (intervalIntegral.norm_integral_le_of_norm_le_const
    (f := clampPath v) (a := 0) (b := s.val)
    (fun _ _ => v.norm_coe_le_norm _)).trans
    ((mul_le_mul_of_nonneg_left hb (norm_nonneg v)).trans_eq (mul_comm _ _))

/-- The rescaled trajectory is jointly smooth in duration and initial
state as an element of the path space. -/
theorem smooth_rescaled_path {X : E → E} (hx : ContDiff ℝ ∞ X) (z : E) :
    ∃ w : ℝ × E → C(FlowTime,E), ContDiffAt ℝ ∞ w (0,z) ∧
      ∀ᶠ p in 𝓝 ((0:ℝ),z), clampPath (w p) 0 = p.2 ∧
        ∀ s ∈ Ioo (-2:ℝ) 2, HasDerivAt (clampPath (w p))
          (p.1 • X (clampPath (w p) s)) s := by
  let f : C(E,E) := ⟨X,hx.continuous⟩
  let A := fun u : C(FlowTime,E) => pathPrimitive (f.comp u)
  have ha : ContDiff ℝ ∞ A := pathPrimitive.contDiff.comp (smooth_path_substitution f hx)
  let B := ContinuousLinearMap.const (R := ℝ) (M := E) FlowTime
  obtain ⟨H,hh,he⟩ := smooth_fixed_curve ha (B z)
  let J := fun p : ℝ × E => (p.1,B p.2)
  have hj : ContDiff ℝ ∞ J := contDiff_fst.prodMk (B.contDiff.comp contDiff_snd)
  refine ⟨H ∘ J,hh.comp (f := J) ((0:ℝ),z) hj.contDiffAt,?_⟩
  filter_upwards [hj.continuous.continuousAt (x := ((0:ℝ),z)) he] with p hp
  let w := H (J p)
  let v := clampPath (f.comp w)
  have hv : Continuous v := clampPath_continuous _
  have eq (s : ℝ) (hs : s ∈ FlowTime) :
      clampPath w s = p.2 + p.1 • ∫ t in (0:ℝ)..s, v t := by
    unfold clampPath
    rw [projIcc_of_mem _ hs]
    exact congrArg (fun u : C(FlowTime,E) => u ⟨s,hs⟩) hp
  constructor
  · simpa using eq 0 (by constructor <;> norm_num)
  intro s hs
  have hd := ((hv.integral_hasStrictDerivAt 0 s).hasDerivAt.const_smul p.1).const_add p.2
  exact hd.congr_of_eventuallyEq ((show ∀ᶠ t in 𝓝 s, t ∈ Ioo (-2:ℝ) 2 from isOpen_Ioo.mem_nhds hs).mono
    (fun t ht => eq t (Ioo_subset_Icc_self ht)))


/-- A C∞ autonomous vector field has a local flow jointly smooth in
time and the initial point. The composition rule and inverse are equalities
of actual trajectories on the indicated common time interval. -/
theorem exists_smooth_point_flow {X : E → E} (hx : ContDiff ℝ ∞ X) (z : E) :
    ∃ (F : E → ℝ → E) (r ε : ℝ), 0 < r ∧ 0 < ε ∧
      ContDiffAt ℝ ∞ (fun p : ℝ × E => F p.2 p.1) (0,z) ∧
      ∀ y ∈ closedBall z r, F y 0 = y ∧
        (∀ t ∈ Ioo (-ε) ε, HasDerivAt (F y) (X (F y t)) t) ∧
        ∀ t ∈ Ioo (-ε) ε, F y t ∈ closedBall z r →
          F (F y t) (-t) = y ∧ ∀ s ∈ Ioo (-ε) ε, F (F y t) s = F y (t+s) := by
  obtain ⟨F,r,ε,hr,he,h⟩ := exists_point_flow (hx.of_le (by simp)) z
  obtain ⟨w,hw,hw'⟩ := smooth_rescaled_path hx z
  refine ⟨F,r,ε,hr,he,?_,h⟩
  let j : FlowTime := ⟨1,by constructor <;> norm_num⟩
  have hs : ContDiffAt ℝ ∞ (fun p => w p j) ((0:ℝ),z) :=
    (ContinuousMap.evalCLM ℝ (M := E) j).contDiff.contDiffAt.comp _ hw
  apply hs.congr_of_eventuallyEq
  have ht : ∀ᶠ p : ℝ × E in 𝓝 (0,z), |p.1| < ε / 2 :=
    (continuous_fst.abs.continuousAt (x := ((0:ℝ),z)))
      (gt_mem_nhds (by simp; linarith : |((0:ℝ),z).1| < ε/2))
  have hy : ∀ᶠ p : ℝ × E in 𝓝 (0,z), p.2 ∈ closedBall z r :=
    continuous_snd.continuousAt (closedBall_mem_nhds z hr)
  filter_upwards [hw',ht,hy] with p hp htt hyy
  let Y := fun y => p.1 • X y
  have hY : ContDiff ℝ 1 Y := (contDiff_const (c := p.1)).smul (hx.of_le (by simp))
  have hd (s : ℝ) (hs' : s ∈ Icc (-3/2:ℝ) (3/2)) :
      HasDerivAt (fun u => F p.2 (p.1*u)) (Y (F p.2 (p.1*s))) s := by
    have hb : p.1*s ∈ Ioo (-ε) ε := by
      rw [mem_Ioo,← abs_lt,abs_mul]
      have hl : |s| ≤ 3/2 := abs_le.mpr ⟨by linarith [hs'.1],hs'.2⟩
      have hm := mul_le_mul_of_nonneg_left hl (abs_nonneg p.1)
      linarith
    have hr' := (h p.2 hyy).2.1 _ hb
    have ha : HasDerivAt (fun u => p.1*u) p.1 s := by
      simpa using (hasDerivAt_id' s).const_mul p.1
    exact hr'.scomp s ha
  have hh := local_trajectory_unique hY (a := -3/2) (b := 3/2)
    (by constructor <;> norm_num) hd (g := clampPath (w p))
    (fun t ht' => hp.2 t ⟨by linarith [ht'.1],by linarith [ht'.2]⟩)
    (by simp [(h _ hyy).1,hp.1])
  have hv := hh (show (1:ℝ) ∈ Ioo (-3/2:ℝ) (3/2) by constructor <;> norm_num)
  simp only [mul_one] at hv
  exact hv.trans (congrArg (w p) (projIcc_of_mem _ j.property))
end LeanSolid.Noether
