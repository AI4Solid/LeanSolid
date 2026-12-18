module

public import LeanSolid.Noether.Converse
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FunProp

/-! Integration of the moving-coordinate infinitesimal criterion. -/

@[expose] public section
noncomputable section
open LeanSolid.Math MeasureTheory Set Filter
open scoped ContDiff Topology
namespace LeanSolid.Noether

variable {d : ℕ}

/-- Cartesian volume Jacobian of a coordinate path. -/
def pathJac (χ : ℝ × Vector d → Vector d) (t : ℝ) (x : Vector d) :=
  (fderiv ℝ (fun y => χ (t,y)) x).det

/-- Eulerian velocity of an incremental coordinate map at the identity. -/
def stepVelocity (H : ℝ × Vector d → Vector d) (x : Vector d) :=
  fderiv ℝ H (0,x) (1,0)

theorem step_density_derivative {H : ℝ × Vector d → Vector d}
    (hh : ContDiff ℝ ∞ H) (hz : ∀ x, H (0,x) = x)
    {W : ℝ × Vector d → ℝ} (hw : ContDiff ℝ 1 W) (x : Vector d) :
    HasDerivAt (fun s => pathJac H s x * W (s,H (s,x)))
      (fderiv ℝ W (0,x) (1,0) +
       coordinateDivergence (fun y => W (0,y) • stepVelocity H y) x) 0 := by
  have hv (y : Vector d) : HasDerivAt (fun t => H (t,y)) (stepVelocity H y) 0 :=
    (hh.differentiable (by simp) (0,y)).hasFDerivAt.comp_hasDerivAt 0
      ((hasDerivAt_id (0:ℝ)).prodMk (hasDerivAt_const 0 y))
  have hs : ContDiff ℝ ∞ (stepVelocity H) :=
    ((hh.fderiv_right (by simp)).comp (f := fun y => ((0:ℝ),y))
      (contDiff_const.prodMk contDiff_id)).clm_apply contDiff_const
  refine hasDerivAt_pulledBackDensity W (fun s y => H (s,y)) (pathJac H)
    (stepVelocity H) x (hz x) (hv x) ?_ ?_ (hw.differentiable (by simp) _)
    ((hw.comp (f := fun y => ((0:ℝ),y))
      (contDiff_const.prodMk contDiff_id)).differentiable (by simp))
    (fun j => (contDiff_pi.mp hs j).differentiable (by simp))
  · unfold pathJac
    rw [show (fun y => H (0,y)) = id from funext hz,fderiv_id]
    exact LinearMap.det_id
  · have he : (fun y i => deriv (fun s => H (s,y) i) 0) = stepVelocity H := by
      funext y i
      exact (hasDerivAt_pi.mp (hv y) i).deriv
    have h := hasDerivAt_coordinateFamily_jacobian H x hz hh
    rw [he] at h
    exact h


theorem jacobian_increment {χ H : ℝ × Vector d → Vector d}
    (hc : ContDiff ℝ ∞ χ) (hh : ContDiff ℝ ∞ H) (t s : ℝ)
    (he : ∀ y, χ (t+s,y) = H (s,χ (t,y))) (x : Vector d) :
    pathJac χ (t+s) x = pathJac H s (χ (t,x)) * pathJac χ t x := by
  have ha : Differentiable ℝ (fun y => χ (t,y)) :=
    (hc.comp (f := fun y => (t,y)) (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
  have hb : Differentiable ℝ (fun y => H (s,y)) :=
    (hh.comp (f := fun y => (s,y)) (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
  unfold pathJac
  rw [show (fun y => χ (t+s,y)) = (fun y => H (s,y)) ∘ (fun y => χ (t,y))
    from funext he, fderiv_comp x (hb _) (ha _)]
  exact LinearMap.det_comp _ _

/-- Vanishing infinitesimal variation at a moving time implies zero
derivative of the original pullback at that time. -/
theorem transport_step {χ H : ℝ × Vector d → Vector d}
    (hc : ContDiff ℝ ∞ χ) (hh : ContDiff ℝ ∞ H) (hz : ∀ x, H (0,x) = x)
    {W : ℝ × Vector d → ℝ} (hw : ContDiff ℝ 1 W) (t : ℝ)
    (he : ∀ᶠ s in 𝓝 (0:ℝ), ∀ y, χ (t+s,y) = H (s,χ (t,y)))
    (hi : ∀ y, fderiv ℝ (fun p : ℝ × Vector d => W (t+p.1,p.2)) (0,y) (1,0) +
      coordinateDivergence (fun z => W (t,z) • stepVelocity H z) y = 0)
    (x : Vector d) :
    HasDerivAt (fun s => pathJac χ s x * W (s,χ (s,x))) 0 t := by
  let V := fun p : ℝ × Vector d => W (t+p.1,p.2)
  have hv : ContDiff ℝ 1 V := by unfold V; fun_prop
  have hd := step_density_derivative hh hz hv (χ (t,x))
  have hzero : fderiv ℝ V (0,χ (t,x)) (1,0) +
      coordinateDivergence (fun z => V (0,z) • stepVelocity H z) (χ (t,x)) = 0 := by
    simpa only [V,add_zero] using hi (χ (t,x))
  rw [hzero] at hd
  have hs := (hd.mul_const (pathJac χ t x)).comp_of_eq t
    (show HasDerivAt (fun s => s-t) 1 t from (hasDerivAt_id' t).sub_const t) (sub_self t).symm
  simp only [zero_mul] at hs
  apply hs.congr_of_eventuallyEq
  have hnear : ∀ᶠ s in 𝓝 t, ∀ y, χ (t+(s-t),y) = H (s-t,χ (t,y)) :=
    (show Tendsto (fun s => s-t) (𝓝 t) (𝓝 0) by
      simpa using (continuousAt_id (x := t)).sub_const t).eventually he
  filter_upwards [hnear] with s h
  have hj := jacobian_increment hc hh t (s-t) h x
  simp only [add_sub_cancel] at hj h
  simp only [Function.comp_apply,V,add_sub_cancel,hj,h x]
  ring


/-- Exact finite action invariance on a transported compact region. Only
the final slice must be injective and orientation preserving there. -/
theorem transport_action {χ : ℝ × Vector d → Vector d}
    (hc : ContDiff ℝ ∞ χ) (hz : ∀ x, χ (0,x) = x)
    {W : ℝ × Vector d → ℝ} (hw : ContDiff ℝ 1 W)
    {I : Set ℝ} (ho : IsOpen I) (hi : IsPreconnected I) (h0 : 0 ∈ I)
    (h : ∀ t ∈ I, ∃ H : ℝ × Vector d → Vector d, ContDiff ℝ ∞ H ∧
      (∀ x, H (0,x) = x) ∧
      (∀ᶠ s in 𝓝 (0:ℝ), ∀ y, χ (t+s,y) = H (s,χ (t,y))) ∧
      ∀ y, fderiv ℝ (fun p : ℝ × Vector d => W (t+p.1,p.2)) (0,y) (1,0) +
        coordinateDivergence (fun z => W (t,z) • stepVelocity H z) y = 0)
    {T : ℝ} (ht : T ∈ I) {K : Set (Vector d)} (hk : IsCompact K)
    (hinj : InjOn (fun x => χ (T,x)) K) (hp : ∀ x ∈ K, 0 < pathJac χ T x) :
    (∫ y in (fun x => χ (T,x)) '' K, W (T,y)) = ∫ x in K, W (0,x) := by
  have hd : Differentiable ℝ (fun x => χ (T,x)) :=
    (hc.comp (f := fun y => (T,y)) (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hk.measurableSet
    (fun x _ => (hd x).hasFDerivAt.hasFDerivWithinAt) hinj]
  apply setIntegral_congr_fun hk.measurableSet
  intro x hx
  let F (s : ℝ) := pathJac χ s x * W (s,χ (s,x))
  have hr (t : ℝ) (hm : t ∈ I) : HasDerivAt F 0 t := by
    obtain ⟨H,hh,hz',he,he'⟩ := h t hm
    exact transport_step hc hh hz' hw t he he' x
  have he : F T = F 0 := ho.is_const_of_fderiv_eq_zero hi
    (fun t hm => (hr t hm).differentiableAt.differentiableWithinAt)
    (fun t hm => by simp [← toSpanSingleton_deriv,(hr t hm).deriv]) ht h0
  have hj : pathJac χ 0 x = 1 := by
    unfold pathJac
    rw [show (fun y => χ (0,y)) = id from funext hz,fderiv_id]
    exact LinearMap.det_id
  change |pathJac χ T x| • W (T,χ (T,x)) = W (0,x)
  rw [abs_of_pos (hp x hx),smul_eq_mul]
  simpa only [F,hj,hz,one_mul] using he

variable {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Density per current coordinate volume evaluated on a time-dependent
field at a fixed spatial point, with slots indexed by component and
ordered derivative directions. -/
def pathDensity (L : Vector d × (ι → ℝ) → ℝ) (o : ι → Fin m)
    (r : ι → List (Fin d)) (U : ℝ × Vector d → Vector m) (p : ℝ × Vector d) :=
  L (p.2,fieldSlots o r (fun y => U (p.1,y)) p.2)

/-- Fixed-coordinate rate along the given field path. -/
def pathRate (U : ℝ × Vector d → Vector m) (t : ℝ) (x : Vector d) :=
  fderiv ℝ U (t,x) (1,0)

/-- The off-shell current identity suffices along each intermediate
graph. No invariance of a density or integral is required as input. -/
theorem moving_converse {L : Vector d × (ι → ℝ) → ℝ} (o : ι → Fin m)
    (r : ι → List (Fin d)) (hL : ContDiff ℝ ∞ L)
    {U : ℝ × Vector d → Vector m} (hu : ContDiff ℝ ∞ U)
    {χ : ℝ × Vector d → Vector d} (hc : ContDiff ℝ ∞ χ) (hz : ∀ x, χ (0,x) = x)
    {I : Set ℝ} (ho : IsOpen I) (hi : IsPreconnected I) (h0 : 0 ∈ I)
    (h : ∀ t ∈ I, ∃ H : ℝ × Vector d → Vector d, ContDiff ℝ ∞ H ∧
      (∀ x, H (0,x) = x) ∧
      (∀ᶠ s in 𝓝 (0:ℝ), ∀ y, χ (t+s,y) = H (s,χ (t,y))) ∧
      ∀ x, (∑ a, eulerField L o r (fun y => U (t,y)) a x * pathRate U t x a) =
        -(coordinateDivergence (variationFlux L o r (fun y => U (t,y)) (pathRate U t)) x +
          coordinateDivergence (fun y => pathDensity L o r U (t,y) • stepVelocity H y) x))
    {T : ℝ} (ht : T ∈ I) {K : Set (Vector d)} (hk : IsCompact K)
    (hinj : InjOn (fun x => χ (T,x)) K) (hp : ∀ x ∈ K, 0 < pathJac χ T x) :
    (∫ y in (fun x => χ (T,x)) '' K, pathDensity L o r U (T,y)) =
      ∫ x in K, pathDensity L o r U (0,x) := by
  have hw : ContDiff ℝ 1 (pathDensity L o r U) :=
    contDiff_iff_contDiffAt.mpr fun p => contDiffAt_higherOrderDensity_family L U o r
      (hL.of_le (by simp)) p hu.contDiffAt
  refine transport_action hc hz hw ho hi h0 ?_ ht hk hinj hp
  intro t hm
  obtain ⟨H,hh,hz',he,hj⟩ := h t hm
  refine ⟨H,hh,hz',he,?_⟩
  intro x
  let w := fun y => U (t,y)
  have hs : ContDiff ℝ ∞ w := hu.comp (contDiff_const.prodMk contDiff_id)
  have hv : ContDiff ℝ ∞ (pathRate U t) :=
    ((hu.fderiv_right (by simp)).comp (f := fun y => (t,y))
      (contDiff_const.prodMk contDiff_id)).clm_apply contDiff_const
  have hv' (y : Vector d) (a : Fin m) :
      deriv (fun s => U (s,y) a) t = pathRate U t y a :=
    (hasDerivAt_pi.mp ((hu.differentiable (by simp) (t,y)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t y))) a).deriv
  have ha := hasDerivAt_higherOrderDensity_family_at L U o r t x
    hu.contDiffAt (hL.differentiable (by simp) _)
  dsimp only at ha
  simp_rw [hv'] at ha
  let V := fun p : ℝ × Vector d => pathDensity L o r U (t+p.1,p.2)
  have hV : ContDiff ℝ 1 V := by unfold V; fun_prop
  have hd := (hV.differentiable (by simp) (0,x)).hasFDerivAt.comp_hasDerivAt 0
    ((hasDerivAt_id (0:ℝ)).prodMk (hasDerivAt_const 0 x))
  have ha' : HasDerivAt (fun s => V (s,x))
      (∑ i, slotWeight L o r w i x * fieldSlots o r (pathRate U t) x i) 0 := by
    apply HasDerivAt.comp_const_add (f := fun s => pathDensity L o r U (s,x)) t 0
    rw [add_zero]
    exact ha
  rw [hd.unique ha']
  have hj' := hj x
  rw [euler_pairing] at hj'
  have hd' := sum_iteratedPartial_mul_eq_adjoint_add_divergence Finset.univ r
    (slotWeight L o r w) (fun i y => pathRate U t y (o i))
    (fun i _ => slotWeight_smooth o r hL hs i)
    (fun i _ => contDiff_pi.mp hv (o i)) x
  unfold fieldSlots
  rw [hd']
  change (∑ i, formalAdjointPartial (r i) (slotWeight L o r w i) x *
    pathRate U t x (o i)) = _ at hj'
  rw [hj']
  unfold variationFlux w
  abel
end LeanSolid.Noether
