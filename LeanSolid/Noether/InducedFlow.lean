module

public import LeanSolid.Noether.Induced
public import LeanSolid.Noether.SmoothFlow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Tactic.FunProp

/-! Integrating induced fields under time-dependent coordinate changes. -/

@[expose] public section
noncomputable section
open Set Filter Metric
open scoped ContDiff Topology
namespace LeanSolid.Noether

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}

/-- Spatial point, coordinate velocity and its derivatives up to order n.
The dependent product retains the arity of every derivative. -/
abbrev ParameterJet (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ) :=
  E × E × ((i : Fin (n+1)) → ContinuousMultilinearMap ℝ (fun _ : Fin i.val => E) E)

/-- Regular slices of the induced transformation of §4. The Eulerian
velocity p and the local inverse k are allowed to vary with time. -/
structure InducedSlices (g : E → E) (y : E) (I : Set ℝ) where
  p : ℝ → E → E
  k : ℝ → E → E
  smooth : ContDiffAt ℝ ∞ g y
  velocity : ∀ t ∈ I, ContDiffAt ℝ ∞ (p t) (inducedBase g t y)
  pullback : ∀ t ∈ I, p t ∘ inducedBase g t =ᶠ[𝓝 y] g
  regular : ∀ t ∈ I, ContDiffAt ℝ ∞ (k t) (inducedBase g t y)
  initial : ∀ t ∈ I, k t (inducedBase g t y) = y
  inverse : ∀ t ∈ I, inducedBase g t ∘ k t =ᶠ[𝓝 (inducedBase g t y)] id

variable {g h : E → E} {y : E} {I : Set ℝ}

/-- Input to the induced state ODE at the original material point. -/
def InducedSlices.data (s : InducedSlices g y I) (n : ℕ) (t : ℝ) : ParameterJet E n :=
  parameterData n (s.p t) (inducedBase g t y)

/-- Local smooth solutions for the time-dependent state dynamics.
The vector field may be nonlinear in the state. -/
theorem smooth_control_solution [CompleteSpace V] {P : Type*} (p : ℝ → P)
    (X : P → V → V) (hx : ContDiff ℝ ∞ (fun w : ℝ × V => X (p w.1) w.2)) (z : V) :
    ∃ U : ℝ × V → V, ContDiffAt ℝ ∞ U (0,z) ∧
      ∀ᶠ w in 𝓝 ((0:ℝ),z), U (0,w.2) = w.2 ∧
        HasDerivAt (fun t => U (t,w.2)) (X (p w.1) (U w)) w.1 := by
  let Y := fun w : ℝ × V => ((1:ℝ),X (p w.1) w.2)
  have hy : ContDiff ℝ ∞ Y := contDiff_const.prodMk hx
  obtain ⟨F,r,ε,hr,he,hs,hf⟩ := exists_smooth_point_flow hy (0,z)
  let J := fun w : ℝ × V => (w.1,((0:ℝ),w.2))
  let U := fun w : ℝ × V => (F (0,w.2) w.1).2
  have hu : ContDiffAt ℝ ∞ U (0,z) :=
    (hs.comp (f := J) ((0:ℝ),z) (contDiffAt_fst.prodMk
      (contDiffAt_const.prodMk contDiffAt_snd))).snd
  refine ⟨U,hu,?_⟩
  have h0 : (0:ℝ) ∈ Ioo (-ε) ε := ⟨neg_lt_zero.mpr he,he⟩
  have hn : ∀ᶠ w : ℝ × V in 𝓝 (0,z), ((0:ℝ),w.2) ∈ closedBall (0,z) r :=
    (continuous_const.prodMk continuous_snd).continuousAt (closedBall_mem_nhds _ hr)
  have ht : ∀ᶠ w : ℝ × V in 𝓝 (0,z), w.1 ∈ Ioo (-ε) ε :=
    continuous_fst.continuousAt (isOpen_Ioo.mem_nhds h0)
  filter_upwards [hn,ht] with w hb hm
  obtain ⟨hbase,hd,_⟩ := hf _ hb
  let q := fun s => (F (0,w.2) s).1 - s
  have hq (s : ℝ) (h : s ∈ Ioo (-ε) ε) : HasDerivAt q 0 s := by
    have ha : HasDerivAt (fun t => (F (0,w.2) t).1) 1 s :=
      (ContinuousLinearMap.fst ℝ ℝ V).hasFDerivAt.comp_hasDerivAt s (hd s h)
    exact (ha.sub (hasDerivAt_id' s)).congr_deriv (sub_self _)
  have hh : q w.1 = q 0 := isOpen_Ioo.is_const_of_fderiv_eq_zero isPreconnected_Ioo
    (fun t h => (hq t h).differentiableAt.differentiableWithinAt)
    (fun t h => by simp [← toSpanSingleton_deriv,(hq t h).deriv]) hm h0
  have hc : (F (0,w.2) w.1).1 = w.1 :=
    sub_eq_zero.mp (by simpa [q,hbase] using hh)
  refine ⟨by simp [U,hbase],?_⟩
  have hd' := (ContinuousLinearMap.snd ℝ ℝ V).hasFDerivAt.comp_hasDerivAt w.1 (hd w.1 hm)
  change HasDerivAt (fun t => U (t,w.2)) (X (p (F (0,w.2) w.1).1) (U w)) w.1 at hd'
  rwa [hc] at hd'

/-- The induced finite transformation cannot see parameter derivatives
above order n. This follows from the chain rule for the coordinate
inverse and uniqueness of the induced nonautonomous ODE. -/
theorem induced_order_bound {a b : ℝ} (hz : (0:ℝ) ∈ Ioo a b)
    (s : InducedSlices g y (Icc a b)) (r : InducedSlices h y (Icc a b))
    (X : ParameterJet E n → V → V) (he : SameJet n g h y)
    (hx : ContDiff ℝ 1 (fun w : ℝ × V => X (s.data n w.1) w.2))
    {u v : ℝ → V} (hu : ∀ t ∈ Icc a b, HasDerivAt u (X (s.data n t) (u t)) t)
    (hv : ∀ t ∈ Icc a b, HasDerivAt v (X (r.data n t) (v t)) t)
    (h0 : u 0 = v 0) : EqOn u v (Ioo a b) := by
  have hc : EqOn (s.data n) (r.data n) (Icc a b) := fun t ht =>
    induced_control_eq he s.smooth r.smooth _ s.velocity r.velocity s.pullback r.pullback
      s.regular s.initial s.inverse t ht
  exact induced_fiber_unique X hz hx hc hu hv h0

/-- If a highest-order direction changes the initial velocity for equal
lower jets, no representation by lower jets works throughout a time germ. -/
theorem induced_order_sharp (s : InducedSlices g y I) (r : InducedSlices h y I)
    (X : ParameterJet E (n+1) → V → V) {u v : ℝ → V}
    (hu : HasDerivAt u (X (s.data (n+1) 0) (u 0)) 0)
    (hv : HasDerivAt v (X (r.data (n+1) 0) (v 0)) 0)
    (h0 : u 0 = v 0) (he : SameJet n g h y)
    (hn : X (s.data (n+1) 0) (u 0) ≠ X (r.data (n+1) 0) (u 0)) :
    ¬ ∃ B : ℝ → ParameterJet E n → V → V,
      ∀ᶠ t in 𝓝 (0:ℝ), u t = B t (parameterData n g y) (u 0) ∧
        v t = B t (parameterData n h y) (v 0) := by
  rintro ⟨B,hb⟩
  have hh : u =ᶠ[𝓝 0] v := by
    filter_upwards [hb] with t ht
    rw [ht.1,ht.2,he.data,h0]
  apply hn
  exact hu.unique ((hv.congr_of_eventuallyEq hh).congr_deriv (by rw [h0]))

/-- Every smooth displacement supplies regular slices near the identity.
The derivative of the straight displacement is I + t Dg at y and hence
invertible on a common time interval around zero for this y. -/
theorem exists_induced_slices [CompleteSpace E] (hg : ContDiff ℝ ∞ g) (y : E) :
    ∃ ε : ℝ, 0 < ε ∧ Nonempty (InducedSlices g y (Icc (-ε) ε)) := by
  let D := fun t : ℝ => ContinuousLinearMap.id ℝ E + t • fderiv ℝ g y
  have hd : Continuous D := by unfold D; fun_prop
  have h0 : (D 0).IsInvertible := by
    simp only [D,zero_smul,add_zero]
    exact ⟨ContinuousLinearEquiv.refl ℝ E,rfl⟩
  obtain ⟨δ,hδ,hi⟩ := Metric.eventually_nhds_iff_ball.mp
    ((hd.tendsto 0).eventually h0.eventually_nhds)
  let I := Icc (-(δ/2)) (δ/2)
  have hs (t : ℝ) (ht : t ∈ I) :
      ∃ k : E → E, ContDiffAt ℝ ∞ k (inducedBase g t y) ∧ k (inducedBase g t y) = y ∧
        (k ∘ inducedBase g t =ᶠ[𝓝 y] id) ∧
          inducedBase g t ∘ k =ᶠ[𝓝 (inducedBase g t y)] id := by
    obtain ⟨e,he⟩ := hi t (by
      rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_lt]
      change t ∈ Icc (-(δ/2)) (δ/2) at ht
      constructor <;> linarith [ht.1,ht.2])
    have hc : ContDiffAt ℝ ∞ (inducedBase g t) y :=
      contDiffAt_id.add ((contDiffAt_const (c := t)).smul hg.contDiffAt)
    have hf : HasFDerivAt (inducedBase g t) (e : E →L[ℝ] E) y := by
      have hj : HasFDerivAt (inducedBase g t) (D t) y :=
        (hasFDerivAt_id y).add (((hg.differentiable (by simp) y).hasFDerivAt).const_smul t)
      rw [← he] at hj
      exact hj
    exact ⟨hc.localInverse hf (by simp),hc.to_localInverse hf (by simp),
      hc.localInverse_apply_image hf (by simp),
      (hc.hasStrictFDerivAt hf (by simp)).eventually_left_inverse,
      (hc.hasStrictFDerivAt hf (by simp)).eventually_right_inverse⟩
  choose! k hk hky hl hr using hs
  exact ⟨δ/2,by linarith,⟨⟨fun t => g ∘ k t,k,hg.contDiffAt,
    fun t ht => hg.contDiffAt.comp _ (hk t ht),
    fun t ht => (hl t ht).mono fun _ h => congrArg g h,hk,hky,hr⟩⟩⟩
end LeanSolid.Noether
