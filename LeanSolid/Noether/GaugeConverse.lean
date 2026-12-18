module

public import LeanSolid.Noether.Converse
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FunProp

/-! The converse from differential identities to arbitrary-function symmetries. -/

@[expose] public section
noncomputable section
open LeanSolid.Math MeasureTheory
open scoped ContDiff
namespace LeanSolid.Noether

variable {d m ρ : ℕ} {κ : Type*} [Fintype κ]
    {ds : Fin ρ → κ → List (Fin d)}
    {G : Fin ρ → Fin m → κ → Vector d → ℝ}
    {E : Fin m → Vector d → ℝ} {f g : Fin ρ → Vector d → ℝ}

/-- Boundary current induced by transferring the derivatives on all
arbitrary functions to their coefficients in the Euler pairing. -/
def gaugeFlux (ds : Fin ρ → κ → List (Fin d))
    (G : Fin ρ → Fin m → κ → Vector d → ℝ)
    (E : Fin m → Vector d → ℝ) (f : Fin ρ → Vector d → ℝ)
    (x : Vector d) (j : Fin d) :=
  ∑ p : Fin ρ × Fin m × κ, partialBoundaryCurrent (ds p.1 p.2.2)
    (fun y => E p.2.1 y * G p.1 p.2.1 p.2.2 y) (f p.1) x j

/-- Identity (14) before imposing the adjoint equations. This tracks
the boundary term under a superposition of all parameter channels. -/
theorem gauge_pairing_decomposition (hg : ∀ b a k, ContDiff ℝ ∞ (G b a k))
    (he : ∀ a, ContDiff ℝ ∞ (E a))
    (hf : ∀ b, ContDiff ℝ ∞ (f b)) (x : Vector d) :
    (∑ a, E a x * gaugeFamily ds G f a x) =
      (∑ b, gaugeAdjoint (ds b) (G b) E x * f b x) +
        coordinateDivergence (gaugeFlux ds G E f) x := by
  let A := fun p : Fin ρ × Fin m × κ => fun y => E p.2.1 y * G p.1 p.2.1 p.2.2 y
  let D := fun p : Fin ρ × Fin m × κ => ds p.1 p.2.2
  have ha := sum_iteratedPartial_mul_eq_adjoint_add_divergence Finset.univ D A
    (fun p => f p.1) (fun p _ => (he _).mul (hg _ _ _)) (fun p _ => hf _) x
  have hz : (∑ p, formalAdjointPartial (D p) (A p) x * f p.1 x) =
      ∑ b, gaugeAdjoint (ds b) (G b) E x * f b x := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro b _
    dsimp only
    rw [← Finset.sum_mul]
    rfl
  rw [hz] at ha
  refine Eq.trans ?_ ha
  simp only [gaugeFamily,gaugeRate,Finset.mul_sum,Fintype.sum_prod_type,D,A,mul_assoc]
  rw [Finset.sum_comm]

/-- Reversing (16) for a tuple of arbitrary smooth functions. Compact
support is unnecessary for this pointwise conclusion. -/
theorem gauge_converse_pairing (hg : ∀ b a k, ContDiff ℝ ∞ (G b a k))
    (he : ∀ a, ContDiff ℝ ∞ (E a)) (hf : ∀ b, ContDiff ℝ ∞ (f b))
    (x : Vector d) (h : ∀ b, gaugeAdjoint (ds b) (G b) E x = 0) :
    (∑ a, E a x * gaugeFamily ds G f a x) =
      coordinateDivergence (gaugeFlux ds G E f) x := by
  rw [gauge_pairing_decomposition hg he hf]
  simp [h]

theorem gauge_characteristic_smooth (ds : Fin ρ → κ → List (Fin d))
    (hg : ∀ b a k, ContDiff ℝ ∞ (G b a k)) (hf : ∀ b, ContDiff ℝ ∞ (f b)) :
    ContDiff ℝ ∞ (fun x a => gaugeFamily ds G f a x) :=
  contDiff_pi.mpr fun _ => ContDiff.sum fun _ _ =>
    ContDiff.sum fun _ _ => (hg _ _ _).mul (contDiff_iteratedPartial _ (hf _))

theorem iteratedPartial_add (js : List (Fin d)) {a b : Vector d → ℝ}
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) :
    iteratedPartial js (a+b) = iteratedPartial js a + iteratedPartial js b := by
  induction js with
  | nil => rfl
  | cons i js ih =>
    simp only [iteratedPartial,ih]
    exact partial_add ((contDiff_iteratedPartial js ha).differentiable (by simp))
      ((contDiff_iteratedPartial js hb).differentiable (by simp)) i

theorem gaugeFamily_add (ds : Fin ρ → κ → List (Fin d))
    (G : Fin ρ → Fin m → κ → Vector d → ℝ)
    (hf : ∀ b, ContDiff ℝ ∞ (f b)) (hg : ∀ b, ContDiff ℝ ∞ (g b)) :
    gaugeFamily ds G (f+g) = gaugeFamily ds G f + gaugeFamily ds G g := by
  funext a x
  simp only [gaugeFamily,gaugeRate,Pi.add_apply,fun b js =>
    iteratedPartial_add js (hf b) (hg b),mul_add,Finset.sum_add_distrib]

theorem gaugeFamily_zero (ds : Fin ρ → κ → List (Fin d))
    (G : Fin ρ → Fin m → κ → Vector d → ℝ) :
    gaugeFamily ds G 0 = 0 := by
  have h : ∀ b, ContDiff ℝ ∞ ((0 : Fin ρ → Vector d → ℝ) b) :=
    fun _ => contDiff_const
  simpa using (gaugeFamily_add ds G h h).symm

/-- A finite field displacement determined by the parameter jets.
Here G is independent of the field being transformed. -/
def gaugeShift (ds : Fin ρ → κ → List (Fin d))
    (G : Fin ρ → Fin m → κ → Vector d → ℝ) (f : Fin ρ → Vector d → ℝ)
    (u : Vector d → Vector m) (x : Vector d) (a : Fin m) :=
  u x a + gaugeFamily ds G f a x

theorem gaugeShift_comp (ds : Fin ρ → κ → List (Fin d))
    (G : Fin ρ → Fin m → κ → Vector d → ℝ)
    (hf : ∀ b, ContDiff ℝ ∞ (f b)) (hg : ∀ b, ContDiff ℝ ∞ (g b))
    (u : Vector d → Vector m) :
    gaugeShift ds G g (gaugeShift ds G f u) = gaugeShift ds G (f+g) u := by
  funext x a
  simp only [gaugeShift,gaugeFamily_add ds G hf hg,Pi.add_apply,add_assoc]

theorem gaugeShift_inverse (ds : Fin ρ → κ → List (Fin d))
    (G : Fin ρ → Fin m → κ → Vector d → ℝ)
    (hf : ∀ b, ContDiff ℝ ∞ (f b)) (u : Vector d → Vector m) :
    gaugeShift ds G (-f) (gaugeShift ds G f u) = u := by
  rw [gaugeShift_comp ds G hf (g := -f) (fun b => (hf b).neg),add_neg_cancel]
  funext x a
  simp [gaugeShift,gaugeFamily_zero]

theorem gaugeShift_faithful (hi : EffectiveGauge ds G)
    (hf : ∀ b, ContDiff ℝ ∞ (f b)) (hc : ∀ b, HasCompactSupport (f b))
    (hg : ∀ b, ContDiff ℝ ∞ (g b)) (hk : ∀ b, HasCompactSupport (g b))
    (u : Vector d → Vector m) (he : gaugeShift ds G f u = gaugeShift ds G g u) :
    f = g := by
  have hs : ∀ b, ContDiff ℝ ∞ ((f + -g) b) := fun b => (hf b).add (hg b).neg
  have ha := gaugeShift_comp ds G hf (g := -g) (fun b => (hg b).neg) u
  rw [he,gaugeShift_inverse ds G hg] at ha
  have hz : gaugeFamily ds G (f + -g) = 0 := by
    funext a x
    have h := congrFun (congrFun ha.symm x) a
    simpa [gaugeShift] using h
  exact sub_eq_zero.mp (by simpa only [sub_eq_add_neg] using hi _ hs (fun b => (hc b).add (hk b).neg) hz)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {L : Vector d × (ι → ℝ) → ℝ} {o : ι → Fin m} {r : ι → List (Fin d)}
    {u : Vector d → Vector m}

/-- Off-shell reconstruction for arbitrary finite lists of parameter
derivatives. The coefficient functions here may have been evaluated
on the current field, including its derivatives. -/
theorem second_converse_rate (hL : ContDiff ℝ ∞ L) (hu : ContDiff ℝ ∞ u)
    (hg : ∀ b a k, ContDiff ℝ ∞ (G b a k)) (hf : ∀ b, ContDiff ℝ ∞ (f b))
    (x : Vector d) (h : ∀ b, gaugeAdjoint (ds b) (G b) (eulerField L o r u) x = 0) :
    let v := fun y a => gaugeFamily ds G f a y
    (∑ i, slotWeight L o r u i x * fieldSlots o r v x i) =
      coordinateDivergence (gaugeFlux ds G (eulerField L o r u) f) x +
        coordinateDivergence (variationFlux L o r u v) x := by
  intro v
  have hv := gauge_characteristic_smooth ds hg hf
  have he := gauge_converse_pairing hg (eulerField_smooth o r hL hu) hf x h
  rw [euler_pairing (v := v)] at he
  unfold fieldSlots
  rw [sum_iteratedPartial_mul_eq_adjoint_add_divergence Finset.univ r
    (slotWeight L o r u) (fun i y => v y (o i))
    (fun i _ => slotWeight_smooth o r hL hu i)
    (fun i _ => contDiff_pi.mp hv (o i)) x,he]
  rfl

/-- Finite converse for field-independent differential generators.
The exact boundary contribution is retained at all parameter amplitudes. -/
theorem second_converse_finite (hL : ContDiff ℝ ∞ L) (hu : ContDiff ℝ ∞ u)
    (hg : ∀ b a k, ContDiff ℝ ∞ (G b a k)) (hf : ∀ b, ContDiff ℝ ∞ (f b))
    (h : ∀ w : Vector d → Vector m, ContDiff ℝ ∞ w → ∀ x b,
      gaugeAdjoint (ds b) (G b) (eulerField L o r w) x = 0) (x : Vector d) :
    let v := fun y a => gaugeFamily ds G f a y
    let w := fun (t : ℝ) y => u y + t • v y
    L (x,fieldSlots o r (gaugeShift ds G f u) x) - L (x,fieldSlots o r u x) =
      ∫ t in (0:ℝ)..1, coordinateDivergence (gaugeFlux ds G (eulerField L o r (w t)) f) x +
        coordinateDivergence (variationFlux L o r (w t) v) x := by
  intro v w
  have hv : ContDiff ℝ ∞ v := gauge_characteristic_smooth ds hg hf
  let U := fun p : ℝ × Vector d => w p.1 p.2
  have hs : ContDiff ℝ ∞ U :=
    (hu.comp contDiff_snd).add (contDiff_fst.smul (hv.comp contDiff_snd))
  have hw (t : ℝ) : ContDiff ℝ ∞ (w t) := hu.add ((contDiff_const (c := t)).smul hv)
  have hr (t : ℝ) (y : Vector d) (a : Fin m) :
      HasDerivAt (fun s => U (s,y) a) (v y a) t := by
    simpa [U,w] using (((hasDerivAt_id' t).mul_const (v y a)).const_add (u y a))
  let J := fun t y => -gaugeFlux ds G (eulerField L o r (w t)) f y
  have hj (t : ℝ) (y : Vector d) : coordinateDivergence (J t) y =
      -coordinateDivergence (gaugeFlux ds G (eulerField L o r (w t)) f) y := by
    simp only [J,coordinateDivergence,Pi.neg_apply,partial_neg,Finset.sum_neg_distrib]
  have he (t : ℝ) (y : Vector d) :
      (∑ a, eulerField L o r (w t) a y * v y a) = -coordinateDivergence (J t) y := by
    rw [hj,neg_neg]
    exact gauge_converse_pairing hg (eulerField_smooth o r hL (hw t)) hf y (h _ (hw t) y)
  have ha := converse_along_path (o := o) (r := r) hL U (fun p => v p.2) hs
    (fun _ => hv) hr J he 1 x
  have h1 : (fun y => U (1,y)) = gaugeShift ds G f u := by
    funext y
    simp only [U,w,one_smul]
    rfl
  have h0 : (fun y => U (0,y)) = u := by funext y; simp [U,w]
  rw [h1,h0] at ha
  simp_rw [hj,sub_neg_eq_add] at ha
  rw [ha]
  apply intervalIntegral.integral_congr
  intro t _
  exact add_comm _ _

/-- If every parameter slot has order at most N, equal N-jets give
equal finite displacements at the observation point. -/
theorem gaugeShift_order_le {N : ℕ} (hn : ∀ b k, (ds b k).length ≤ N)
    (G : Fin ρ → Fin m → κ → Vector d → ℝ)
    (u : Vector d → Vector m) (x : Vector d)
    (he : ∀ b (js : List (Fin d)), js.length ≤ N →
      iteratedPartial js (f b) x = iteratedPartial js (g b) x) :
    gaugeShift ds G f u x = gaugeShift ds G g u x := by
  funext a
  unfold gaugeShift gaugeFamily gaugeRate
  simp_rw [fun b k => he b (ds b k) (hn b k)]

/-- A witness at the top order excludes a representation through any
lower-order jet, even a nonlinear one. -/
theorem gaugeShift_order_lower {N : ℕ} (u : Vector d → Vector m) (x : Vector d)
    (he : ∀ b (js : List (Fin d)), js.length < N →
      iteratedPartial js (f b) x = iteratedPartial js (g b) x)
    (a : Fin m) (ht : (∑ b, ∑ k, G b a k x *
      (iteratedPartial (ds b k) (f b) x - iteratedPartial (ds b k) (g b) x)) ≠ 0) :
    ¬ ∀ p q : Fin ρ → Vector d → ℝ, (∀ b (js : List (Fin d)), js.length < N →
      iteratedPartial js (p b) x = iteratedPartial js (q b) x) →
        gaugeShift ds G p u x = gaugeShift ds G q u x := by
  intro h
  have ha := congrFun (h f g he) a
  simp only [gaugeShift,add_right_inj,gaugeFamily,gaugeRate] at ha
  apply ht
  simp only [mul_sub,Finset.sum_sub_distrib,ha,sub_self]
end LeanSolid.Noether
