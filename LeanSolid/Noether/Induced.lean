module

public import LeanSolid.Noether.TransformedField
public import LeanSolid.Noether.Control
import Mathlib.Analysis.Calculus.ContDiff.FaaDiBruno
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FunProp

/-! Induced transformations in §4, equations (18) and following. -/

@[expose] public section
noncomputable section
open LeanSolid.Math Filter Set
open scoped ContDiff Topology
namespace LeanSolid.Noether

variable {D E F : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}

/-- Two maps have the same value and the same Cartesian derivatives
through order n at a given point. -/
def SameJet (n : ℕ) (f g : E → F) (x : E) : Prop :=
  f x = g x ∧ ∀ i ≤ n, iteratedFDeriv ℝ i f x = iteratedFDeriv ℝ i g x

theorem SameJet.comp {f g : D → E} {p q : E → F} {x : D}
    (he : SameJet n f g x) (hpq : SameJet n p q (f x))
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x)
    (hp : ContDiffAt ℝ ∞ p (f x)) (hq : ContDiffAt ℝ ∞ q (g x)) :
    SameJet n (p ∘ f) (q ∘ g) x := by
  refine ⟨hpq.1.trans (congrArg q he.1),?_⟩
  intro i hi
  rw [iteratedFDeriv_comp hp hf (by simp),iteratedFDeriv_comp hq hg (by simp),← he.1]
  unfold FormalMultilinearSeries.taylorComp
  apply Finset.sum_congr rfl
  intro c _
  unfold FormalMultilinearSeries.compAlongOrderedFinpartition
  have h₁ : ftaylorSeries ℝ p (f x) c.length = ftaylorSeries ℝ q (f x) c.length :=
    hpq.2 _ (c.length_le.trans hi)
  have h₂ : (fun j => ftaylorSeries ℝ f x (c.partSize j)) =
      fun j => ftaylorSeries ℝ g x (c.partSize j) :=
    funext fun j => he.2 _ ((c.partSize_le j).trans hi)
  rw [h₁,h₂]

theorem SameJet.refl (n : ℕ) (f : E → F) (x : E) : SameJet n f f x :=
  ⟨rfl,fun _ _ => rfl⟩

theorem SameJet.symm {f g : E → F} {x : E} (h : SameJet n f g x) :
    SameJet n g f x := ⟨h.1.symm,fun i hi => (h.2 i hi).symm⟩

theorem SameJet.trans {f g h : E → F} {x : E}
    (ha : SameJet n f g x) (hb : SameJet n g h x) :
    SameJet n f h x := ⟨ha.1.trans hb.1,fun i hi => (ha.2 i hi).trans (hb.2 i hi)⟩

theorem jet_of_germ {f g : E → F} {x : E} (h : f =ᶠ[𝓝 x] g) :
    SameJet n f g x :=
  ⟨h.self_of_nhds,fun i _ => (h.iteratedFDeriv ℝ i).self_of_nhds⟩

/-- Equation (18), the straight path to a coordinate displacement g. -/
def inducedBase (g : E → E) (t : ℝ) (x : E) := x + t • g x

theorem SameJet.induced {g h : E → E} {x : E} (he : SameJet n g h x)
    (hg : ContDiffAt ℝ ∞ g x) (hh : ContDiffAt ℝ ∞ h x) (t : ℝ) :
    SameJet n (inducedBase g t) (inducedBase h t) x := by
  refine ⟨by simp [inducedBase,he.1],?_⟩
  intro i hi
  have hg' : ContDiffAt ℝ i g x := hg.of_le (by simp)
  have hh' : ContDiffAt ℝ i h x := hh.of_le (by simp)
  change iteratedFDeriv ℝ i (id + t • g) x = iteratedFDeriv ℝ i (id + t • h) x
  rw [iteratedFDeriv_add_apply contDiffAt_id (show ContDiffAt ℝ i (t • g) x from (contDiffAt_const (c := t)).smul hg'),
    iteratedFDeriv_add_apply contDiffAt_id (show ContDiffAt ℝ i (t • h) x from (contDiffAt_const (c := t)).smul hh'),
    iteratedFDeriv_const_smul_apply hg',iteratedFDeriv_const_smul_apply hh',he.2 i hi]


/-- At a regular coordinate slice the Eulerian parameter p = g ∘ χ⁻¹
is determined through the same order as g. Only one inverse is needed
to cancel both composites in the finite jet algebra. -/
theorem induced_parameter_jet {g h p q k : E → E} {y : E} {t : ℝ}
    (he : SameJet n g h y) (hg : ContDiffAt ℝ ∞ g y) (hh : ContDiffAt ℝ ∞ h y)
    (hp : ContDiffAt ℝ ∞ p (inducedBase g t y))
    (hq : ContDiffAt ℝ ∞ q (inducedBase h t y))
    (hpg : p ∘ inducedBase g t =ᶠ[𝓝 y] g)
    (hqh : q ∘ inducedBase h t =ᶠ[𝓝 y] h)
    (hk : ContDiffAt ℝ ∞ k (inducedBase g t y))
    (hky : k (inducedBase g t y) = y)
    (hki : inducedBase g t ∘ k =ᶠ[𝓝 (inducedBase g t y)] id) :
    SameJet n p q (inducedBase g t y) := by
  let χ := inducedBase g t
  have hc : ContDiffAt ℝ ∞ χ y := contDiffAt_id.add ((contDiffAt_const (c := t)).smul hg)
  have hd : ContDiffAt ℝ ∞ (inducedBase h t) y :=
    contDiffAt_id.add ((contDiffAt_const (c := t)).smul hh)
  have hb := he.induced hg hh t
  have hq' : ContDiffAt ℝ ∞ q (χ y) := by unfold χ; rw [hb.1]; exact hq
  have hcomp : SameJet n (p ∘ χ) (q ∘ χ) y :=
    ((jet_of_germ hpg).trans he).trans ((jet_of_germ hqh.symm).trans
      (hb.symm.comp (SameJet.refl n q _) hd hc hq hq'))
  have ha := (SameJet.refl n k (χ y)).comp (p := p ∘ χ) (q := q ∘ χ)
    (by rw [hky]; exact hcomp) hk hk (by rw [hky]; exact hp.comp y hc)
      (by rw [hky]; exact hq'.comp y hc)
  exact (jet_of_germ (hki.mono fun _ hs => congrArg p hs.symm)).trans
    (ha.trans (jet_of_germ (hki.mono fun _ hs => congrArg q hs)))

/-- Local construction of the time-dependent parameter and the inverse
coordinate map in (18), jointly smooth at time zero. -/
theorem exists_induced_parameter {d : ℕ} {g : Vector d → Vector d}
    (hg : ContDiff ℝ ∞ g) (x : Vector d) :
    let χ := fun w : ℝ × Vector d => inducedBase g w.1 w.2
    ∃ p k : ℝ × Vector d → Vector d, ContDiffAt ℝ ∞ p (0,x) ∧
      ContDiffAt ℝ ∞ k (0,x) ∧
      (∀ᶠ w in 𝓝 ((0:ℝ),x), p (w.1,χ w) = g w.2 ∧ k (w.1,χ w) = w.2) ∧
      ∀ᶠ w in 𝓝 ((0:ℝ),x), χ (w.1,k w) = w.2 := by
  intro χ
  have hc : ContDiff ℝ ∞ χ := by unfold χ inducedBase; fun_prop
  have hz (y) : χ (0,y) = y := by simp [χ,inducedBase]
  obtain ⟨k,hk,hl⟩ := exists_transformedField χ Prod.snd x hz hc.contDiffAt contDiffAt_snd
  have hr := transformedField_eventuallyEq χ χ (fun w => χ (w.1,k w)) Prod.snd x
    hz hc.contDiffAt (hl.mono fun w hw => by rw [hw]) (Eventually.of_forall fun _ => rfl)
  exact ⟨g ∘ k,k,hg.contDiffAt.comp _ hk,hk,
    hl.mono fun w hw => ⟨congrArg g hw,hw⟩,hr⟩

/-- Taylor data of an arbitrary-function displacement, including its
value and every multilinear derivative up to the prescribed order. -/
def parameterData (n : ℕ) (p : E → E) (x : E) :=
  (x,p x,fun i : Fin (n+1) => iteratedFDeriv ℝ i.val p x)

theorem SameJet.data {g h : E → E} {x : E} (he : SameJet n g h x) :
    parameterData n g x = parameterData n h x := by
  unfold parameterData
  rw [he.1]
  exact congrArg (fun a => (x,h x,a)) (funext fun i => he.2 i.val (Nat.le_of_lt_succ i.isLt))

/-- On regular coordinate slices the input to the induced field ODE
depends only on the n-jet of the displacement at the original point. -/
theorem induced_control_eq {g h : E → E} {p q k : ℝ → E → E} {y : E}
    (he : SameJet n g h y) (hg : ContDiffAt ℝ ∞ g y) (hh : ContDiffAt ℝ ∞ h y)
    (I : Set ℝ)
    (hp : ∀ t ∈ I, ContDiffAt ℝ ∞ (p t) (inducedBase g t y))
    (hq : ∀ t ∈ I, ContDiffAt ℝ ∞ (q t) (inducedBase h t y))
    (hpg : ∀ t ∈ I, p t ∘ inducedBase g t =ᶠ[𝓝 y] g)
    (hqh : ∀ t ∈ I, q t ∘ inducedBase h t =ᶠ[𝓝 y] h)
    (hk : ∀ t ∈ I, ContDiffAt ℝ ∞ (k t) (inducedBase g t y))
    (hky : ∀ t ∈ I, k t (inducedBase g t y) = y)
    (hki : ∀ t ∈ I, inducedBase g t ∘ k t =ᶠ[𝓝 (inducedBase g t y)] id) :
    ∀ t ∈ I, parameterData n (p t) (inducedBase g t y) =
      parameterData n (q t) (inducedBase h t y) := by
  intro t ht
  rw [← (he.induced hg hh t).1]
  exact (induced_parameter_jet he hg hh (hp t ht) (hq t ht) (hpg t ht) (hqh t ht)
    (hk t ht) (hky t ht) (hki t ht)).data

/-- Uniqueness for the induced field ODE transfers equality of the
parameter data to equality of finite transformed values. -/
theorem induced_fiber_unique {P : Type*} (X : P → F → F) {p q : ℝ → P}
    {a b : ℝ} (hz : (0:ℝ) ∈ Ioo a b)
    (hx : ContDiff ℝ 1 (fun w : ℝ × F => X (p w.1) w.2))
    (he : EqOn p q (Icc a b)) {u v : ℝ → F}
    (hu : ∀ t ∈ Icc a b, HasDerivAt u (X (p t) (u t)) t)
    (hv : ∀ t ∈ Icc a b, HasDerivAt v (X (q t) (v t)) t)
    (h0 : u 0 = v 0) : EqOn u v (Ioo a b) := by
  have hy : ContDiff ℝ 1 (fun w : ℝ × F => ((1:ℝ),X (p w.1) w.2)) :=
    contDiff_const.prodMk hx
  have ha := local_trajectory_unique hy (f := fun t => (t,u t)) (g := fun t => (t,v t))
    hz (fun t ht => (hasDerivAt_id' t).prodMk (hu t ht))
    (fun t ht => (hasDerivAt_id' t).prodMk (show HasDerivAt v (X (p t) (v t)) t by rw [he ht]; exact hv t ht))
    (by rw [h0])
  exact fun _ ht => congrArg Prod.snd (ha ht)

/-- Arbitrary coordinate displacements are recoverable componentwise
at any nonzero time, independently of the induced field transformation. -/
theorem induced_displacement_faithful {t : ℝ} (ht : t ≠ 0) :
    Function.Injective (fun g : E → E => inducedBase g t) := by
  intro g h he
  funext x
  have ha := congrFun he x
  change x + t • g x = x + t • h x at ha
  exact smul_right_injective E ht (add_left_cancel ha)

/-- The displacement chart need not commute. The order of substitution
in the second displacement is determined by the first transformation. -/
theorem induced_displacement_comp (g h : E → E) :
    inducedBase h 1 ∘ inducedBase g 1 =
      inducedBase (fun y => g y + h (y + g y)) 1 := by
  funext y
  simp [inducedBase,add_assoc]

theorem induced_displacement_inverse (e : E ≃ E) :
    inducedBase (fun y => e.symm y - y) 1 ∘ inducedBase (fun y => e y - y) 1 = id := by
  funext y
  simp [inducedBase]
end LeanSolid.Noether
