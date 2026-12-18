module

public import LeanSolid.Noether.Generators
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FinCases

/-! # The Weierstrass example in Noether (1918), §1

The curve parameter is the coordinate in ℝ¹. A positive reparametrization
rescales the velocity inversely to the change of measure. We prove exact
action invariance first, then apply Noether II off shell. -/

@[expose] public section
noncomputable section
open Filter Set MeasureTheory LeanSolid.Math
open scoped ContDiff Topology
namespace LeanSolid.Noether

variable {m : ℕ}

/-- Tangent to a curve in Cartesian field coordinates, per unit parameter. -/
def curveTangent (u : Vector 1 → Vector m) (x : Vector 1) : Vector m :=
  fderiv ℝ u x (Pi.single 0 1)

/-- The left copy of the indices records positions, the right velocities. -/
def curveOwner : Fin m ⊕ Fin m → Fin m := Sum.elim id id

/-- Zero and first order slots on the parameter line. -/
def curveDirs : Fin m ⊕ Fin m → List (Fin 1) := Sum.elim (fun _ => []) (fun _ => [0])

/-- A curve Lagrangian per unit parameter, independent of the parameter
itself. Positive homogeneity in velocity is supplied in the theorem. -/
def curveDensity (L : Vector m × Vector m → ℝ)
    (p : Vector 1 × ((Fin m ⊕ Fin m) → ℝ)) : ℝ :=
  L (fun a => p.2 (.inl a), fun a => p.2 (.inr a))

theorem curveDensity_eval (L : Vector m × Vector m → ℝ) (u : Vector 1 → Vector m)
    (x : Vector 1) (hu : DifferentiableAt ℝ u x) :
    curveDensity L (x,fieldSlots curveOwner curveDirs u x) = L (u x,curveTangent u x) := by
  have he (a : Fin m) : partialDeriv (fun y => u y a) 0 x = curveTangent u x a := by
    unfold partialDeriv curveTangent
    change fderiv ℝ ((fun v : Vector m => v a) ∘ u) x _ = _
    rw [((hasFDerivAt_apply a (u x)).comp x hu.hasFDerivAt).fderiv]
    rfl
  simp only [curveDensity,fieldSlots,curveDirs,curveOwner, Sum.elim_inl, Sum.elim_inr,
    id_eq,iteratedPartial,he]

private theorem curve_scale (A : Vector 1 →L[ℝ] Vector 1) :
    A (Pi.single 0 1) = A.det • (Pi.single 0 1 : Vector 1) := by
  ext i
  fin_cases i
  change A (Pi.single 0 1) 0 = A.toLinearMap.det * (Pi.single 0 (1:ℝ) : Vector 1) 0
  rw [← LinearMap.det_toMatrix', Matrix.det_fin_one, LinearMap.toMatrix'_apply]
  simp

private theorem curve_pullback {u w : Vector 1 → Vector m} {χ : Vector 1 → Vector 1}
    {x : Vector 1} (L : Vector m × Vector m → ℝ)
    (hh : ∀ q v c, 0 < c → L (q,c • v) = c * L (q,v))
    (hu : DifferentiableAt ℝ u x) (hw : DifferentiableAt ℝ w (χ x))
    (hc : DifferentiableAt ℝ χ x) (hp : 0 < (fderiv ℝ χ x).det)
    (he : (w ∘ χ) =ᶠ[𝓝 x] u) :
    (fderiv ℝ χ x).det * curveDensity L (χ x,fieldSlots curveOwner curveDirs w (χ x)) =
      curveDensity L (x,fieldSlots curveOwner curveDirs u x) := by
  rw [curveDensity_eval L w _ hw,curveDensity_eval L u _ hu,← hh _ _ _ hp]
  have ht : curveTangent u x = (fderiv ℝ χ x).det • curveTangent w (χ x) := by
    unfold curveTangent
    rw [← he.fderiv_eq, fderiv_comp x hw hc, ContinuousLinearMap.comp_apply, curve_scale,
      map_smul]
  rw [ht, ← he.eq_of_nhds]
  rfl

/-- Exact invariance of the curve action over moving parameter balls.
No global diffeomorphism or common parameter radius over the entire line
is assumed. -/
theorem curve_moving_action (L : Vector m × Vector m → ℝ)
    (hh : ∀ q v c, 0 < c → L (q,c • v) = c * L (q,v))
    (u : Vector 1 → Vector m) (hu : ContDiff ℝ ∞ u)
    (χ : ℝ × Vector 1 → Vector 1) (h₀ : ∀ x, χ (0,x) = x)
    (hχ : ContDiff ℝ ∞ χ) (U : ℝ × Vector 1 → Vector m)
    (hU : ∀ x, ContDiffAt ℝ ∞ U (0,x) ∧
      ∀ᶠ p : ℝ × Vector 1 in 𝓝 (0,x), U (p.1,χ p) = u p.2)
    (c : Vector 1) (r : ℝ) :
    let W := fun ε y => curveDensity L (y,fieldSlots curveOwner curveDirs (fun z => U (ε,z)) y)
    ∀ᶠ ε : ℝ in 𝓝 0,
      (∫ y in (fun x => χ (ε,x)) '' Metric.closedBall c r, W ε y) =
      ∫ y in (fun x => χ (0,x)) '' Metric.closedBall c r, W 0 y := by
  intro W
  let K := Metric.closedBall c r
  have hk := isCompact_closedBall c r
  have he : (fun y => U (0,y)) = u := by
    funext y
    have h := (hU y).2.self_of_nhds
    change U (0,χ (0,y)) = u y at h
    rwa [h₀] at h
  have hlo (x : Vector 1) (_ : x ∈ K) :
      ∀ᶠ p : ℝ × Vector 1 in 𝓝 (0,x),
        DifferentiableAt ℝ (fun y => U (p.1,y)) (χ p) ∧
          ((fun y => U (p.1,y)) ∘ (fun z => χ (p.1,z))) =ᶠ[𝓝 p.2] u := by
    have hs := ((hU x).1.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp)
    have hc : ContinuousAt (fun p => (p.1, χ p)) (0,x) :=
      continuous_fst.continuousAt.prodMk hχ.continuous.continuousAt
    have hp : ∀ᶠ p in 𝓝 (0,x), ContDiffAt ℝ 1 U (p.1, χ p) := by
      have ht : ∀ᶠ q in 𝓝 ((fun p => (p.1,χ p)) (0,x)), ContDiffAt ℝ 1 U q := by
        simpa [h₀] using hs
      exact hc ht
    filter_upwards [hp, (hU x).2.eventually_nhds] with p hd hg
    refine ⟨(hd.comp (χ p) (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp), ?_⟩
    exact (continuous_const.prodMk continuous_id).continuousAt (x := p.2) hg
  have hev := hk.eventually_forall_of_forall_eventually
    (P := fun (ε : ℝ) y => DifferentiableAt ℝ (fun z => U (ε,z)) (χ (ε,y)) ∧
      ((fun z => U (ε,z)) ∘ (fun z => χ (ε,z))) =ᶠ[𝓝 y] u) hlo
  filter_upwards [hev, eventually_coordinateFamily_changeOfVariables χ K hk h₀ hχ] with ε hv hchange
  rw [show (fun x => χ (0,x)) = id from funext h₀, image_id,
    integral_image_eq_integral_abs_det_fderiv_smul volume hk.measurableSet
      (fun x hx => (hchange.2 x hx).1.hasFDerivAt.hasFDerivWithinAt) hchange.1]
  apply setIntegral_congr_fun hk.measurableSet
  intro x hx
  obtain ⟨hd,hp⟩ := hchange.2 x hx
  change |(fderiv ℝ (fun y => χ (ε,y)) x).det| • W ε (χ (ε,x)) = W 0 x
  rw [abs_of_pos hp, smul_eq_mul]
  dsimp only [W]
  rw [he]
  exact curve_pullback L hh (hu.differentiable (by simp) x) (hv x hx).1 hd hp (hv x hx).2

/-- Weierstrass parameter identity. The base curve need not be stationary.
Here the density is assumed smooth on the whole jet space, including zero
velocity. This excludes length integrands singular at zero velocity. -/
theorem weierstrass_noether_identity (L : Vector m × Vector m → ℝ)
    (hL : ContDiff ℝ ∞ L) (hh : ∀ q v c, 0 < c → L (q,c • v) = c * L (q,v))
    (u : Vector 1 → Vector m) (hu : ContDiff ℝ ∞ u) (x : Vector 1) :
    (∑ a, eulerField (curveDensity L) curveOwner curveDirs u a x *
      curveTangent u x a) = 0 := by
  let ds : Fin 1 → Unit → List (Fin 1) := fun _ _ => []
  let X : Fin 1 → Fin 1 → Unit → Vector 1 → ℝ := fun _ _ _ _ => 1
  let Y : Fin 1 → Fin m → Unit → Vector 1 → ℝ := fun _ _ _ _ => 0
  have hd : ContDiff ℝ ∞ (curveDensity L) := by
    unfold curveDensity
    fun_prop
  have hs (f : Fin 1 → Vector 1 → ℝ) (hf : ∀ i, ContDiff ℝ ∞ (f i))
      (_ : ∀ i, HasCompactSupport (f i)) :
      Nonempty (GaugeGraph (curveDensity L) curveOwner curveDirs u
        (gaugeFamily ds X f) (gaugeFamily ds Y f)) := by
    let ξ := fun y : Vector 1 => fun _ : Fin 1 => f 0 y
    have hξ : ContDiff ℝ ∞ ξ := contDiff_pi.mpr fun _ => hf 0
    let χ := fun p : ℝ × Vector 1 => p.2 + p.1 • ξ p.2
    have hc : ContDiff ℝ ∞ χ := by unfold χ; fun_prop
    have h₀ (y) : χ (0,y) = y := by simp [χ]
    have hv : ContDiff ℝ ∞ (fun p : ℝ × Vector 1 => u p.2) := hu.comp contDiff_snd
    refine ⟨⟨χ,fun p => u p.2,h₀,fun _ => rfl,hc,hv,?_,?_,?_⟩⟩
    · intro y
      have h := (hc.differentiable (by simp) (0,y)).hasFDerivAt.comp_hasDerivAt (0:ℝ)
        ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const 0 y))
      have h' := ((hasDerivAt_id (0:ℝ)).smul_const (ξ y)).const_add y
      have he : fderiv ℝ χ (0,y) (1,0) = (1 : ℝ) • ξ y := h.unique h'
      rw [he,one_smul]
      ext j
      simp [gaugeFamily,gaugeRate,ds,X,iteratedPartial,ξ]
    · intro y
      have h := (hv.differentiable (by simp) (0,y)).hasFDerivAt.comp_hasDerivAt (0:ℝ)
        ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const 0 y))
      have he : fderiv ℝ (fun p : ℝ × Vector 1 => u p.2) (0,y) (1,0) = 0 :=
        h.unique (hasDerivAt_const 0 (u y))
      rw [he]
      ext a
      simp [gaugeFamily,gaugeRate,Y]
    · exact curve_moving_action L hh u hu χ h₀ hc
  have h := second_noether_of_graph_action hd hu
    (fun _ _ _ => contDiff_const) (fun _ _ _ => contDiff_const) hs 0 x
  have he : (fun _ : Fin 1 => (1:ℝ)) = Pi.single 0 1 := by
    ext i; fin_cases i; simp
  simpa [gaugeAdjoint,ds,fixedGauge,X,Y,formalAdjointPartial,he,
    curveTangent,Fintype.sum_prod_type] using h

end LeanSolid.Noether
