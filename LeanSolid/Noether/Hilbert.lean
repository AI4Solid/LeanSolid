module

public import LeanSolid.Noether.Relative
import LeanSolid.Elastostatics.Sobolev.Variational
public import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FunProp

/-! Noether §6. Differential consequences are tested before substituting
the actual Euler expressions, so accidental identities on solutions do
not imply parameter inclusions. -/
@[expose] public section
noncomputable section
open LeanSolid.Math LeanSolid.Elastostatics.Korn MeasureTheory Set Filter
open scoped ContDiff Topology
namespace LeanSolid.Noether

variable {d m ρ : ℕ} {κ : Type*} [Fintype κ]
    {ds : Fin ρ → κ → List (Fin d)}
    {G : Fin ρ → Fin m → κ → Vector d → ℝ}
    {f : Fin ρ → Vector d → ℝ} {Q E : Fin m → Vector d → ℝ}

/-- A differential consequence modulo a divergence. The witness may be
any smooth current vanishing outside the input support. In particular
it need not be the specific integration-by-parts current of §2. -/
def Improper (ds : Fin ρ → κ → List (Fin d)) (G : Fin ρ → Fin m → κ → Vector d → ℝ)
    (Q : Fin m → Vector d → ℝ) (f : Fin ρ → Vector d → ℝ) : Prop :=
  ∃ J : (Fin m → Vector d → ℝ) → Vector d → Vector d,
    ∀ R, (∀ a, ContDiff ℝ ∞ (R a)) →
      ContDiff ℝ ∞ (J R) ∧
      (∀ x, (∀ a, x ∉ tsupport (R a)) → J R x = 0) ∧
      ∀ x, (∑ a, R a x * Q a x) =
        (∑ b, gaugeAdjoint (ds b) (G b) R x * f b x) + coordinateDivergence (J R) x

private theorem current_local (js : List (Fin d)) (A g : Vector d → ℝ)
    (x : Vector d) (hx : x ∉ tsupport A) (i : Fin d) :
    partialBoundaryCurrent js A g x i = 0 := by
  induction js generalizing A with
  | nil => rfl
  | cons j js ih =>
    have hh : x ∉ tsupport (fun y => -partialDeriv A j y) := by
      intro h
      apply hx
      apply tsupport_fderiv_apply_subset ℝ (Pi.single j 1)
      change x ∈ tsupport (partialDeriv A j)
      revert h
      apply closure_mono
      intro y hy hz
      exact hy (by simp [show partialDeriv A j y = 0 from hz])
    simp [partialBoundaryCurrent,image_eq_zero_of_notMem_tsupport hx,ih _ hh]

theorem gaugeFlux_smooth (ds : Fin ρ → κ → List (Fin d))
    (hg : ∀ b a k, ContDiff ℝ ∞ (G b a k))
    (he : ∀ a, ContDiff ℝ ∞ (E a)) (hf : ∀ b, ContDiff ℝ ∞ (f b)) :
    ContDiff ℝ ∞ (gaugeFlux ds G E f) :=
  contDiff_pi.mpr fun i => ContDiff.sum fun p _ =>
    contDiff_partialBoundaryCurrent_component (ds p.1 p.2.2)
      ((he p.2.1).mul (hg p.1 p.2.1 p.2.2)) (hf p.1) i

theorem gauge_improper (ds : Fin ρ → κ → List (Fin d))
    (hg : ∀ b a k, ContDiff ℝ ∞ (G b a k)) (hf : ∀ b, ContDiff ℝ ∞ (f b)) :
    Improper ds G (gaugeFamily ds G f) f := by
  refine ⟨fun R => gaugeFlux ds G R f,fun R hr =>
    ⟨gaugeFlux_smooth ds hg hr hf,?_,gauge_pairing_decomposition hg hr hf⟩⟩
  intro x hx
  funext i
  apply Finset.sum_eq_zero
  intro p _
  apply current_local
  intro h
  apply hx p.2.1
  revert h
  apply closure_mono
  intro y hy hz
  exact hy (by simp [show R p.2.1 y = 0 from hz])

/-- Fundamental lemma for differential consequences modulo arbitrary
support-preserving currents. -/
theorem improper_iff_specialization (hg : ∀ b a k, ContDiff ℝ ∞ (G b a k))
    (hf : ∀ b, ContDiff ℝ ∞ (f b)) (hq : ∀ a, Continuous (Q a)) :
    Improper ds G Q f ↔ Q = gaugeFamily ds G f := by
  refine ⟨?_,fun h => h.symm ▸ gauge_improper ds hg hf⟩
  rintro ⟨J,hJ⟩
  obtain ⟨D,hD⟩ := gauge_improper ds hg hf
  funext a x
  apply sub_eq_zero.mp
  have hv := (contDiff_pi.mp (gauge_characteristic_smooth ds hg hf) a).continuous
  refine eq_zero_on_of_integral ((hq a).sub hv) isOpen_univ ?_ x (mem_univ x)
  intro g hgc hc _
  let R := fun i : Fin m => if i = a then g else (0 : Vector d → ℝ)
  have hr (i) : ContDiff ℝ ∞ (R i) := by unfold R; split <;> first | exact hgc | exact contDiff_const
  have hs (y) (hy : y ∉ tsupport g) (i) : y ∉ tsupport (R i) := by
    unfold R; split
    · exact hy
    · simp
  obtain ⟨hj,hl,he⟩ := hJ R hr
  obtain ⟨hd,hm,hb⟩ := hD R hr
  let W := J R - D R
  have hz := compact_flux_integral (B := W) (hj.sub hd) hc
    (fun y hy => sub_eq_zero.mpr ((hl y (hs y hy)).trans (hm y (hs y hy)).symm))
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := tsupport g) (fun y hy => by simp [image_eq_zero_of_notMem_tsupport hy])]
  refine Eq.trans ?_ hz
  apply setIntegral_congr_fun hc.measurableSet
  intro y _
  have hw : coordinateDivergence W y =
      coordinateDivergence (J R) y - coordinateDivergence (D R) y := by
    unfold coordinateDivergence
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => congrFun
      (partial_sub ((contDiff_pi.mp hj i).differentiable (by simp))
        ((contDiff_pi.mp hd i).differentiable (by simp)) i) y
  rw [hw]
  have hh := congrArg₂ (· - ·) (he y) (hb y)
  simpa [R,mul_sub,ite_apply,ite_mul] using hh

/-- After substitution of the Euler expressions, the actual current
differs from the explicit linear differential current by a null current. -/
theorem improper_current (hg : ∀ b a k, ContDiff ℝ ∞ (G b a k))
    (hf : ∀ b, ContDiff ℝ ∞ (f b)) (hq : ∀ a, Continuous (Q a))
    (he : ∀ a, ContDiff ℝ ∞ (E a)) (h : Improper ds G Q f)
    (dep : ∀ x b, gaugeAdjoint (ds b) (G b) E x = 0)
    {B : Vector d → Vector d} (hb : ContDiff ℝ ∞ B)
    (law : ∀ x, coordinateDivergence B x = ∑ a, E a x * Q a x) :
    ∀ x, coordinateDivergence (B - gaugeFlux ds G E f) x = 0 := by
  rw [(improper_iff_specialization hg hf hq).mp h] at law
  intro x
  have hs := gaugeFlux_smooth ds hg he hf
  have hz := (law x).trans (gauge_converse_pairing hg he hf x (dep x))
  refine Eq.trans ?_ (sub_eq_zero.mpr hz)
  unfold coordinateDivergence
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => congrFun
    (partial_sub ((contDiff_pi.mp hb i).differentiable (by simp))
      ((contDiff_pi.mp hs i).differentiable (by simp)) i) x

variable {M : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M] {P : Type*}

/-- Group generated by the small steps in each specified direction. -/
def flowGroup (T : P → ℝ → Equiv.Perm M) : Subgroup (Equiv.Perm M) :=
  Subgroup.closure {g | ∃ p t, t ∈ Ioo (-1:ℝ) 1 ∧ T p t = g}

/-- For the observable I and characteristic readout read, the same parameter must work at every configuration. Tangent
exhaustion concerns all differentiable curves in H through the identity,
independently of the finite group being tested. -/
structure GaugeSymmetry (M : Type*) [NormedAddCommGroup M] [NormedSpace ℝ M]
    (I : M → ℝ) (read : M → M → Fin m → Vector d → ℝ)
    (ds : Fin ρ → κ → List (Fin d))
    (G : M → Fin ρ → Fin m → κ → Vector d → ℝ) where
  H : Subgroup (Equiv.Perm M)
  positive : 0 < d ∧ 0 < ρ
  effective : ∃ w, EffectiveGauge ds (G w)
  invariant : ∀ g ∈ H, ∀ w, I (g w) = I w
  smooth : ∀ w b a k, ContDiff ℝ ∞ (G w b a k)
  separates : ∀ w, Function.Injective (read w)
  integrate : ∀ f : Fin ρ → Vector d → ℝ, (∀ b, ContDiff ℝ ∞ (f b)) →
    ∃ (Y : M → M) (U : ℝ → Equiv.Perm M), U 0 = 1 ∧
      (∀ w, read w (Y w) = gaugeFamily ds (G w) f) ∧
      (∀ t ∈ Ioo (-1:ℝ) 1, U t ∈ H) ∧
      ∀ w t, t ∈ Icc (-1:ℝ) 1 → HasDerivAt (fun s => U s w) (Y (U t w)) t
  tangent : ∀ (T : ℝ → Equiv.Perm M) (V : M → M), T 0 = 1 →
    (∀ᶠ t in 𝓝 (0:ℝ), T t ∈ H) → (∀ w, HasDerivAt (fun s => T s w) (V w) 0) →
    ∃ f, (∀ b, ContDiff ℝ ∞ (f b)) ∧ ∀ w, read w (V w) = gaugeFamily ds (G w) f

variable {I : M → ℝ} {read : M → M → Fin m → Vector d → ℝ}
    {C : M → Fin ρ → Fin m → κ → Vector d → ℝ}

/-- Hilbert's criterion for a given arbitrary-function symmetry.
The finite action is generated by its parameter flows. The forward
inclusion is deduced by ODE uniqueness, the reverse by differentiation. -/
theorem hilbert_subgroup (S : GaugeSymmetry M I read ds C)
    (T : P → ℝ → Equiv.Perm M) (X : P → M → M)
    (hx : ∀ p, ContDiff ℝ 1 (X p)) (hz : ∀ p, T p 0 = 1)
    (hd : ∀ p w t, t ∈ Icc (-1:ℝ) 1 →
      HasDerivAt (fun s => T p s w) (X p (T p t w)) t)
    (hq : ∀ p w a, Continuous (read w (X p w) a)) :
    (∀ p, ∃ f, (∀ b, ContDiff ℝ ∞ (f b)) ∧
      ∀ w, Improper ds (C w) (read w (X p w)) f) ↔ flowGroup T ≤ S.H := by
  have h0 : (0:ℝ) ∈ Ioo (-1:ℝ) 1 := by constructor <;> norm_num
  constructor
  · intro h
    unfold flowGroup
    rw [Subgroup.closure_le]
    rintro _ ⟨p,t,ht,rfl⟩
    obtain ⟨f,hf,he⟩ := h p
    obtain ⟨Y,U,hu,hy,hm,hr⟩ := S.integrate f hf
    have eq : X p = Y := funext fun w => S.separates w
      (((improper_iff_specialization (S.smooth w) hf (hq p w)).mp (he w)).trans (hy w).symm)
    subst Y
    have heq : T p t = U t := by
      ext w
      exact local_trajectory_unique (hx p) h0 (hd p w) (hr w) (by simp [hz,hu]) ht
    rw [heq]
    exact hm t ht
  · intro h p
    have hm : ∀ᶠ t in 𝓝 (0:ℝ), T p t ∈ S.H := by
      filter_upwards [isOpen_Ioo.mem_nhds h0] with t ht
      exact h (Subgroup.subset_closure ⟨p,t,ht,rfl⟩)
    obtain ⟨f,hf,he⟩ := S.tangent (T p) (X p) (hz p) hm
      (fun w => by simpa [hz] using hd p w 0 (Ioo_subset_Icc_self h0))
    exact ⟨f,hf,fun w => (improper_iff_specialization (S.smooth w) hf (hq p w)).mpr (he w)⟩

/-- Active translation acts on the graph at a fixed point by pulling
the field back along the inverse displacement. -/
theorem displacement_rate {w : Vector d → ℝ} (hw : Differentiable ℝ w)
    (x : Vector d) (j : Fin d) :
    HasDerivAt (fun t : ℝ => w (x - t • Pi.single j 1)) (-partialDeriv w j x) 0 := by
  have h : HasDerivAt (fun t : ℝ => x - t • (Pi.single j 1 : Vector d))
      (-(Pi.single j 1 : Vector d)) 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const (Pi.single j 1 : Vector d)).const_sub x
  simpa [partialDeriv,Function.comp_def] using
    (hw (x - (0:ℝ) • Pi.single j 1)).hasFDerivAt.comp_hasDerivAt 0 h

/-- Energy criterion in a differentiable realization of fields.
The evaluation maps and translation action determine the characteristic,
which is not assumed. The sign changes if one negates the energy current. -/
theorem hilbert_energy (S : GaugeSymmetry M I read ds C)
    (u : M → Fin m → Vector d → ℝ)
    (hu : ∀ w a, ContDiff ℝ ∞ (u w a))
    (ev : ∀ a x, Differentiable ℝ (fun w => u w a x))
    (hr : ∀ w v a x, read w v a x = fderiv ℝ (fun z => u z a x) w v)
    (T : Fin d → ℝ → Equiv.Perm M) (X : Fin d → M → M)
    (hx : ∀ j, ContDiff ℝ 1 (X j)) (hz : ∀ j, T j 0 = 1)
    (hd : ∀ j w t, t ∈ Icc (-1:ℝ) 1 →
      HasDerivAt (fun s => T j s w) (X j (T j t w)) t)
    (ht : ∀ j t w a x, u (T j t w) a x = u w a (x - t • Pi.single j 1)) :
    (∀ j : Fin d, ∃ f, (∀ b, ContDiff ℝ ∞ (f b)) ∧
      ∀ w, Improper ds (C w) (fun a x => -partialDeriv (u w a) j x) f) ↔
        flowGroup T ≤ S.H := by
  have he (j w) : read w (X j w) = (fun a x => -partialDeriv (u w a) j x) := by
    funext a x
    rw [hr]
    have h : HasDerivAt (fun t => T j t w) (X j w) 0 := by
      simpa [hz] using hd j w 0 (by constructor <;> norm_num)
    have h' := (ev a x (T j 0 w)).hasFDerivAt.comp_hasDerivAt 0 h
    simp only [Function.comp_def,ht,hz,Equiv.Perm.one_apply] at h'
    exact h'.unique (displacement_rate ((hu w a).differentiable (by simp)) x j)
  have hq (j w a) : Continuous (read w (X j w) a) := by
    rw [he]
    exact (contDiff_partial (hu w a) (k := 1) (by simp) j).continuous.neg
  simpa only [he] using hilbert_subgroup S T X hx hz hd hq

end LeanSolid.Noether
