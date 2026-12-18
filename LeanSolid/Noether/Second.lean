module

public import LeanSolid.Noether
import LeanSolid.Elastostatics.Sobolev.Variational
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! # Noether (1918), §2, equations (14)–(16)

The Cartesian coordinate and field dimensions are independent. The test
parameters have compact support. No field equation is imposed. The scalar
localization argument is shared with the higher-order Landmark prototype. -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set LeanSolid.Math LeanSolid.Elastostatics.Korn
open scoped ContDiff Topology

namespace LeanSolid.Noether

variable {d m : ℕ}

private theorem support_iteratedPartial (js : List (Fin d))
    {f : Vector d → ℝ} (hf : HasCompactSupport f) :
    HasCompactSupport (iteratedPartial js f) := by
  induction js with
  | nil => exact hf
  | cons j js ih => exact hasCompactSupport_pd ih j

/-- Repeated integration by parts with compact support on the test function. -/
theorem integral_iteratedPartial_eq_adjoint (js : List (Fin d)) {A f : Vector d → ℝ}
    (hA : ContDiff ℝ ∞ A) (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    (∫ x, A x * iteratedPartial js f x) = ∫ x, formalAdjointPartial js A x * f x := by
  induction js generalizing A with
  | nil => rfl
  | cons j js ih =>
    change (∫ x, A x * partialDeriv (iteratedPartial js f) j x) =
      ∫ x, formalAdjointPartial js (fun y => -partialDeriv A j y) x * f x
    rw [integral_mul_pd' (hA.of_le (by simp))
      ((contDiff_iteratedPartial js hf).of_le (by simp)) (support_iteratedPartial js hfc) j]
    rw [← ih (contDiff_pd_of_le hA (by simp) j).neg]
    simp only [neg_mul, integral_neg]

/-- If a finite sum of differential terms in the integrated variation vanishes
for all smooth scalar test parameters compactly supported in an open set `U`,
the sum of its formal adjoint coefficients vanishes pointwise on `U`.
The coefficients are smooth on the ambient Cartesian space. -/
theorem adjoint_localization {U : Set (Vector d)} (hU : IsOpen U)
    {ι : Type*} (terms : Finset ι) (directions : ι → List (Fin d))
    (A : ι → Vector d → ℝ) (hA : ∀ i ∈ terms, ContDiff ℝ ∞ (A i))
    (h : ∀ f : Vector d → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ U →
      (∫ x, ∑ i ∈ terms, A i x * iteratedPartial (directions i) f x) = 0) :
    ∀ x ∈ U, (∑ i ∈ terms, formalAdjointPartial (directions i) (A i) x) = 0 := by
  apply eq_zero_on_of_integral
    (continuous_finsetSum _ fun i hi => (contDiff_formalAdjointPartial _ (hA i hi)).continuous) hU
  intro f hf hfc hfU
  have hleft (i) (hi : i ∈ terms) :
      Integrable (fun x => f x * formalAdjointPartial (directions i) (A i) x) := by
    have hc := (contDiff_formalAdjointPartial (directions i) (hA i hi)).continuous
    simpa only [mul_comm] using integrable_mul_cs hc hf.continuous hfc
  have hright (i) (hi : i ∈ terms) :
      Integrable (fun x => A i x * iteratedPartial (directions i) f x) :=
    integrable_mul_cs (hA i hi).continuous (contDiff_iteratedPartial _ hf).continuous
      (support_iteratedPartial _ hfc)
  have hh := h f hf hfc hfU
  simp only [Finset.mul_sum]
  rw [integral_finsetSum _ hleft, ← hh, integral_finsetSum _ hright]
  apply Finset.sum_congr rfl
  intro i hi
  simpa only [mul_comm] using (integral_iteratedPartial_eq_adjoint (directions i)
    (hA i hi) hf hfc).symm

private theorem support_sum {ι : Type*} (s : Finset ι) (F : ι → Vector d → ℝ)
    (h : ∀ i, HasCompactSupport (F i)) :
    HasCompactSupport (fun x => ∑ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact HasCompactSupport.zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

private theorem boundary_support (js : List (Fin d)) (A : Vector d → ℝ)
    {v : Vector d → ℝ} (hv : HasCompactSupport v) (j : Fin d) :
    HasCompactSupport (fun x => partialBoundaryCurrent js A v x j) := by
  induction js generalizing A with
  | nil => exact HasCompactSupport.zero
  | cons i js ih =>
    have hh : HasCompactSupport (fun x => if j = i then A x * iteratedPartial js v x else 0) := by
      by_cases h : j = i
      · simp only [h, ite_true]
        exact (support_iteratedPartial js hv).mul_left
      · simp only [h, ite_false]
        exact HasCompactSupport.zero
    exact hh.add (ih _)

private theorem integral_divergence_zero (J : Vector d → Vector d)
    (hJ : ∀ j, ContDiff ℝ ∞ (fun x => J x j))
    (hc : ∀ j, HasCompactSupport (fun x => J x j)) :
    (∫ x, coordinateDivergence J x) = 0 := by
  unfold coordinateDivergence
  have hi (j : Fin d) : Integrable (partialDeriv (fun y => J y j) j) :=
    (contDiff_partial (hJ j) (k := 1) (by simp) j).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_pd (hc j) j)
  rw [integral_finsetSum _ (fun i _ => hi i)]
  apply Finset.sum_eq_zero
  intro j _
  simpa only [one_mul, partial_const, zero_mul, integral_zero, neg_zero] using
    integral_mul_pd' (contDiff_const (c := (1:ℝ))) ((hJ j).of_le (by simp)) (hc j) j

/-- Differential operator on a single arbitrary scalar parameter f. Each
slot carries a Cartesian derivative list, possibly empty. A vector parameter
is handled by applying the operator to each component and adding. -/
def gaugeRate {κ : Type*} [Fintype κ] (ds : κ → List (Fin d))
    (G : Fin m → κ → Vector d → ℝ) (f : Vector d → ℝ)
    (a : Fin m) (x : Vector d) : ℝ :=
  ∑ k, G a k x * iteratedPartial (ds k) f x

theorem gaugeRate_compact {κ : Type*} [Fintype κ] (ds : κ → List (Fin d))
    (G : Fin m → κ → Vector d → ℝ) {f : Vector d → ℝ}
    (hf : HasCompactSupport f) (a : Fin m) :
    HasCompactSupport (gaugeRate ds G f a) :=
  support_sum Finset.univ (fun k x => G a k x * iteratedPartial (ds k) f x)
    (fun k => (support_iteratedPartial (ds k) hf).mul_left)

/-- Noether (16). The formal adjoint of the gauge generator annihilates
the Euler expressions whenever the pairing is a divergence with compactly
supported smooth flux for every test function. -/
theorem gauge_identity_of_currents {κ : Type*} [Fintype κ]
    (ds : κ → List (Fin d)) (G : Fin m → κ → Vector d → ℝ)
    (E : Fin m → Vector d → ℝ) (hg : ∀ a k, ContDiff ℝ ∞ (G a k))
    (he : ∀ a, ContDiff ℝ ∞ (E a))
    (h : ∀ f : Vector d → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      ∃ J : Vector d → Vector d, (∀ j, ContDiff ℝ ∞ (fun x => J x j)) ∧
        (∀ j, HasCompactSupport (fun x => J x j)) ∧
        ∀ x, (∑ a, E a x * gaugeRate ds G f a x) = -coordinateDivergence J x)
    (x : Vector d) :
    (∑ p : Fin m × κ, formalAdjointPartial (ds p.2)
      (fun y => E p.1 y * G p.1 p.2 y) x) = 0 := by
  refine adjoint_localization isOpen_univ Finset.univ (fun p : Fin m × κ => ds p.2)
    (fun p y => E p.1 y * G p.1 p.2 y)
    (fun p _ => (he _).mul (hg _ _)) ?_ x (mem_univ x)
  intro f hf hc _
  obtain ⟨J,hJ,hcJ,hej⟩ := h f hf hc
  simp only [Fintype.sum_prod_type, mul_assoc]
  simp only [gaugeRate, Finset.mul_sum] at hej
  simp_rw [hej]
  rw [integral_neg, integral_divergence_zero J hJ hcJ, neg_zero]


variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A finite list of derivative slots of a Cartesian field, evaluated at x.
Each slot selects one field component and an ordered string of coordinate
derivatives. Empty strings give undifferentiated field values. -/
def fieldSlots (owner : ι → Fin m) (dirs : ι → List (Fin d))
    (u : Vector d → Vector m) (x : Vector d) (i : ι) : ℝ :=
  iteratedPartial (dirs i) (fun y => u y (owner i)) x

/-- Derivative of the action density per Cartesian coordinate volume with
respect to slot i, at the unperturbed field. -/
def slotWeight (L : Vector d × (ι → ℝ) → ℝ) (owner : ι → Fin m)
    (dirs : ι → List (Fin d)) (u : Vector d → Vector m) (i : ι) (x : Vector d) : ℝ :=
  fderiv ℝ L (x, fieldSlots owner dirs u x) (0, Pi.single i 1)

/-- Euler expression for component a, evaluated off shell. All slots owned by
a contribute their formal adjoints. -/
def eulerField (L : Vector d × (ι → ℝ) → ℝ) (owner : ι → Fin m)
    (dirs : ι → List (Fin d)) (u : Vector d → Vector m) (a : Fin m) (x : Vector d) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i => owner i = a),
    formalAdjointPartial (dirs i) (slotWeight L owner dirs u i) x

variable {L : Vector d × (ι → ℝ) → ℝ} {owner : ι → Fin m}
    {dirs : ι → List (Fin d)} {u : Vector d → Vector m}

omit [DecidableEq ι] in
theorem fieldSlots_smooth (owner : ι → Fin m) (dirs : ι → List (Fin d))
    (hu : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ (fieldSlots owner dirs u) :=
  contDiff_pi.mpr fun i => contDiff_iteratedPartial (dirs i) (contDiff_pi.mp hu (owner i))

theorem slotWeight_smooth (owner : ι → Fin m) (dirs : ι → List (Fin d))
    (hL : ContDiff ℝ ∞ L) (hu : ContDiff ℝ ∞ u) (i : ι) :
    ContDiff ℝ ∞ (slotWeight L owner dirs u i) :=
  ((hL.fderiv_right (by simp)).comp
    (contDiff_id.prodMk (fieldSlots_smooth owner dirs hu))).clm_apply contDiff_const

theorem eulerField_smooth (owner : ι → Fin m) (dirs : ι → List (Fin d))
    (hL : ContDiff ℝ ∞ L) (hu : ContDiff ℝ ∞ u) (a : Fin m) :
    ContDiff ℝ ∞ (eulerField L owner dirs u a) :=
  ContDiff.sum fun i _ => contDiff_formalAdjointPartial (dirs i)
    (slotWeight_smooth owner dirs hL hu i)

/-- A finite smooth deformation of the graph, with transformed field U
expressed in the new coordinates locally near parameter zero. The coordinate
generator is compactly supported componentwise. Only the fixed-coordinate
rate v is prescribed, not the higher parameter derivatives. The action
integrates the transformed density on the actual moving closed ball. -/
structure MovingGauge (L : Vector d × (ι → ℝ) → ℝ) (owner : ι → Fin m)
    (dirs : ι → List (Fin d)) (u : Vector d → Vector m)
    (v : Fin m → Vector d → ℝ) where
  χ : ℝ × Vector d → Vector d
  V : ℝ × Vector d → Vector m
  U : ℝ × Vector d → Vector m
  base : ∀ x, χ (0, x) = x
  field : ∀ x, V (0, x) = u x
  coordSmooth : ContDiff ℝ ∞ χ
  valueSmooth : ContDiff ℝ ∞ V
  localSmooth : ∀ x, ContDiffAt ℝ ∞ U (0, x)
  graph : ∀ x, ∀ᶠ p : ℝ × Vector d in 𝓝 (0, x), U (p.1, χ p) = V p
  support : ∀ j, HasCompactSupport (fun x => fderiv ℝ χ (0, x) (1, 0) j)
  rate : ∀ x a, (fderiv ℝ V (0, x) (1, 0) -
    fderiv ℝ u x (fderiv ℝ χ (0, x) (1, 0))) a = v a x
  invariant : ∀ c r, ∀ᶠ ε : ℝ in 𝓝 0,
    (∫ y in (fun x => χ (ε, x)) '' Metric.closedBall c r,
      L (y, fieldSlots owner dirs (fun z => U (ε,z)) y)) =
    ∫ y in (fun x => χ (0, x)) '' Metric.closedBall c r,
      L (y, fieldSlots owner dirs (fun z => U (0,z)) y)

variable {v : Fin m → Vector d → ℝ}

omit [Fintype ι] [DecidableEq ι] in
theorem MovingGauge.initial (g : MovingGauge L owner dirs u v) :
    (fun y => g.U (0, y)) = u := by
  funext y
  have h := (g.graph y).self_of_nhds
  change g.U (0, g.χ (0,y)) = g.V (0,y) at h
  rwa [g.base, g.field] at h

omit [Fintype ι] [DecidableEq ι] in
theorem MovingGauge.fixed_rate (g : MovingGauge L owner dirs u v) :
    (fun a x => deriv (fun ε => g.U (ε,x) a) 0) = v := by
  funext a x
  have hp := (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const 0 x)
  have hc := (g.coordSmooth.differentiable (by simp) (0,x)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hp
  have hv := (g.valueSmooth.differentiable (by simp) (0,x)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hp
  have he : ∀ᶠ ε : ℝ in 𝓝 0, g.U (ε,g.χ (ε,x)) = g.V (ε,x) :=
    (continuous_id.prodMk continuous_const).continuousAt (x := (0 : ℝ)) (g.graph x)
  have hd := ((g.localSmooth x).differentiableAt (by simp))
  have h := fixedCoordinateRate_of_movingField g.U (fun ε y => g.χ (ε,y)) x
    _ _ (g.base x) hc hd (hv.congr_of_eventuallyEq he)
  rw [g.initial] at h
  exact (hasDerivAt_pi.mp (hd.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hp) a).deriv.trans
    ((congrFun h a).trans (g.rate x a))


/-- The moving-ball theorem produces a compact smooth current for each
compactly supported characteristic. Its divergence is computed off shell. -/
theorem MovingGauge.current (g : MovingGauge L owner dirs u v)
    (hL : ContDiff ℝ ∞ L) (hu : ContDiff ℝ ∞ u)
    (hv : ∀ a, ContDiff ℝ ∞ (v a)) (hvc : ∀ a, HasCompactSupport (v a)) :
    ∃ J : Vector d → Vector d, (∀ j, ContDiff ℝ ∞ (fun x => J x j)) ∧
      (∀ j, HasCompactSupport (fun x => J x j)) ∧
      ∀ x, (∑ a, eulerField L owner dirs u a x * v a x) = -coordinateDivergence J x := by
  let A := slotWeight L owner dirs u
  let F := fun x => L (x,fieldSlots owner dirs u x)
  let ξ := fun x : Vector d => fderiv ℝ g.χ (0,x) (1,0)
  let J := fun x j =>
    (∑ i, partialBoundaryCurrent (dirs i) (A i) (v (owner i)) x j) + F x * ξ x j
  have hA := slotWeight_smooth owner dirs hL hu
  have hF : ContDiff ℝ ∞ F := hL.comp (contDiff_id.prodMk (fieldSlots_smooth owner dirs hu))
  have hξ : ContDiff ℝ ∞ ξ :=
    ((g.coordSmooth.fderiv_right (by simp)).comp
      (contDiff_const.prodMk contDiff_id)).clm_apply contDiff_const
  refine ⟨J, ?_, ?_, ?_⟩
  · intro j
    exact (ContDiff.sum (fun i _ => contDiff_partialBoundaryCurrent_component
      (dirs i) (hA i) (hv (owner i)) j)).add (hF.mul (contDiff_pi.mp hξ j))
  · intro j
    exact (support_sum Finset.univ
      (fun i x => partialBoundaryCurrent (dirs i) (A i) (v (owner i)) x j)
      (fun i => boundary_support (dirs i) (A i) (hvc (owner i)) j)).add
      ((g.support j).mul_left (f := F))
  · intro x
    have h := (higherOrder_conservation_of_movingAction g.χ g.U L owner dirs
      g.base g.coordSmooth g.localSmooth hL g.invariant x).1
    dsimp only [J,A,F]
    rw [g.fixed_rate] at h
    rw [← g.initial]
    exact h


variable {κ : Type*} [Fintype κ] {ρ : ℕ}

/-- Gauge characteristic for ρ independent test inputs. Each input may
have its own derivative lists and coefficient fields. No independence of
the output operators is built into the definition. -/
def gaugeFamily (ds : Fin ρ → κ → List (Fin d))
    (G : Fin ρ → Fin m → κ → Vector d → ℝ)
    (f : Fin ρ → Vector d → ℝ) (a : Fin m) (x : Vector d) : ℝ :=
  ∑ b, gaugeRate (ds b) (G b) (f b) a x

private theorem iterated_zero (js : List (Fin d)) :
    iteratedPartial js (0 : Vector d → ℝ) = 0 := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    rw [iteratedPartial, ih]
    exact partial_const 0 j

theorem gaugeFamily_single (ds : Fin ρ → κ → List (Fin d))
    (G : Fin ρ → Fin m → κ → Vector d → ℝ) (f : Vector d → ℝ) (b : Fin ρ) :
    gaugeFamily ds G (Pi.single b f) = gaugeRate (ds b) (G b) f := by
  funext a x
  unfold gaugeFamily
  rw [Finset.sum_eq_single b]
  · rw [Pi.single_eq_same]
  · intro i _ hi
    simp only [Pi.single_eq_of_ne hi, gaugeRate, iterated_zero, Pi.zero_apply,
      mul_zero, Finset.sum_const_zero]
  · simp

/-- Noether II, forward direction for a finite collection of arbitrary
smooth functions. For each test tuple the symmetry may move the coordinates
and vary nonlinearly in its real path parameter. The Euler expressions are
common to every input. No linear independence or equation of motion is
needed to obtain the identities. -/
theorem second_noether_of_moving_action
    (ds : Fin ρ → κ → List (Fin d))
    (G : Fin ρ → Fin m → κ → Vector d → ℝ)
    (hL : ContDiff ℝ ∞ L) (hu : ContDiff ℝ ∞ u)
    (hg : ∀ b a k, ContDiff ℝ ∞ (G b a k))
    (hsym : ∀ f : Fin ρ → Vector d → ℝ, (∀ b, ContDiff ℝ ∞ (f b)) →
      (∀ b, HasCompactSupport (f b)) →
      Nonempty (MovingGauge L owner dirs u (gaugeFamily ds G f))) :
    ∀ b x, (∑ p : Fin m × κ, formalAdjointPartial (ds b p.2)
      (fun y => eulerField L owner dirs u p.1 y * G b p.1 p.2 y) x) = 0 := by
  intro b x
  refine gauge_identity_of_currents (ds b) (G b) _ (hg b)
    (eulerField_smooth owner dirs hL hu) ?_ x
  intro f hf hc
  have hd (i : Fin ρ) : ContDiff ℝ ∞ ((Pi.single b f : Fin ρ → Vector d → ℝ) i) := by
    by_cases h : i = b
    · subst i; rwa [Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne h]; exact contDiff_const
  have hk (i : Fin ρ) : HasCompactSupport ((Pi.single b f : Fin ρ → Vector d → ℝ) i) := by
    by_cases h : i = b
    · subst i; rwa [Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne h]; exact HasCompactSupport.zero
  have hh := hsym _ hd hk
  rw [gaugeFamily_single] at hh
  obtain ⟨g⟩ := hh
  exact g.current hL hu (fun a => ContDiff.sum fun k _ =>
    (hg b a k).mul (contDiff_iteratedPartial (ds b k) hf))
    (gaugeRate_compact _ _ hc)


/-- Formal adjoint of one gauge column acting on arbitrary smooth dual
fields. Independence concerns these operators, not their zero values on
the particular Euler expressions. -/
def gaugeAdjoint (ds : κ → List (Fin d)) (G : Fin m → κ → Vector d → ℝ)
    (E : Fin m → Vector d → ℝ) (x : Vector d) : ℝ :=
  ∑ p : Fin m × κ, formalAdjointPartial (ds p.2)
    (fun y => E p.1 y * G p.1 p.2 y) x

theorem gaugeAdjoint_smooth (ds : κ → List (Fin d)) {G : Fin m → κ → Vector d → ℝ}
    {E : Fin m → Vector d → ℝ} (hg : ∀ a k, ContDiff ℝ ∞ (G a k))
    (he : ∀ a, ContDiff ℝ ∞ (E a)) : ContDiff ℝ ∞ (gaugeAdjoint ds G E) :=
  ContDiff.sum fun p _ => contDiff_formalAdjointPartial (ds p.2)
    ((he p.1).mul (hg p.1 p.2))

theorem gauge_duality (ds : κ → List (Fin d)) {G : Fin m → κ → Vector d → ℝ}
    {E : Fin m → Vector d → ℝ} {f : Vector d → ℝ}
    (hg : ∀ a k, ContDiff ℝ ∞ (G a k)) (he : ∀ a, ContDiff ℝ ∞ (E a))
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    (∫ x, ∑ a, E a x * gaugeRate ds G f a x) = ∫ x, gaugeAdjoint ds G E x * f x := by
  let A := fun p : Fin m × κ => fun x => E p.1 x * G p.1 p.2 x
  have ha (p) : ContDiff ℝ ∞ (A p) := (he _).mul (hg _ _)
  have h₁ (p : Fin m × κ) : Integrable
      (fun x => A p x * iteratedPartial (ds p.2) f x) :=
    integrable_mul_cs (ha p).continuous (contDiff_iteratedPartial _ hf).continuous
      (support_iteratedPartial _ hc)
  have h₂ (p : Fin m × κ) : Integrable
      (fun x => formalAdjointPartial (ds p.2) (A p) x * f x) :=
    integrable_mul_cs (contDiff_formalAdjointPartial _ (ha p)).continuous hf.continuous hc
  have hsum (x) : (∑ a, E a x * gaugeRate ds G f a x) =
      ∑ p : Fin m × κ, A p x * iteratedPartial (ds p.2) f x := by
    simp only [Fintype.sum_prod_type, A, gaugeRate, Finset.mul_sum, mul_assoc]
  simp_rw [hsum, gaugeAdjoint, Finset.sum_mul]
  rw [integral_finsetSum _ (fun p _ => h₁ p), integral_finsetSum _ (fun p _ => h₂ p)]
  exact Finset.sum_congr rfl fun p _ =>
    integral_iteratedPartial_eq_adjoint _ (ha p) hf hc

/-- Testing the adjoint sum on arbitrary dual fields detects precisely
those compact input tuples that produce zero fixed-coordinate rate. -/
theorem gaugeFamily_zero_of_dual
    (ds : Fin ρ → κ → List (Fin d)) {G : Fin ρ → Fin m → κ → Vector d → ℝ}
    (hg : ∀ b a k, ContDiff ℝ ∞ (G b a k))
    {f : Fin ρ → Vector d → ℝ} (hf : ∀ b, ContDiff ℝ ∞ (f b))
    (hc : ∀ b, HasCompactSupport (f b))
    (hz : ∀ E : Fin m → Vector d → ℝ, (∀ a, ContDiff ℝ ∞ (E a)) →
      (∫ x, ∑ b, gaugeAdjoint (ds b) (G b) E x * f b x) = 0) :
    gaugeFamily ds G f = 0 := by
  funext a x
  have hs (b : Fin ρ) : ContDiff ℝ ∞ (gaugeRate (ds b) (G b) (f b) a) :=
    ContDiff.sum fun k _ => (hg b a k).mul (contDiff_iteratedPartial _ (hf b))
  have hs' : ContDiff ℝ ∞ (gaugeFamily ds G f a) := ContDiff.sum fun b _ => hs b
  refine eq_zero_on_of_integral hs'.continuous isOpen_univ ?_ x (mem_univ x)
  intro g hgc hgs _
  let E : Fin m → Vector d → ℝ := fun i => if i = a then g else 0
  have he (i) : ContDiff ℝ ∞ (E i) := by
    dsimp only [E]
    split <;> first | exact hgc | exact contDiff_const
  have hi (b) : Integrable (fun y => gaugeAdjoint (ds b) (G b) E y * f b y) :=
    integrable_mul_cs (gaugeAdjoint_smooth _ (hg b) he).continuous
      (hf b).continuous (hc b)
  have hj (b) : Integrable (fun y => g y * gaugeRate (ds b) (G b) (f b) a y) :=
    integrable_mul_cs hgc.continuous (hs b).continuous (gaugeRate_compact _ _ (hc b) a)
  have h := hz E he
  rw [integral_finsetSum _ (fun b _ => hi b)] at h
  simp only [gaugeFamily, Finset.mul_sum]
  rw [integral_finsetSum _ (fun b _ => hj b), ← h]
  apply Finset.sum_congr rfl
  intro b _
  rw [← gauge_duality _ (hg b) he (hf b) (hc b)]
  simp [E, ite_apply, ite_mul]


/-- Effectivity on compact test tuples. This excludes gauge-for-gauge
redundancies. It does not require injectivity on unrestricted inputs
(for example, constants may be annihilated by a derivative generator). -/
def EffectiveGauge (ds : Fin ρ → κ → List (Fin d))
    (G : Fin ρ → Fin m → κ → Vector d → ℝ) : Prop :=
  ∀ f : Fin ρ → Vector d → ℝ, (∀ b, ContDiff ℝ ∞ (f b)) →
    (∀ b, HasCompactSupport (f b)) → gaugeFamily ds G f = 0 → f = 0

/-- The rows in (16) are independent even with smooth variable multipliers
if the generator is effective on compact tests. A row relation is tested
on all smooth virtual Euler fields, before substitution of the actual ones. -/
theorem gaugeAdjoint_independent
    {ds : Fin ρ → κ → List (Fin d)} {G : Fin ρ → Fin m → κ → Vector d → ℝ}
    (hg : ∀ b a k, ContDiff ℝ ∞ (G b a k)) (hi : EffectiveGauge ds G)
    {c : Fin ρ → Vector d → ℝ} (hc : ∀ b, ContDiff ℝ ∞ (c b))
    (hr : ∀ E : Fin m → Vector d → ℝ, (∀ a, ContDiff ℝ ∞ (E a)) →
      ∀ y, (∑ b, c b y * gaugeAdjoint (ds b) (G b) E y) = 0) :
    c = 0 := by
  funext b x
  obtain ⟨g, _, hgc, hg', _, hgx⟩ :=
    exists_contDiff_tsupport_subset (n := ⊤) (s := Set.univ) (x := x) univ_mem
  let f := fun i y => c i y * g y
  have hf (i) : ContDiff ℝ ∞ (f i) := (hc i).mul hg'
  have hfc (i) : HasCompactSupport (f i) := hgc.mul_left
  have hz : gaugeFamily ds G f = 0 := by
    apply gaugeFamily_zero_of_dual ds hg hf hfc
    intro E he
    have h (y) : (∑ i, gaugeAdjoint (ds i) (G i) E y * f i y) = 0 := by
      simpa only [f, Finset.sum_mul, mul_assoc, mul_left_comm, zero_mul] using
        congrArg (fun z : ℝ => z * g y) (hr E he y)
    simp_rw [h]
    exact integral_zero _ _
  have he := congrFun (congrFun (hi f hf hfc hz) b) x
  simpa only [f,hgx,mul_one,Pi.zero_apply] using he


/-- A differential consequence of the rows which vanishes identically on
all virtual fields must itself be the zero operator, provided there is no
kernel on compact parameter tuples. The candidate relation is represented
as the formal adjoint of a finite differential column H. -/
theorem gaugeAdjoint_no_differential_relation {τ : Type*} [Fintype τ]
    {ds : Fin ρ → κ → List (Fin d)} {G : Fin ρ → Fin m → κ → Vector d → ℝ}
    (hg : ∀ b a k, ContDiff ℝ ∞ (G b a k)) (hi : EffectiveGauge ds G)
    (js : τ → List (Fin d)) (H : Fin ρ → τ → Vector d → ℝ)
    (hh : ∀ b j, ContDiff ℝ ∞ (H b j))
    (hr : ∀ E : Fin m → Vector d → ℝ, (∀ a, ContDiff ℝ ∞ (E a)) →
      ∀ x, gaugeAdjoint js H (fun b => gaugeAdjoint (ds b) (G b) E) x = 0)
    (F : Fin ρ → Vector d → ℝ) (hF : ∀ b, ContDiff ℝ ∞ (F b)) (x : Vector d) :
    gaugeAdjoint js H F x = 0 := by
  refine eq_zero_on_of_integral (gaugeAdjoint_smooth js hh hF).continuous
    isOpen_univ ?_ x (mem_univ x)
  intro f hf hc _
  have hs (b) : ContDiff ℝ ∞ (gaugeRate js H f b) :=
    ContDiff.sum fun j _ => (hh b j).mul (contDiff_iteratedPartial _ hf)
  have hk := gaugeRate_compact js H hc
  have hz : gaugeFamily ds G (gaugeRate js H f) = 0 := by
    apply gaugeFamily_zero_of_dual ds hg hs hk
    intro E he
    rw [gauge_duality js hh (fun b => gaugeAdjoint_smooth _ (hg b) he) hf hc]
    simp [hr E he]
  have hzero := hi _ hs hk hz
  have h := gauge_duality js hh hF hf hc
  rw [hzero] at h
  simpa only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, integral_zero,
    mul_comm] using h.symm

/-- Noether's second theorem including the count of independent identity
operators. The first conclusion is available without effectivity via
`second_noether_of_moving_action`. -/
theorem second_noether_with_independent_rows
    (ds : Fin ρ → κ → List (Fin d))
    (G : Fin ρ → Fin m → κ → Vector d → ℝ)
    (hL : ContDiff ℝ ∞ L) (hu : ContDiff ℝ ∞ u)
    (hg : ∀ b a k, ContDiff ℝ ∞ (G b a k)) (hi : EffectiveGauge ds G)
    (hsym : ∀ f : Fin ρ → Vector d → ℝ, (∀ b, ContDiff ℝ ∞ (f b)) →
      (∀ b, HasCompactSupport (f b)) →
      Nonempty (MovingGauge L owner dirs u (gaugeFamily ds G f))) :
    (∀ b x, gaugeAdjoint (ds b) (G b) (eulerField L owner dirs u) x = 0) ∧
      (∀ c : Fin ρ → Vector d → ℝ, (∀ b, ContDiff ℝ ∞ (c b)) →
        (∀ E : Fin m → Vector d → ℝ, (∀ a, ContDiff ℝ ∞ (E a)) →
          ∀ x, (∑ b, c b x * gaugeAdjoint (ds b) (G b) E x) = 0) → c = 0) :=
  ⟨second_noether_of_moving_action ds G hL hu hg hsym,
    fun _ hc hr => gaugeAdjoint_independent hg hi hc hr⟩

end LeanSolid.Noether
