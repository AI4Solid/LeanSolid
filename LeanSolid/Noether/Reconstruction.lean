module

public import LeanSolid.Noether.Combination
public import LeanSolid.Noether.Subgroups
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! From the variational identities to a local regular symmetry chart. -/

@[expose] public section
noncomputable section
open LeanSolid.Math Filter
open scoped ContDiff Topology
namespace LeanSolid.Noether

variable {d m ρ σ : ℕ} {κ : Type*} [Fintype κ] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {L : Vector d × (ι → ℝ) → ℝ} {o : ι → Fin m} {r : ι → List (Fin d)}

/-- A scalar test of a candidate direction in the ambient chart. The
paths need not be symmetries. The characteristic is compared at time
zero with the finite and arbitrary-function generators. The last
condition matches the divergence of the boundary correction with
the supplied coordinate rate, including at zeros of the density. -/
structure DirectionTest (L : Vector d × (ι → ℝ) → ℝ) (o : ι → Fin m)
    (r : ι → List (Fin d)) (ds : Fin ρ → κ → List (Fin d)) (σ : ℕ) where
  x : Vector d
  U : ℝ × Vector d → Vector m
  H : ℝ × Vector d → Vector d
  G : Fin ρ → Fin m → κ → Vector d → ℝ
  Y : Fin σ → Vector d → Vector m
  J : Fin σ → Vector d → Vector d
  p : Vector σ
  f : Fin ρ → Vector d → ℝ
  field : ContDiff ℝ ∞ U
  coordinate : ContDiff ℝ ∞ H
  base : ∀ z, H (0,z) = z
  coefficients : ∀ b a k, ContDiff ℝ ∞ (G b a k)
  parameters : ∀ b, ContDiff ℝ ∞ (f b)
  characteristic : pathRate U 0 = mixedRate ds G Y p f
  divergence : ∀ j, (∑ a, eulerField L o r (fun y => U (0,y)) a x * Y j x a) =
    -coordinateDivergence (J j) x
  dependencies : ∀ b, gaugeAdjoint (ds b) (G b) (eulerField L o r (fun y => U (0,y))) x = 0
  transport : let u := fun y => U (0,y)
    coordinateDivergence (variationFlux L o r u (pathRate U 0)) x +
      coordinateDivergence (fun y => pathDensity L o r U (0,y) • stepVelocity H y) x =
      (∑ j, p j * coordinateDivergence (J j) x) -
        coordinateDivergence (gaugeFlux ds G (eulerField L o r u) f) x

variable {ds : Fin ρ → κ → List (Fin d)}

/-- Change in the pulled-back density measured in a fixed reference
volume. The correction includes the signed Cartesian Jacobian. -/
def DirectionTest.change (q : DirectionTest L o r ds σ) (t : ℝ) :=
  pathJac q.H t q.x * pathDensity L o r q.U (t,q.H (t,q.x)) -
    pathDensity L o r q.U (0,q.x)

theorem DirectionTest.stationary (q : DirectionTest L o r ds σ)
    (hL : ContDiff ℝ ∞ L) : HasDerivAt q.change 0 0 := by
  let u := fun y => q.U (0,y)
  let W := pathDensity L o r q.U
  have hu : ContDiff ℝ ∞ u := q.field.comp (contDiff_const.prodMk contDiff_id)
  have hw : ContDiff ℝ 1 W := contDiff_iff_contDiffAt.mpr fun p =>
    contDiffAt_higherOrderDensity_family L q.U o r (hL.of_le (by simp)) p q.field.contDiffAt
  have hv : ContDiff ℝ ∞ (pathRate q.U 0) :=
    ((q.field.fderiv_right (by simp)).comp (f := fun y => ((0:ℝ),y))
      (contDiff_const.prodMk contDiff_id)).clm_apply contDiff_const
  have hr (y : Vector d) (a : Fin m) :
      deriv (fun s => q.U (s,y) a) 0 = pathRate q.U 0 y a :=
    (hasDerivAt_pi.mp ((q.field.differentiable (by simp) (0,y)).hasFDerivAt.comp_hasDerivAt 0
      ((hasDerivAt_id (0:ℝ)).prodMk (hasDerivAt_const 0 y))) a).deriv
  have ha := hasDerivAt_higherOrderDensity_family_at L q.U o r 0 q.x q.field.contDiffAt
    (hL.differentiable (by simp) _)
  dsimp only at ha
  simp_rw [hr] at ha
  have hd :=
    (hw.differentiable (by simp) (0,q.x)).hasFDerivAt.comp_hasDerivAt 0
      ((hasDerivAt_id (0:ℝ)).prodMk (hasDerivAt_const 0 q.x))
  apply ((step_density_derivative q.coordinate q.base hw q.x).sub_const (W (0,q.x))).congr_deriv
  have he : (∑ a, eulerField L o r u a q.x * pathRate q.U 0 q.x a) =
      -(coordinateDivergence (variationFlux L o r u (pathRate q.U 0)) q.x +
        coordinateDivergence (fun y => W (0,y) • stepVelocity q.H y) q.x) := by
    have hb := q.transport
    dsimp only at hb
    unfold W u
    rw [hb,q.characteristic,mixed_converse_pairing hL hu q.coefficients q.parameters
      q.Y q.p q.J q.x q.divergence q.dependencies]
    abel
  rw [euler_pairing] at he
  have hsum := sum_iteratedPartial_mul_eq_adjoint_add_divergence Finset.univ r
    (slotWeight L o r u) (fun i y => pathRate q.U 0 y (o i))
    (fun i _ => slotWeight_smooth o r hL hu i)
    (fun i _ => contDiff_pi.mp hv (o i)) q.x
  rw [hd.unique ha]
  change (∑ i, slotWeight L o r u i q.x *
    iteratedPartial (r i) (fun y => pathRate q.U 0 y (o i)) q.x) + _ = _
  rw [hsum,he]
  unfold variationFlux
  abel

variable {E P V M N α : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The regular mixed converse. A separates exact symmetries inside an
ambient transformation chart. Every residual component along a candidate
direction is measured by an actual moving-density experiment. The kernel
exhaustion hypothesis is one-sided. The other inclusion is proved from
(13), (16) and the flux correction. The parameter space may be a product
of finite and Banach function coordinates. -/
theorem reconstruct_from_variations (hL : ContDiff ℝ ∞ L)
    (C : AmbientChart E M) (Q : M → N)
    {A : E → V} (ha : ContDiffAt ℝ ∞ A 0)
    (hq : ∀ᶠ w in 𝓝 (0:E), A w = 0 ↔ ∀ x, Q (C.act w x) = Q x)
    (X : P →L[ℝ] E) (B : E →L[ℝ] P) (R : V →L[ℝ] E)
    (readout : α → V →L[ℝ] ℝ) (sep : ∀ v, (∀ i, readout i v = 0) → v = 0)
    (probe : P → α → DirectionTest L o r ds σ)
    (measured : ∀ a i, (fun t : ℝ => readout i (A (t • X a))) =ᶠ[𝓝 0] (probe a i).change)
    (independent : ∀ a, B (X a) = a)
    (exhaustive : ∀ v, fderiv ℝ A 0 v = 0 → ∃ a, X a = v)
    (split : ∀ b, fderiv ℝ A 0 (R b) = b) :
    (∃ F : P → E, SymmetryChart C A B F ∧ fderiv ℝ F 0 = X) ∧
    ∀ a, ∃ c : ℝ → E, c 0 = 0 ∧ HasDerivAt c (X a) 0 ∧
      ∀ᶠ t in 𝓝 (0:ℝ), (∀ x, Q (C.act (c t) x) = Q x) ∧
        ∀ᶠ s in 𝓝 (0:ℝ), C.act (c (t+s)) = C.act (c t) * C.act (c s) := by
  have hx (a : P) : fderiv ℝ A 0 (X a) = 0 := by
    apply sep
    intro i
    have hd : HasDerivAt (fun t : ℝ => t • X a) (X a) 0 := by
      simpa using (hasDerivAt_id' (0:ℝ)).smul_const (X a)
    have hv := (ha.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hd
      (by simp)
    have hh := (readout i).hasFDerivAt.comp_hasDerivAt 0 hv
    exact hh.unique (((probe a i).stationary hL).congr_of_eventuallyEq (measured a i))
  obtain ⟨F,hf,hd⟩ := reconstruct_symmetry_chart C Q ha hq X B R hx independent exhaustive split
  refine ⟨⟨F,hf,hd⟩,?_⟩
  intro a
  obtain ⟨c,h0,hc,he⟩ := hf.integrate a
  rw [hd] at hc
  have hn : Tendsto c (𝓝 0) (𝓝 0) := by simpa only [h0] using hc.continuousAt.tendsto
  refine ⟨c,h0,hc,?_⟩
  filter_upwards [he,hn.eventually hq] with t ht ht'
  exact ⟨ht'.mp ht.1,ht.2⟩
end LeanSolid.Noether
