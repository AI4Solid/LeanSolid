module

public import LeanSolid.Noether.Forward
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FunProp

/-! # Finite-parameter converse of Noether I -/

@[expose] public section
noncomputable section
open LeanSolid.Math MeasureTheory
open scoped ContDiff
namespace LeanSolid.Noether

variable {d m ρ : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {L : Vector d × (ι → ℝ) → ℝ} {o : ι → Fin m} {r : ι → List (Fin d)}
    {u v : Vector d → Vector m}

/-- Spatial boundary term in the first variation of a density per Cartesian
volume. Each slot differentiates component o i in directions r i. -/
def variationFlux (L : Vector d × (ι → ℝ) → ℝ) (o : ι → Fin m)
    (r : ι → List (Fin d)) (u v : Vector d → Vector m) (x : Vector d) (j : Fin d) :=
  ∑ i, partialBoundaryCurrent (r i) (slotWeight L o r u i)
    (fun y => v y (o i)) x j

theorem euler_pairing (u v : Vector d → Vector m) (x : Vector d) :
    (∑ a, eulerField L o r u a x * v x a) =
      ∑ i, formalAdjointPartial (r i) (slotWeight L o r u i) x * v x (o i) := by
    simp only [eulerField, Finset.sum_mul, Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    simp

/-- The off-shell multiplier identity implies an infinitesimal variational
symmetry up to boundary flux. No division by the density is needed. -/
theorem converse_density_rate (hL : ContDiff ℝ ∞ L) (hu : ContDiff ℝ ∞ u)
    (hv : ContDiff ℝ ∞ v) (J : Vector d → Vector d)
    (x : Vector d) (h : (∑ a, eulerField L o r u a x * v x a) =
      -coordinateDivergence J x) :
    (∑ i, slotWeight L o r u i x * fieldSlots o r v x i) =
      coordinateDivergence (variationFlux L o r u v) x - coordinateDivergence J x := by
  have he := euler_pairing (L := L) (o := o) (r := r) u v x
  rw [he] at h
  unfold fieldSlots variationFlux
  rw [sum_iteratedPartial_mul_eq_adjoint_add_divergence Finset.univ r
    (slotWeight L o r u) (fun i y => v y (o i))
    (fun i _ => slotWeight_smooth o r hL hu i)
    (fun i _ => contDiff_pi.mp hv (o i)) x, h, add_comm, sub_eq_add_neg]


/-- Finite change of density along any smooth vertical integral curve.
The right side accumulates the boundary discrepancy from the prescribed
current. Smoothness of the density along the path supplies integrability. -/
theorem converse_along_path (hL : ContDiff ℝ ∞ L)
    (U V : ℝ × Vector d → Vector m) (hU : ContDiff ℝ ∞ U)
    (hv : ∀ t : ℝ, ContDiff ℝ ∞ (fun y => V (t,y)))
    (hr : ∀ t y a, HasDerivAt (fun s => U (s,y) a) (V (t,y) a) t)
    (J : ℝ → Vector d → Vector d)
    (h : ∀ t x, (∑ a, eulerField L o r (fun y => U (t,y)) a x * V (t,x) a) =
      -coordinateDivergence (J t) x) (T : ℝ) (x : Vector d) :
    L (x, fieldSlots o r (fun y => U (T,y)) x) -
      L (x, fieldSlots o r (fun y => U (0,y)) x) =
    ∫ t in (0:ℝ)..T, coordinateDivergence
      (variationFlux L o r (fun y => U (t,y)) (fun y => V (t,y))) x -
        coordinateDivergence (J t) x := by
  let W (s : ℝ) := L (x, fieldSlots o r (fun y => U (s,y)) x)
  let D (s : ℝ) := coordinateDivergence
    (variationFlux L o r (fun y => U (s,y)) (fun y => V (s,y))) x -
      coordinateDivergence (J s) x
  have hd (t : ℝ) : HasDerivAt W (D t) t := by
    have hu : ContDiff ℝ ∞ (fun y => U (t,y)) :=
      hU.comp (contDiff_const.prodMk contDiff_id)
    have ha := hasDerivAt_higherOrderDensity_family_at L U o r t x
      (hU.contDiffAt) (hL.differentiable (by simp) _)
    dsimp only at ha
    simp_rw [fun y a => (hr t y a).deriv] at ha
    unfold D
    rw [← converse_density_rate hL hu (hv t) (J t) x (h t x)]
    exact ha
  have hw : ContDiff ℝ 1 W := by
    apply contDiff_iff_contDiffAt.mpr
    intro s
    exact (contDiffAt_higherOrderDensity_family L U o r
      (hL.of_le (by simp)) (s,x) hU.contDiffAt).comp (f := fun t : ℝ => (t,x)) s
        (contDiffAt_id.prodMk contDiffAt_const)
  have hc : Continuous D := by
    rw [show D = deriv W from funext fun s => (hd s).deriv.symm]
    exact hw.continuous_deriv (by simp)
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => hd s) (hc.intervalIntegrable 0 T)).symm

/-- A finite list of vertical point generators, linear in the group
parameter. The local differential condition says that each generator
is constant in all generated directions at the same spatial point. -/
structure ShearSystem (d m ρ : ℕ) where
  rate : Vector ρ →ₗ[ℝ] (Vector d → Vector m → Vector m)
  smooth : ∀ p, ContDiff ℝ ∞ (fun z : Vector d × Vector m => rate p z.1 z.2)
  flat : ∀ p q x z w, fderiv ℝ (rate p x) w (rate q x z) = 0

namespace ShearSystem

variable (S : ShearSystem d m ρ)

/-- Finite point transformation at fixed spatial coordinates. -/
def act (p : Vector ρ) (x : Vector d) (z : Vector m) := z + S.rate p x z

theorem rate_act (p q : Vector ρ) (x : Vector d) (z : Vector m) :
    S.rate p x (S.act q x z) = S.rate p x z := by
  let F (t : ℝ) := S.rate p x (z + t • S.rate q x z)
  have hs : ContDiff ℝ ∞ (S.rate p x) :=
    (S.smooth p).comp (f := fun w => (x,w)) (contDiff_const.prodMk contDiff_id)
  have hd (t : ℝ) : HasDerivAt F 0 t := by
    have h : HasDerivAt (fun s : ℝ => z + s • S.rate q x z) (S.rate q x z) t := by
      simpa using (((hasDerivAt_id' t).smul_const (S.rate q x z)).const_add z)
    rw [← S.flat p q x z (z + t • S.rate q x z)]
    exact (hs.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t h
  simpa [F,act] using is_const_of_deriv_eq_zero
    (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) 1 0

@[simp] theorem act_zero (x : Vector d) (z : Vector m) : S.act 0 x z = z := by
  simp [act]

theorem act_add (p q : Vector ρ) (x : Vector d) (z : Vector m) :
    S.act (p + q) x z = S.act p x (S.act q x z) := by
  change _ = S.act q x z + S.rate p x (S.act q x z)
  rw [S.rate_act]
  simp only [act, map_add, Pi.add_apply]
  abel

theorem act_inverse (p : Vector ρ) (x : Vector d) (z : Vector m) :
    S.act (-p) x (S.act p x z) = z := by
  rw [← S.act_add, neg_add_cancel, S.act_zero]


/-- Integral curve through the graph of u in the direction p. -/
def orbit (p : Vector ρ) (u : Vector d → Vector m) (w : ℝ × Vector d) :=
  u w.2 + w.1 • S.rate p w.2 (u w.2)

theorem orbit_eq (p : Vector ρ) (t : ℝ) (x : Vector d) :
    S.orbit p u (t,x) = S.act (t • p) x (u x) := by
  simp [orbit,act]

theorem orbit_rate (p : Vector ρ) (t : ℝ) (x : Vector d) (a : Fin m) :
    HasDerivAt (fun s => S.orbit p u (s,x) a)
      (S.rate p x (S.orbit p u (t,x)) a) t := by
  rw [S.orbit_eq, S.rate_act]
  simpa [orbit] using (((hasDerivAt_id' t).mul_const
    (S.rate p x (u x) a)).const_add (u x a))

theorem orbit_smooth (p : Vector ρ) (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (S.orbit p u) := by
  have hv : ContDiff ℝ ∞ (fun x => S.rate p x (u x)) :=
    (S.smooth p).comp (f := fun x => (x,u x)) (contDiff_id.prodMk hu)
  exact (hu.comp contDiff_snd).add (contDiff_fst.smul (hv.comp contDiff_snd))

/-- The mismatch between the canonical first-variation flux and the
conservation current, measured by its divergence per spatial volume. -/
def defect (L : Vector d × (ι → ℝ) → ℝ) (o : ι → Fin m) (r : ι → List (Fin d))
    (p : Vector ρ) (J : (Vector d → Vector m) → Vector d → Vector d)
    (w : Vector d → Vector m) (x : Vector d) :=
  coordinateDivergence (variationFlux L o r w (fun y => S.rate p y (w y))) x -
    coordinateDivergence (J w) x

/-- Converse for a finite parameter vector. The signed parameter integral
accounts for the full boundary contribution even where the density vanishes. -/
theorem finite_converse (hL : ContDiff ℝ ∞ L) (hu : ContDiff ℝ ∞ u)
    (p : Vector ρ) (J : (Vector d → Vector m) → Vector d → Vector d)
    (h : ∀ w : Vector d → Vector m, ContDiff ℝ ∞ w → ∀ x,
      (∑ a, eulerField L o r w a x * S.rate p x (w x) a) =
        -coordinateDivergence (J w) x) (x : Vector d) :
    L (x, fieldSlots o r (fun y => S.act p y (u y)) x) -
      L (x, fieldSlots o r u x) =
      ∫ t in (0:ℝ)..1, S.defect L o r p J (fun y => S.orbit p u (t,y)) x := by
  have hs (t : ℝ) : ContDiff ℝ ∞ (fun y => S.orbit p u (t,y)) :=
    (S.orbit_smooth p hu).comp (contDiff_const.prodMk contDiff_id)
  have ha := converse_along_path (o := o) (r := r) hL (S.orbit p u)
    (fun w => S.rate p w.2 (S.orbit p u w)) (S.orbit_smooth p hu)
    (fun t => (S.smooth p).comp (f := fun y => (y,S.orbit p u (t,y)))
      (contDiff_id.prodMk (hs t)))
    (S.orbit_rate p) (fun t => J (fun y => S.orbit p u (t,y)))
    (fun t => h _ (hs t)) 1 x
  simpa only [defect, S.orbit_eq, one_smul, zero_smul, S.act_zero] using ha


/-- Finite action law on a compact Cartesian region K. The integral of
the accumulated boundary defect gives the exact change of action. -/
theorem action_change (hL : ContDiff ℝ ∞ L) (hu : ContDiff ℝ ∞ u)
    (p : Vector ρ) (J : (Vector d → Vector m) → Vector d → Vector d)
    (h : ∀ w : Vector d → Vector m, ContDiff ℝ ∞ w → ∀ x,
      (∑ a, eulerField L o r w a x * S.rate p x (w x) a) =
        -coordinateDivergence (J w) x)
    {K : Set (Vector d)} (hK : IsCompact K) :
    (∫ x in K, L (x, fieldSlots o r (fun y => S.act p y (u y)) x)) -
      (∫ x in K, L (x, fieldSlots o r u x)) =
      ∫ x in K, ∫ t in (0:ℝ)..1, S.defect L o r p J (fun y => S.orbit p u (t,y)) x := by
  have hi (w : Vector d → Vector m) (hw : ContDiff ℝ ∞ w) :
      IntegrableOn (fun x => L (x, fieldSlots o r w x)) K :=
    (hL.comp (f := fun x => (x,fieldSlots o r w x))
      (contDiff_id.prodMk (fieldSlots_smooth o r hw))).continuous.continuousOn.integrableOn_compact hK
  have hs : ContDiff ℝ ∞ (fun y => S.act p y (u y)) :=
    hu.add ((S.smooth p).comp (f := fun y => (y,u y)) (contDiff_id.prodMk hu))
  rw [← integral_sub (hi _ hs) (hi _ hu)]
  exact integral_congr_ae (Filter.Eventually.of_forall (S.finite_converse hL hu p J h))

/-- Strict finite action invariance from the canonical off-shell law alone. -/
theorem action_invariant (hL : ContDiff ℝ ∞ L) (hu : ContDiff ℝ ∞ u)
    (p : Vector ρ)
    (h : ∀ w : Vector d → Vector m, ContDiff ℝ ∞ w → ∀ x,
      (∑ a, eulerField L o r w a x * S.rate p x (w x) a) =
        -coordinateDivergence (variationFlux L o r w (fun y => S.rate p y (w y))) x)
    {K : Set (Vector d)} (hK : IsCompact K) :
    (∫ x in K, L (x, fieldSlots o r (fun y => S.act p y (u y)) x)) =
      ∫ x in K, L (x, fieldSlots o r u x) := by
  apply sub_eq_zero.mp
  rw [S.action_change hL hu p (fun w => variationFlux L o r w
    (fun y => S.rate p y (w y))) h hK]
  simp [defect]

/-- The translation generators for m independent field shifts. -/
def translations (d m : ℕ) : ShearSystem d m m where
  rate := { toFun := fun p _ _ => p
            map_add' := by intros; rfl
            map_smul' := by intros; rfl }
  smooth := fun _ => contDiff_const
  flat := by intros; simp

end ShearSystem

/-- When a density W vanishes, a prescribed transport flux F can be
realized pointwise exactly if it also vanishes there. This criterion
alone supplies no smooth extension through the zero set. -/
theorem transport_lift_iff (W : ℝ) (F : Vector d) :
    (∃ ξ : Vector d, W • ξ = F) ↔ (W = 0 → F = 0) := by
  constructor
  · rintro ⟨ξ,rfl⟩ rfl
    simp
  · intro h
    by_cases hw : W = 0
    · exact ⟨0, by simp [h hw]⟩
    exact ⟨W⁻¹ • F, smul_inv_smul₀ hw F⟩

/-- Noether's coordinate correction on the nonsingular locus, given a
nowhere-zero density on the Cartesian domain. -/
theorem smooth_transport_lift {W : Vector d → ℝ} {F : Vector d → Vector d}
    (hw : ContDiff ℝ ∞ W) (hf : ContDiff ℝ ∞ F) (hne : ∀ x, W x ≠ 0) :
    ∃ ξ : Vector d → Vector d, ContDiff ℝ ∞ ξ ∧ ∀ x, W x • ξ x = F x :=
  ⟨fun x => (W x)⁻¹ • F x, (hw.inv hne).smul hf, fun x => smul_inv_smul₀ (hne x) _⟩

private theorem positive_order_constant (c : ℝ) (js : List (Fin d)) (h : js ≠ []) :
    iteratedPartial js (fun _ => c) = fun _ => 0 := by
  induction js with
  | nil => contradiction
  | cons i js ih =>
    rw [iteratedPartial]
    by_cases e : js = []
    · simp [e, iteratedPartial, partial_const]
    rw [ih e, partial_const]

/-- Example with m independent parameters. Any smooth density whose slots
all have positive order admits constant translations of every component.
We derive the off-shell current identity before integrating the generators. -/
theorem derivative_only_translation (hL : ContDiff ℝ ∞ L)
    (hu : ContDiff ℝ ∞ u) (o : ι → Fin m) (hr : ∀ i, r i ≠ []) (p : Vector m)
    {K : Set (Vector d)} (hK : IsCompact K) :
    (∫ x in K, L (x, fieldSlots o r (fun y => u y + p) x)) =
      ∫ x in K, L (x, fieldSlots o r u x) := by
  apply (ShearSystem.translations d m).action_invariant (o := o) (r := r) hL hu p _ hK
  intro w hw x
  change (∑ a, eulerField L o r w a x * p a) =
    -coordinateDivergence (variationFlux L o r w (fun _ => p)) x
  have he := sum_iteratedPartial_mul_eq_adjoint_add_divergence Finset.univ r
    (slotWeight L o r w) (fun i _ => p (o i))
    (fun i _ => slotWeight_smooth o r hL hw i) (fun _ _ => contDiff_const) x
  simp only [fun i => positive_order_constant (p (o i)) (r i) (hr i),
    mul_zero, Finset.sum_const_zero] at he
  rw [euler_pairing (v := fun _ => p)]
  exact eq_neg_of_add_eq_zero_left he.symm

/-- Infinitesimal moving-coordinate converse. Given the off-shell
divergence relation, construct the transport velocity of §3 wherever
the density is nowhere zero. The vertical graph rate is then obtained
by adding the directional field derivative to v. -/
theorem converse_transport (hL : ContDiff ℝ ∞ L) (hu : ContDiff ℝ ∞ u)
    (hv : ContDiff ℝ ∞ v) {J : Vector d → Vector d} (hj : ContDiff ℝ ∞ J)
    (hne : ∀ x, L (x, fieldSlots o r u x) ≠ 0)
    (h : ∀ x, (∑ a, eulerField L o r u a x * v x a) =
      -coordinateDivergence J x) :
    ∃ ξ : Vector d → Vector d, ContDiff ℝ ∞ ξ ∧
      (∀ x, L (x, fieldSlots o r u x) • ξ x = J x - variationFlux L o r u v x) ∧
      ∀ x, (∑ i, slotWeight L o r u i x * fieldSlots o r v x i) +
        coordinateDivergence (fun y => L (y, fieldSlots o r u y) • ξ y) x = 0 := by
  have hb : ContDiff ℝ ∞ (variationFlux L o r u v) :=
    contDiff_pi.mpr fun j => ContDiff.sum fun i _ =>
      contDiff_partialBoundaryCurrent_component (r i) (slotWeight_smooth o r hL hu i)
        (contDiff_pi.mp hv (o i)) j
  have hw : ContDiff ℝ ∞ (fun x => L (x, fieldSlots o r u x)) :=
    hL.comp (contDiff_id.prodMk (fieldSlots_smooth o r hu))
  obtain ⟨ξ,hξ,he⟩ := smooth_transport_lift hw (hj.sub hb) hne
  refine ⟨ξ,hξ,he,fun x => ?_⟩
  rw [converse_density_rate hL hu hv J x (h x), funext he]
  have hd : coordinateDivergence (fun y => J y - variationFlux L o r u v y) x =
      coordinateDivergence J x - coordinateDivergence (variationFlux L o r u v) x := by
    unfold coordinateDivergence
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    exact congrFun (partial_sub ((contDiff_pi.mp hj j).differentiable (by simp))
      ((contDiff_pi.mp hb j).differentiable (by simp)) j) x
  rw [hd]
  abel
end LeanSolid.Noether
