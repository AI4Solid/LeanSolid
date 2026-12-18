module

public import LeanSolid.Noether.Mixed
import LeanSolid.Elastostatics.Sobolev.Variational
import Mathlib.Tactic.FunProp

/-! Boundary-equivalent actions in §3 and footnote 20 of §4. -/

@[expose] public section
noncomputable section
open LeanSolid.Math LeanSolid.Elastostatics.Korn MeasureTheory Filter Set
open scoped ContDiff Topology
namespace LeanSolid.Noether

variable {d m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {L : Vector d × (ι → ℝ) → ℝ}
    {u v : Vector d → Vector m} {K : Set (Vector d)}

/-- The first variation for a smooth perturbation supported on K,
with no boundary contribution. -/
theorem compact_action_derivative (o : ι → Fin m) (r : ι → List (Fin d))
    (hL : ContDiff ℝ ∞ L) (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (hk : IsCompact K) (hc : ∀ a, tsupport (fun y => v y a) ⊆ K) :
    HasDerivAt (fun t : ℝ => ∫ x in K, L (x,fieldSlots o r (fun y => u y + t • v y) x))
      (∫ x, ∑ a, eulerField L o r u a x * v x a) 0 := by
  let U := fun p : ℝ × Vector d => u p.2 + p.1 • v p.2
  have hs : ContDiff ℝ ∞ U := by unfold U; fun_prop
  have hw : ContDiff ℝ 1 (pathDensity L o r U) :=
    contDiff_iff_contDiffAt.mpr fun p => contDiffAt_higherOrderDensity_family L U o r
      (hL.of_le (by simp)) p hs.contDiffAt
  have hh (y : Vector d) (a : Fin m) : deriv (fun t => U (t,y) a) 0 = v y a := by
    simp [U]
  rw [← integrated_euler_pairing o r hL hu hv hk hc]
  apply hasDerivAt_pulledBackAction K hk (fun t x => pathDensity L o r U (t,x)) hw
  intro x
  have hd := hasDerivAt_higherOrderDensity_family_at L U o r 0 x hs.contDiffAt
    (hL.differentiable (by simp) _)
  dsimp only at hd
  simp_rw [hh] at hd
  have hz (y : Vector d) : U (0,y) = u y := by simp [U]
  simp_rw [hz] at hd
  exact hd

/-- A germ-local flux assigns the same value at a point to fields
agreeing on a neighbourhood. Arbitrary finite derivative slots qualify. -/
def LocalFlux (B : (Vector d → Vector m) → Vector d → Vector d) : Prop :=
  ∀ u v x, u =ᶠ[𝓝 x] v → B u x = B v x

omit [DecidableEq ι] [Fintype ι] in
theorem localFlux_slots (o : ι → Fin m) (r : ι → List (Fin d))
    (B : Vector d × (ι → ℝ) → Vector d) :
    LocalFlux (fun u x => B (x,fieldSlots o r u x)) := by
  intro u v x h
  have he : fieldSlots o r u x = fieldSlots o r v x := by
    funext i
    exact (iteratedPartial_eq_of_eventuallyEq (r i) (h.mono fun y hy => congrFun hy (o i))).self_of_nhds
  dsimp only
  rw [he]

theorem compact_flux_integral {B : Vector d → Vector d} (hb : ContDiff ℝ ∞ B)
    (hk : IsCompact K) (hc : ∀ x ∉ K, B x = 0) :
    (∫ x in K, coordinateDivergence B x) = 0 := by
  have hs (j : Fin d) : tsupport (fun y => B y j) ⊆ K := by
    apply closure_minimal _ hk.isClosed
    intro x hx
    by_contra hn
    exact hx (congrFun (hc x hn) j)
  have hd (j : Fin d) : tsupport (partialDeriv (fun y => B y j) j) ⊆ K :=
    (tsupport_fderiv_apply_subset ℝ (Pi.single j 1)).trans (hs j)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · have hi (j : Fin d) : Integrable (partialDeriv (fun y => B y j) j) :=
      (contDiff_partial (contDiff_pi.mp hb j) (k := 1) (by simp) j).continuous.integrable_of_hasCompactSupport
        (hk.of_isClosed_subset (isClosed_tsupport _) (hd j))
    unfold coordinateDivergence
    rw [integral_finsetSum _ (fun i _ => hi i)]
    apply Finset.sum_eq_zero
    intro j _
    simpa only [one_mul,partial_const,zero_mul,integral_zero,neg_zero] using
      integral_mul_pd' (contDiff_const (c := (1:ℝ))) ((contDiff_pi.mp hb j).of_le (by simp))
        (hk.of_isClosed_subset (isClosed_tsupport _) (hs j)) j
  · intro x hx
    exact Finset.sum_eq_zero fun j _ => image_eq_zero_of_notMem_tsupport fun h => hx (hd j h)

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {L' : Vector d × (κ → ℝ) → ℝ}
    {o : ι → Fin m} {r : ι → List (Fin d)} {o' : κ → Fin m} {r' : κ → List (Fin d)}
    {B : (Vector d → Vector m) → Vector d → Vector d}

/-- Densities equivalent up to the divergence of a local flux. The
two densities may use different derivative lists and different orders. -/
structure BoundaryEquivalent (L : Vector d × (ι → ℝ) → ℝ)
    (o : ι → Fin m) (r : ι → List (Fin d)) (L' : Vector d × (κ → ℝ) → ℝ)
    (o' : κ → Fin m) (r' : κ → List (Fin d))
    (B : (Vector d → Vector m) → Vector d → Vector d) : Prop where
  locality : LocalFlux B
  smooth : ∀ w, ContDiff ℝ ∞ w → ContDiff ℝ ∞ (B w)
  change : ∀ w, ContDiff ℝ ∞ w → ∀ x,
    L (x,fieldSlots o r w x) - L' (x,fieldSlots o' r' w x) = coordinateDivergence (B w) x

omit [DecidableEq ι] in
private theorem density_integrable (o : ι → Fin m) (r : ι → List (Fin d))
    (hL : ContDiff ℝ ∞ L) (hu : ContDiff ℝ ∞ u) (hk : IsCompact K) :
    IntegrableOn (fun x => L (x,fieldSlots o r u x)) K :=
  (hL.comp (f := fun x => (x,fieldSlots o r u x))
    (contDiff_id.prodMk (fieldSlots_smooth o r hu))).continuous.continuousOn.integrableOn_compact hk

theorem BoundaryEquivalent.first_variation (h : BoundaryEquivalent L o r L' o' r' B)
    (hL : ContDiff ℝ ∞ L) (hL' : ContDiff ℝ ∞ L')
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (hk : IsCompact K) (hc : ∀ a, tsupport (fun y => v y a) ⊆ K) :
    (∫ x, ∑ a, eulerField L o r u a x * v x a) =
      ∫ x, ∑ a, eulerField L' o' r' u a x * v x a := by
  let W := fun (t : ℝ) y => u y + t • v y
  have hw (t : ℝ) : ContDiff ℝ ∞ (W t) := by unfold W; fun_prop
  let A := fun (t : ℝ) x => L (x,fieldSlots o r (W t) x)
  let D := fun (t : ℝ) x => L' (x,fieldSlots o' r' (W t) x)
  have ha (t) : IntegrableOn (A t) K := density_integrable o r hL (hw t) hk
  have hd (t) : IntegrableOn (D t) K := density_integrable o' r' hL' (hw t) hk
  let F := fun t => (∫ x in K, A t x) - ∫ x in K, D t x
  have he (t : ℝ) : F t - F 0 = 0 := by
    let J := fun x => B (W t) x - B (W 0) x
    have hj (x) (hx : x ∉ K) : J x = 0 := by
      apply sub_eq_zero.mpr
      apply h.locality
      filter_upwards [hk.isClosed.isOpen_compl.mem_nhds hx] with y hy
      have hy' : v y = 0 := funext fun a =>
        image_eq_zero_of_notMem_tsupport (f := fun z => v z a) fun hn => hy (hc a hn)
      simp [W,hy']
    have hs := h.smooth (W t) (hw t)
    have hs' := h.smooth (W 0) (hw 0)
    unfold F
    rw [← integral_sub (ha t) (hd t),← integral_sub (ha 0) (hd 0),
      ← integral_sub (f := fun x => A t x - D t x) (g := fun x => A 0 x - D 0 x) ((ha t).sub (hd t)) ((ha 0).sub (hd 0))]
    refine Eq.trans ?_ (compact_flux_integral (B := J) (hs.sub hs') hk hj)
    apply setIntegral_congr_fun hk.measurableSet
    intro x _
    change (A t x - D t x) - (A 0 x - D 0 x) = coordinateDivergence J x
    unfold A D
    rw [h.change _ (hw t),h.change _ (hw 0)]
    unfold coordinateDivergence
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    exact (congrFun (partial_sub ((contDiff_pi.mp hs j).differentiable (by simp))
      ((contDiff_pi.mp hs' j).differentiable (by simp)) j) x).symm
  have hf : HasDerivAt F 0 0 := (hasDerivAt_const (0:ℝ) (F 0)).congr_of_eventuallyEq
    (Eventually.of_forall fun t => sub_eq_zero.mp (he t))
  exact sub_eq_zero.mp (((compact_action_derivative o r hL hu hv hk hc).sub
    (compact_action_derivative o' r' hL' hu hv hk hc)).unique hf)

/-- Adding a total divergence preserves the Euler expressions pointwise,
so the same characteristics and adjoint relations apply to both actions. -/
theorem BoundaryEquivalent.euler_eq (h : BoundaryEquivalent L o r L' o' r' B)
    (hL : ContDiff ℝ ∞ L) (hL' : ContDiff ℝ ∞ L') (hu : ContDiff ℝ ∞ u) :
    eulerField L o r u = eulerField L' o' r' u := by
  funext a x
  apply sub_eq_zero.mp
  have he := eulerField_smooth o r hL hu a
  have he' := eulerField_smooth o' r' hL' hu a
  refine eq_zero_on_of_integral (he.continuous.sub he'.continuous) isOpen_univ ?_ x (mem_univ x)
  intro f hf hc _
  let v : Vector d → Vector m := fun y => Pi.single a (f y)
  have hv : ContDiff ℝ ∞ v := by
    apply contDiff_pi.mpr
    intro i
    by_cases hi : i = a
    · simpa [v,hi] using hf
    · simp only [v,Pi.single_eq_of_ne hi]; exact contDiff_const
  have hs (i) : tsupport (fun y => v y i) ⊆ tsupport f := by
    by_cases hi : i = a
    · simp [v,hi]
    · simp [v,Pi.single_eq_of_ne hi]
  have hi := h.first_variation hL hL' hu hv hc hs
  have ha := integrable_mul_cs he.continuous hf.continuous hc
  have hb := integrable_mul_cs he'.continuous hf.continuous hc
  simp only [Pi.sub_apply,mul_comm (f _),sub_mul]
  rw [integral_sub ha hb]
  apply sub_eq_zero.mpr
  simpa [v,Pi.single_apply] using hi
end LeanSolid.Noether
