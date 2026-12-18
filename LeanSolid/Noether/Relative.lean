module

public import LeanSolid.Noether.Inverse
import LeanSolid.Elastostatics.Sobolev.Variational
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FunProp

/-! Noether §5. Projectable point transformations and arbitrary vertical tests. -/
@[expose] public section
noncomputable section
open LeanSolid.Math LeanSolid.Elastostatics.Korn MeasureTheory Filter Set
open scoped ContDiff Topology
namespace LeanSolid.Noether

variable {d m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {L : Vector d × (ι → ℝ) → ℝ}
    {u v : Vector d → Vector m} {K : Set (Vector d)}

theorem path_action_derivative (o : ι → Fin m) (r : ι → List (Fin d))
    (hL : ContDiff ℝ ∞ L) (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (hk : IsCompact K) (hc : ∀ a, tsupport (fun y => v y a) ⊆ K)
    {U : ℝ × Vector d → Vector m} (hs : ContDiff ℝ ∞ U)
    (hz : ∀ y, U (0,y) = u y) (hh : ∀ y, HasDerivAt (fun t => U (t,y)) (v y) 0) :
    HasDerivAt (fun t : ℝ => ∫ x in K, pathDensity L o r U (t,x))
      (∫ x, ∑ a, eulerField L o r u a x * v x a) 0 := by
  have hw : ContDiff ℝ 1 (pathDensity L o r U) :=
    contDiff_iff_contDiffAt.mpr fun p => contDiffAt_higherOrderDensity_family L U o r
      (hL.of_le (by simp)) p hs.contDiffAt
  have hv' (y : Vector d) (a : Fin m) : deriv (fun t => U (t,y) a) 0 = v y a :=
    (hasDerivAt_pi.mp (hh y) a).deriv
  rw [← integrated_euler_pairing o r hL hu hv hk hc]
  apply hasDerivAt_pulledBackAction K hk (fun t x => pathDensity L o r U (t,x)) hw
  intro x
  have hd := hasDerivAt_higherOrderDensity_family_at L U o r 0 x hs.contDiffAt
    (hL.differentiable (by simp) _)
  dsimp only at hd
  simp_rw [hv',hz] at hd
  exact hd

/-- Fibre derivative of B along a Cartesian graph u at the original
coordinate x. It pushes a vertical test into the transformed fibre. -/
def verticalMap (B : Vector d × Vector m → Vector m) (u : Vector d → Vector m)
    (x : Vector d) : Vector m →L[ℝ] Vector m :=
  (fderiv ℝ B (x,u x)).comp (ContinuousLinearMap.inr ℝ (Vector d) (Vector m))

/-- Transformed graph over current coordinates y. The base equivalence
is independent of u and B uses values only. Smoothness is supplied separately. -/
def transform (A : Vector d ≃ Vector d) (B : Vector d × Vector m → Vector m)
    (u : Vector d → Vector m) (y : Vector d) := B (A.symm y,u (A.symm y))

/-- Absolute volume Jacobian at the original coordinate. The relative
law uses a smooth equivalence with smooth inverse. -/
def weight (A : Vector d ≃ Vector d) (x : Vector d) :=
  |(fderiv ℝ A x).det|

variable {A : Vector d ≃ Vector d} {B : Vector d × Vector m → Vector m}

/-- Equality of the two first variations for compact tests, pulled back
to the original coordinates. The fibre map need not be affine. -/
theorem relative_integral (o : ι → Fin m) (r : ι → List (Fin d))
    (hL : ContDiff ℝ ∞ L) (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (ha : ContDiff ℝ ∞ A) (hi : ContDiff ℝ ∞ A.symm) (hb : ContDiff ℝ ∞ B)
    (hk : IsCompact K) (hc : ∀ a, tsupport (fun y => v y a) ⊆ K)
    (hinv : ∀ w : Vector d → Vector m, ContDiff ℝ ∞ w →
      (∫ x in K, L (x,fieldSlots o r w x)) =
        ∫ y in A '' K, L (y,fieldSlots o r (transform A B w) y)) :
    (∫ x, ∑ a, eulerField L o r u a x * v x a) =
      ∫ x, weight A x * ∑ a, eulerField L o r (transform A B u) a (A x) *
        verticalMap B u x (v x) a := by
  let U := fun p : ℝ × Vector d => transform A B (fun x => u x + p.1 • v x) p.2
  let V := fun y => verticalMap B u (A.symm y) (v (A.symm y))
  have hs : ContDiff ℝ ∞ U := by unfold U transform; fun_prop
  have ht : ContDiff ℝ ∞ (transform A B u) := by unfold transform; fun_prop
  have hd : ContDiff ℝ ∞ (fderiv ℝ B) := hb.fderiv_right (by simp)
  have hw : ContDiff ℝ ∞ V := by
    change ContDiff ℝ ∞ (fun y => fderiv ℝ B (A.symm y,u (A.symm y)) (0,v (A.symm y)))
    fun_prop
  have hz (y) : U (0,y) = transform A B u y := by simp [U,transform]
  have hr (y) : HasDerivAt (fun t => U (t,y)) (V y) 0 := by
    let x := A.symm y
    have h : HasDerivAt (fun t : ℝ => (x,u x + t • v x)) (0,v x) 0 := by
      simpa using (hasDerivAt_const (0:ℝ) x).prodMk
        (((hasDerivAt_id' (0:ℝ)).smul_const (v x)).const_add (u x))
    have hp := ((hb.differentiable (by simp)) (x,u x + (0:ℝ) • v x)).hasFDerivAt.comp_hasDerivAt
      0 h
    simp only [zero_smul,add_zero] at hp
    exact hp
  have hk' := hk.image ha.continuous
  have hc' (a) : tsupport (fun y => V y a) ⊆ A '' K := by
    apply closure_minimal _ hk'.isClosed
    intro y hy
    by_contra hn
    have hy' : v (A.symm y) = 0 := funext fun i =>
      image_eq_zero_of_notMem_tsupport (f := fun x => v x i)
        fun hm => hn ⟨_,hc i hm,A.apply_symm_apply y⟩
    exact hy (by simp [V,hy'])
  have hh := path_action_derivative o r hL ht hw hk' hc' hs hz hr
  have he := compact_action_derivative o r hL hu hv hk hc
  have hg := he.unique (hh.congr_of_eventuallyEq (Eventually.of_forall fun t =>
    hinv (fun x => u x + t • v x) (by fun_prop)))
  rw [hg]
  have hu' : A '' univ = univ := image_univ.trans A.surjective.range_eq
  have hj := integral_image_eq_integral_abs_det_fderiv_smul (volume : Measure (Vector d)) (show MeasurableSet (univ : Set (Vector d)) from MeasurableSet.univ)
    (fun x _ => ((ha.differentiable (by simp)) x).hasFDerivAt.hasFDerivWithinAt)
    A.injective.injOn (fun y => ∑ a, eulerField L o r (transform A B u) a y * V y a)
  simpa [hu',V,weight,smul_eq_mul] using hj

/-- Relative invariance after localization. The final test vector is
arbitrary, with no residual boundary restriction. -/
theorem relative_euler (o : ι → Fin m) (r : ι → List (Fin d))
    (hL : ContDiff ℝ ∞ L) (hu : ContDiff ℝ ∞ u)
    (ha : ContDiff ℝ ∞ A) (hi : ContDiff ℝ ∞ A.symm) (hb : ContDiff ℝ ∞ B)
    (hinv : ∀ K : Set (Vector d), IsCompact K → ∀ w : Vector d → Vector m, ContDiff ℝ ∞ w →
      (∫ x in K, L (x,fieldSlots o r w x)) =
        ∫ y in A '' K, L (y,fieldSlots o r (transform A B w) y))
    (x : Vector d) (z : Vector m) :
    (∑ a, eulerField L o r u a x * z a) =
      weight A x * ∑ a, eulerField L o r (transform A B u) a (A x) *
        verticalMap B u x z a := by
  let P := fun y => ∑ a, eulerField L o r u a y * z a
  let Q := fun y => weight A y * ∑ a, eulerField L o r (transform A B u) a (A y) *
    verticalMap B u y z a
  have hp : Continuous P := continuous_finsetSum Finset.univ fun a _ =>
    (eulerField_smooth o r hL hu a).continuous.mul continuous_const
  have ht : ContDiff ℝ ∞ (transform A B u) := by unfold transform; fun_prop
  have hw : Continuous (weight A) :=
    (ContinuousLinearMap.continuous_det.comp (ha.fderiv_right (m := 0) (by simp)).continuous).abs
  have hd : Continuous (fderiv ℝ B) := (hb.fderiv_right (m := 0) (by simp)).continuous
  have hv : Continuous (fun y => verticalMap B u y z) := by
    change Continuous (fun y => fderiv ℝ B (y,u y) (0,z))
    fun_prop
  have hq : Continuous Q := hw.mul (continuous_finsetSum Finset.univ fun a _ =>
    ((eulerField_smooth o r hL ht a).continuous.comp ha.continuous).mul
      (continuous_pi_iff.mp hv a))
  change P x = Q x
  apply sub_eq_zero.mp
  refine eq_zero_on_of_integral (hp.sub hq) isOpen_univ ?_ x (mem_univ x)
  intro f hf hc _
  have hs (a : Fin m) : tsupport (fun y => (f y • z) a) ⊆ tsupport f := by
    apply closure_mono
    intro y hy
    exact fun h => hy (by simp [show f y = 0 from h])
  have he := relative_integral (v := fun y => f y • z) o r hL hu (hf.smul contDiff_const) ha hi hb hc hs (hinv _ hc)
  have h₁ := integrable_mul_cs hp hf.continuous hc
  have h₂ := integrable_mul_cs hq hf.continuous hc
  simp only [Pi.sub_apply,mul_comm (f _),sub_mul]
  rw [integral_sub h₁ h₂]
  apply sub_eq_zero.mpr
  simpa only [P,Q,map_smul,Pi.smul_apply,smul_eq_mul,mul_assoc,mul_left_comm,mul_comm,
    Finset.mul_sum,Finset.sum_mul] using he

end LeanSolid.Noether
