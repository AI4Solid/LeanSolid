import LeanSolid.Elastostatics.Sobolev.Variational
import LeanSolid.Math.HigherVariation
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Higher-order Noether identities on Cartesian domains

This formalizes the repeated integration-by-parts step in §2 of Noether (1918),
https://arxiv.org/abs/physics/0503066. Each term of an infinitesimal variation
can involve any finite ordered list of partial derivatives of a scalar parameter.
-/

open Filter MeasureTheory Set LeanSolid.Math LeanSolid.Elastostatics.Korn
open scoped ContDiff Topology

namespace LeanSolid.NoetherPrototype

variable {d : ℕ}

/-- Ordered coordinate derivatives acting on a scalar test function. -/
noncomputable abbrev testDerivative : List (Fin d) → (Vector d → ℝ) → Vector d → ℝ :=
  iteratedPartial

/-- Formal adjoint of an ordered list of coordinate derivatives. -/
noncomputable abbrev adjointDerivative : List (Fin d) → (Vector d → ℝ) → Vector d → ℝ :=
  formalAdjointPartial

private theorem support_testDerivative (js : List (Fin d))
    {f : Vector d → ℝ} (hf : HasCompactSupport f) :
    HasCompactSupport (testDerivative js f) := by
  induction js with
  | nil => exact hf
  | cons j js ih => exact hasCompactSupport_pd ih j

/-- Repeated integration by parts with compact support on the test function. -/
theorem integral_testDerivative_eq_adjoint (js : List (Fin d)) {A f : Vector d → ℝ}
    (hA : ContDiff ℝ ∞ A) (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    (∫ x, A x * testDerivative js f x) = ∫ x, adjointDerivative js A x * f x := by
  induction js generalizing A with
  | nil => rfl
  | cons j js ih =>
    change (∫ x, A x * partialDeriv (testDerivative js f) j x) =
      ∫ x, adjointDerivative js (fun y => -partialDeriv A j y) x * f x
    rw [integral_mul_pd' (hA.of_le (by simp))
      ((contDiff_iteratedPartial js hf).of_le (by simp)) (support_testDerivative js hfc) j]
    rw [← ih (contDiff_pd_of_le hA (by simp) j).neg]
    simp only [neg_mul, integral_neg]

/-- If a finite sum of differential terms in the integrated variation vanishes
for all smooth scalar test parameters compactly supported in an open set `U`,
the sum of its formal adjoint coefficients vanishes pointwise on `U`.
The coefficients are smooth on the ambient Cartesian space. -/
theorem higher_order_variation_identity {U : Set (Vector d)} (hU : IsOpen U)
    {ι : Type*} (terms : Finset ι) (directions : ι → List (Fin d))
    (A : ι → Vector d → ℝ) (hA : ∀ i ∈ terms, ContDiff ℝ ∞ (A i))
    (h : ∀ f : Vector d → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ U →
      (∫ x, ∑ i ∈ terms, A i x * testDerivative (directions i) f x) = 0) :
    ∀ x ∈ U, (∑ i ∈ terms, adjointDerivative (directions i) (A i) x) = 0 := by
  apply eq_zero_on_of_integral
    (continuous_finsetSum _ fun i hi => (contDiff_formalAdjointPartial _ (hA i hi)).continuous) hU
  intro f hf hfc hfU
  have hleft (i) (hi : i ∈ terms) :
      Integrable (fun x => f x * adjointDerivative (directions i) (A i) x) := by
    have hc := (contDiff_formalAdjointPartial (directions i) (hA i hi)).continuous
    simpa only [mul_comm] using integrable_mul_cs hc hf.continuous hfc
  have hright (i) (hi : i ∈ terms) :
      Integrable (fun x => A i x * testDerivative (directions i) f x) :=
    integrable_mul_cs (hA i hi).continuous (contDiff_iteratedPartial _ hf).continuous
      (support_testDerivative _ hfc)
  have hh := h f hf hfc hfU
  simp only [Finset.mul_sum]
  rw [integral_finsetSum _ hleft, ← hh, integral_finsetSum _ hright]
  apply Finset.sum_congr rfl
  intro i hi
  simpa only [mul_comm] using (integral_testDerivative_eq_adjoint (directions i)
    (hA i hi) hf hfc).symm

end LeanSolid.NoetherPrototype

#print axioms LeanSolid.NoetherPrototype.higher_order_variation_identity

namespace LeanSolid.NoetherPrototype

variable {d : ℕ}

/-- Partial derivative of the Lagrangian density with respect to jet slot `i`. -/
noncomputable def jetCoefficient {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : Vector d × (ι → ℝ) → ℝ) (z : Vector d → ι → ℝ) (i : ι) (x : Vector d) : ℝ :=
  fderiv ℝ L (x, z x) (0, Pi.single i 1)

private theorem smooth_jetCoefficient {ι : Type*} [Fintype ι] [DecidableEq ι]
    {L : Vector d × (ι → ℝ) → ℝ} {z : Vector d → ι → ℝ}
    (hL : ContDiff ℝ ∞ L) (hz : ContDiff ℝ ∞ z) (i : ι) :
    ContDiff ℝ ∞ (jetCoefficient L z i) :=
  ((hL.fderiv_right (by simp)).comp (contDiff_id.prodMk hz)).clm_apply contDiff_const

/-- First variation of the action on a compact Cartesian region for a smooth
Lagrangian depending on finitely many jet slots. The integral uses Lebesgue
measure and the affine variation of the slots is `z + ε • w`. -/
theorem hasDerivAt_jet_action {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Set (Vector d)) (hK : IsCompact K)
    (L : Vector d × (ι → ℝ) → ℝ) (hL : ContDiff ℝ ∞ L)
    (z w : Vector d → ι → ℝ) (hz : ContDiff ℝ ∞ z) (hw : ContDiff ℝ ∞ w) :
    HasDerivAt (fun ε : ℝ => ∫ x in K, L (x, z x + ε • w x))
      (∫ x in K, ∑ i, jetCoefficient L z i x * w x i) 0 := by
  let D (ε : ℝ) (x : Vector d) := L (x, z x + ε • w x)
  have hD : ContDiff ℝ 1 (Function.uncurry D) := by
    apply (hL.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).comp
    exact contDiff_snd.prodMk
      (((hz.of_le (by simp)).comp contDiff_snd).add
        (contDiff_fst.smul ((hw.of_le (by simp)).comp contDiff_snd)))
  have hAction := hasFDerivAt_integral_of_contDiffOn
    (f := D) (μ := volume) (x₀ := 0) (u := univ)
    univ_mem hK hK.measure_lt_top.ne subset_rfl hD.contDiffOn
  have hder (x : Vector d) :
      deriv (fun ε => D ε x) 0 = ∑ i, jetCoefficient L z i x * w x i := by
    have hp : HasDerivAt (fun ε : ℝ => (x, z x + ε • w x)) (0, w x) 0 := by
      have hlin : HasDerivAt (fun ε : ℝ => z x + ε • w x) (w x) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (w x)).const_add (z x)
      exact (hasDerivAt_const 0 x).prodMk hlin
    have h := (hL.differentiable (by simp) (x, z x)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hp
      (by simp)
    change HasDerivAt (fun ε => D ε x) _ 0 at h
    rw [h.deriv]
    let T := fderiv ℝ L (x, z x)
    have he : (0, w x) = ∑ i : ι, w x i • ((0 : Vector d), Pi.single i 1) := by
      apply Prod.ext
      · simp [Prod.fst_sum]
      · ext j
        simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply, mul_ite]
    change T (0, w x) = _
    rw [he, map_sum]
    simp only [map_smul, smul_eq_mul, jetCoefficient, T, mul_comm]
  have hi : IntegrableOn (fun x => fderiv ℝ (fun ε => D ε x) (0 : ℝ)) K := by
    have hDK : ContDiffOn ℝ 1 (Function.uncurry D) (univ ×ˢ K) := hD.contDiffOn
    have hc : ContinuousOn (fun x => fderiv ℝ (fun ε => D ε x) (0 : ℝ)) K :=
      (hDK.fderiv_left isOpen_univ (n := 0)).continuousOn.comp
        (continuous_const.prodMk continuous_id).continuousOn (fun x hx => ⟨mem_univ _, hx⟩)
    exact hc.integrableOn_compact hK
  have heval := (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).integral_comp_comm hi
  change (∫ x in K, deriv (fun ε => D ε x) 0) =
    (∫ x in K, fderiv ℝ (fun ε => D ε x) 0) 1 at heval
  have hd := hAction.hasDerivAt
  change HasDerivAt _ ((∫ x in K, fderiv ℝ (fun ε => D ε x) 0) 1) 0 at hd
  rw [← heval] at hd
  simpa only [D, hder] using hd

private theorem tsupport_testDerivative_subset (js : List (Fin d)) (f : Vector d → ℝ) :
    tsupport (testDerivative js f) ⊆ tsupport f := by
  induction js with
  | nil => exact subset_rfl
  | cons j js ih =>
    exact (tsupport_fderiv_apply_subset ℝ (Pi.single j 1)).trans ih

/-- The affine shift of each jet slot is the jet of the shifted field. -/
theorem testDerivative_affine (js : List (Fin d)) {u h : Vector d → ℝ}
    (hu : ContDiff ℝ ∞ u) (hh : ContDiff ℝ ∞ h) (ε : ℝ) :
    testDerivative js (fun x => u x + ε * h x) =
      fun x => testDerivative js u x + ε * testDerivative js h x := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    have du := (contDiff_iteratedPartial js hu).differentiable (by simp)
    have dh := (contDiff_iteratedPartial js hh).differentiable (by simp)
    change partialDeriv (testDerivative js (fun x => u x + ε * h x)) j = _
    rw [ih, partial_add du (dh.const_mul ε) j, partial_const_mul ε dh j]
    rfl

/-- A smooth Cartesian action invariant under the indicated affine field
variations satisfies the corresponding higher-order Noether identity.
`owner` and `jetDirs` specify the field and ordered derivatives for each
slot of the density. `symDirs` and `G` specify the derivatives and
coefficients of the scalar symmetry parameter. For each test parameter the
action is integrated on its compact topological support with Lebesgue measure. -/
theorem higher_order_noether_of_action_invariance
    {ι κ m : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {U : Set (Vector d)} (hU : IsOpen U)
    (L : Vector d × (ι → ℝ) → ℝ) (hL : ContDiff ℝ ∞ L)
    (u : m → Vector d → ℝ) (hu : ∀ a, ContDiff ℝ ∞ (u a))
    (owner : ι → m) (jetDirs : ι → List (Fin d)) (symDirs : κ → List (Fin d))
    (G : m → κ → Vector d → ℝ) (hG : ∀ a k, ContDiff ℝ ∞ (G a k))
    (hinv : ∀ f : Vector d → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ U →
      let z (x : Vector d) (i : ι) := testDerivative (jetDirs i) (u (owner i)) x
      let h (a : m) (x : Vector d) := ∑ k, G a k x * testDerivative (symDirs k) f x
      let w (x : Vector d) (i : ι) := testDerivative (jetDirs i) (h (owner i)) x
      ∀ᶠ ε : ℝ in 𝓝 0, (∫ x in tsupport f, L (x, z x + ε • w x)) =
        ∫ x in tsupport f, L (x, z x)) :
    ∀ x ∈ U,
      let z (y : Vector d) (i : ι) := testDerivative (jetDirs i) (u (owner i)) y
      (∑ p : ι × κ, adjointDerivative (symDirs p.2) (fun y =>
        adjointDerivative (jetDirs p.1) (jetCoefficient L z p.1) y *
          G (owner p.1) p.2 y) x) = 0 := by
  let z (x : Vector d) (i : ι) := testDerivative (jetDirs i) (u (owner i)) x
  let A (i : ι) := jetCoefficient L z i
  let E (i : ι) := adjointDerivative (jetDirs i) (A i)
  have hz : ContDiff ℝ ∞ z := contDiff_pi.mpr fun i => contDiff_iteratedPartial _ (hu _)
  have hA (i) : ContDiff ℝ ∞ (A i) := smooth_jetCoefficient hL hz i
  apply higher_order_variation_identity hU Finset.univ (fun p : ι × κ => symDirs p.2)
    (fun p x => E p.1 x * G (owner p.1) p.2 x)
    (fun p _ => (contDiff_formalAdjointPartial _ (hA p.1)).mul (hG _ _))
  intro f hf hfc hfU
  let h (a : m) (x : Vector d) := ∑ k, G a k x * testDerivative (symDirs k) f x
  let w (x : Vector d) (i : ι) := testDerivative (jetDirs i) (h (owner i)) x
  have hh (a) : ContDiff ℝ ∞ (h a) :=
    ContDiff.sum fun k _ => (hG a k).mul (contDiff_iteratedPartial _ hf)
  have hs (a) : tsupport (h a) ⊆ tsupport f := by
    apply closure_minimal _ isClosed_closure
    intro x hx
    by_contra hxf
    apply hx
    have hzero (k : κ) : testDerivative (symDirs k) f x = 0 :=
      image_eq_zero_of_notMem_tsupport fun hxk => hxf (tsupport_testDerivative_subset _ _ hxk)
    simp [h, hzero]
  have hhc (a) : HasCompactSupport (h a) :=
    hfc.of_isClosed_subset (isClosed_tsupport _) (hs a)
  have hw : ContDiff ℝ ∞ w := contDiff_pi.mpr fun i => contDiff_iteratedPartial _ (hh _)
  have hd := hasDerivAt_jet_action (tsupport f) hfc L hL z w hz hw
  have hi := hinv f hf hfc hfU
  have hzero : (∫ x in tsupport f, ∑ i, A i x * w x i) = 0 :=
    hd.unique ((hasDerivAt_const 0 (∫ x in tsupport f, L (x, z x))).congr_of_eventuallyEq hi)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero] at hzero
  · have hj (i : ι) : Integrable (fun x => A i x * w x i) :=
      integrable_mul_cs (hA i).continuous (contDiff_iteratedPartial _ (hh _)).continuous
        (support_testDerivative _ (hhc _))
    have he (i : ι) : Integrable (fun x => E i x * h (owner i) x) :=
      integrable_mul_cs (contDiff_formalAdjointPartial _ (hA i)).continuous (hh _).continuous (hhc _)
    rw [integral_finsetSum _ (fun i _ => hj i)] at hzero
    have hsums : (∑ i, ∫ x, A i x * w x i) = ∑ i, ∫ x, E i x * h (owner i) x := by
      apply Finset.sum_congr rfl
      intro i _
      exact integral_testDerivative_eq_adjoint _ (hA i) (hh _) (hhc _)
    rw [hsums, ← integral_finsetSum _ (fun i _ => he i)] at hzero
    refine (integral_congr_ae (Eventually.of_forall fun x => ?_)).trans hzero
    simp only [Fintype.sum_prod_type, h, Finset.mul_sum, mul_assoc]
  · intro x hx
    have hwi (i : ι) : w x i = 0 :=
      image_eq_zero_of_notMem_tsupport (f := fun y => w y i) fun hxw => hx ((hs _)
        (tsupport_testDerivative_subset _ _ hxw))
    simp [hwi]

end LeanSolid.NoetherPrototype

#print axioms LeanSolid.NoetherPrototype.higher_order_noether_of_action_invariance
