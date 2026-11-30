module

public import LeanSolid.AnalyticalMechanics.Definitions
public import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-! # Liouville's theorem for canonical Hamiltonian mechanics -/

@[expose] public section

namespace LeanSolid.AnalyticalMechanics

open LeanSolid.Math MeasureTheory
open scoped ContDiff Polynomial ENNReal

variable {n : ℕ}

/-- Canonical phase space, with position followed by momentum. -/
abbrev PhaseSpace (n : ℕ) := Vector n × Vector n

def phasePositionBasis (i : Fin n) : PhaseSpace n := (Pi.single i 1, 0)
def phaseMomentumBasis (i : Fin n) : PhaseSpace n := (0, Pi.single i 1)

/-- Canonical Hamiltonian vector field with components `(∂ₚ H, -∂q H)`. -/
noncomputable def hamiltonianVectorField (H : Hamiltonian n) (z : PhaseSpace n) :
    PhaseSpace n :=
  (fun i => fderiv ℝ (fun y : PhaseSpace n => H y.1 y.2) z (phaseMomentumBasis i),
   fun i => -fderiv ℝ (fun y : PhaseSpace n => H y.1 y.2) z (phasePositionBasis i))

/-- Sum of the diagonal derivatives of a vector field in canonical coordinates. -/
noncomputable def phaseDivergence (X : PhaseSpace n → PhaseSpace n) (z : PhaseSpace n) : ℝ :=
  ∑ i, (fderiv ℝ (fun y => (X y).1 i) z (phasePositionBasis i) +
    fderiv ℝ (fun y => (X y).2 i) z (phaseMomentumBasis i))

/-- The vector field agrees with the coordinate gradients in Hamilton's equations. -/
theorem hamiltonianVectorField_eq_gradients (H : Hamiltonian n) (z : PhaseSpace n)
    (hH : DifferentiableAt ℝ (fun y : PhaseSpace n => H y.1 y.2) z) :
    hamiltonianVectorField H z = (gradient (H z.1) z.2,
      -gradient (fun q => H q z.2) z.1) := by
  apply Prod.ext
  · funext i
    have h := hH.hasFDerivAt.comp z.2
      ((hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id (𝕜 := ℝ) z.2))
    exact (congrArg (fun D : Vector n →L[ℝ] ℝ => D (Pi.single i 1)) h.fderiv).symm
  · funext i
    have h := hH.hasFDerivAt.comp z.1
      ((hasFDerivAt_id (𝕜 := ℝ) z.1).prodMk (hasFDerivAt_const z.2 z.1))
    exact congrArg Neg.neg
      (congrArg (fun D : Vector n →L[ℝ] ℝ => D (Pi.single i 1)) h.fderiv).symm

/-- The mixed second derivatives of a twice continuously differentiable
Hamiltonian cancel pairwise in the phase-space divergence. -/
theorem phaseDivergence_hamiltonianVectorField (H : Hamiltonian n) (z : PhaseSpace n)
    (hH : ContDiffAt ℝ 2 (fun y : PhaseSpace n => H y.1 y.2) z) :
    phaseDivergence (hamiltonianVectorField H) z = 0 := by
  let f : PhaseSpace n → ℝ := fun y => H y.1 y.2
  have hD : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hH.fderiv_right (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiableAt one_ne_zero
  have hEval (v w : PhaseSpace n) :
      fderiv ℝ (fun y => fderiv ℝ f y v) z w = fderiv ℝ (fderiv ℝ f) z w v := by
    have hd := hD.hasFDerivAt.clm_apply (hasFDerivAt_const v z)
    simpa using congrArg (fun D : PhaseSpace n →L[ℝ] ℝ => D w) hd.fderiv
  have hSym : IsSymmSndFDerivAt ℝ f z := hH.isSymmSndFDerivAt (by simp)
  unfold phaseDivergence hamiltonianVectorField
  apply Finset.sum_eq_zero
  intro i _
  change fderiv ℝ (fun y => fderiv ℝ f y (phaseMomentumBasis i)) z (phasePositionBasis i) +
      fderiv ℝ (-(fun y => fderiv ℝ f y (phasePositionBasis i))) z (phaseMomentumBasis i) = 0
  rw [fderiv_neg, neg_apply, hEval, hEval,
    hSym (phasePositionBasis i) (phaseMomentumBasis i), add_neg_cancel]

private theorem matrix_det_evolution {ι : Type*} [Fintype ι] [DecidableEq ι]
    (J : ℝ → Matrix ι ι ℝ) (A : Matrix ι ι ℝ) (t : ℝ)
    (hJ : HasDerivAt (fun u i j => J u i j) (fun i j => (A * J t) i j) t) :
    HasDerivAt (fun u => (J u).det) (A.trace * (J t).det) t := by
  have hd : DifferentiableAt ℝ (fun M : ι → ι → ℝ => (Matrix.of M).det)
      (fun i j => J t i j) := by
    simp only [Matrix.det_apply, Matrix.of_apply]
    fun_prop
  let K : ℝ → Matrix ι ι ℝ := fun u => J t + (u - t) • (A * J t)
  have hk : K t = J t := by simp [K]
  have hK : HasDerivAt (fun u i j => K u i j) (fun i j => (A * J t) i j) t := by
    apply hasDerivAt_pi.mpr
    intro i
    apply hasDerivAt_pi.mpr
    intro j
    simpa only [K, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, one_mul, id_eq] using
      (((hasDerivAt_id t).sub_const t).mul_const ((A * J t) i j)).const_add (J t i j)
  have hp : HasDerivAt (fun u : ℝ => (1 + u • A).det) A.trace 0 := by
    let p := Matrix.det (1 + (Polynomial.X : ℝ[X]) • A.map Polynomial.C)
    have hc : p.derivative.eval 0 = A.trace := by
      rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]
      simpa [p] using Matrix.coeff_det_one_add_X_smul_one A
    rw [← hc]
    convert p.hasDerivAt 0 using 1
    funext u
    symm
    change (Polynomial.evalRingHom u) _ = _
    rw [RingHom.map_det]
    congr 1
    ext i j
    change Polynomial.eval u ((1 + (Polynomial.X : ℝ[X]) • A.map Polynomial.C) i j) =
      (1 + u • A) i j
    by_cases hij : i = j
    all_goals
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.one_apply,
        hij, ite_true, ite_false, smul_eq_mul, Polynomial.eval_add,
        Polynomial.eval_one, Polynomial.eval_zero, Polynomial.eval_mul, Polynomial.eval_X,
        Polynomial.eval_C]
  have he : (fun u => (K u).det) = fun u => (1 + (u - t) • A).det * (J t).det := by
    funext u
    rw [← Matrix.det_mul]
    congr 1
    simp [K, add_mul]
  have hv := hd.hasFDerivAt.comp_hasDerivAt_of_eq t hK (by simp [hk])
  have hh : HasDerivAt (fun u => (K u).det) (A.trace * (J t).det) t := by
    rw [he]
    have hp' : HasDerivAt (fun u : ℝ => (1 + (u - t) • A).det) A.trace t := by
      simpa [Function.comp_def] using
        hp.comp_of_eq t ((hasDerivAt_id t).sub_const t) (by simp)
    simpa [mul_comm] using hp'.mul_const (J t).det
  exact (hd.hasFDerivAt.comp_hasDerivAt t hJ).congr_deriv (hv.unique hh)

private theorem flow_direction_derivative (X : ℝ → PhaseSpace n → PhaseSpace n)
    (flow : ℝ → PhaseSpace n → PhaseSpace n) (I : Set ℝ) (U : Set (PhaseSpace n))
    (hU : IsOpen U)
    (hflow : ∀ t ∈ I, ∀ z ∈ U, HasDerivAt (fun u => flow u z) (X t (flow t z)) t)
    (t : ℝ) (ht : t ∈ I) (z : PhaseSpace n) (hz : z ∈ U)
    (hF : ContDiffAt ℝ 2 (fun p : ℝ × PhaseSpace n => flow p.1 p.2) (t,z))
    (hX : DifferentiableAt ℝ (X t) (flow t z)) (v : PhaseSpace n) :
    HasDerivAt (fun u => fderiv ℝ (flow u) z v)
      (fderiv ℝ (X t) (flow t z) (fderiv ℝ (flow t) z v)) t := by
  let F : ℝ × PhaseSpace n → PhaseSpace n := fun p => flow p.1 p.2
  let e : ℝ × PhaseSpace n := (1, 0)
  let w : ℝ × PhaseSpace n := (0, v)
  have hd : DifferentiableAt ℝ (fderiv ℝ F) (t,z) :=
    (hF.fderiv_right (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiableAt one_ne_zero
  have hEval (a : ℝ × PhaseSpace n) := hd.hasFDerivAt.clm_apply (hasFDerivAt_const a (t,z))
  have hFnear : ∀ᶠ p in nhds (t,z), DifferentiableAt ℝ F p := by
    exact (hF.eventually (by norm_num)).mono fun _ hp => hp.differentiableAt (by norm_num)
  have htPath (u : ℝ) (y : PhaseSpace n) : HasDerivAt (fun s : ℝ => (s,y)) e u := by
    exact HasDerivAt.prodMk (hasDerivAt_id u) (hasDerivAt_const u y)
  have hzPath (y : PhaseSpace n) : HasFDerivAt (fun x => (t,x))
      ((0 : PhaseSpace n →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ _)) y :=
    (hasFDerivAt_const t y).prodMk (hasFDerivAt_id (𝕜 := ℝ) y)
  have hspace : (fun u => fderiv ℝ (flow u) z v) =ᶠ[nhds t]
      (fun u => fderiv ℝ F (u,z) w) := by
    filter_upwards [(htPath t z).continuousAt hFnear] with u hu
    have hu' := hu.hasFDerivAt.comp z
      ((hasFDerivAt_const u z).prodMk (hasFDerivAt_id (𝕜 := ℝ) z))
    exact congrArg (fun D : PhaseSpace n →L[ℝ] PhaseSpace n => D v) hu'.fderiv
  have htime : (fun y => X t (flow t y)) =ᶠ[nhds z]
      (fun y => fderiv ℝ F (t,y) e) := by
    filter_upwards [hU.mem_nhds hz, (hzPath z).continuousAt hFnear] with y hy hFy
    change DifferentiableAt ℝ F (t,y) at hFy
    have hh := hFy.hasFDerivAt.comp_hasDerivAt t (htPath t y)
    exact (hflow t ht y hy).unique hh
  have hsp := (hEval w).comp_hasDerivAt t (htPath t z)
  have htm := ((hEval e).comp z (hzPath z)).congr_of_eventuallyEq htime
  have hchain := hX.hasFDerivAt.comp z
    ((hF.differentiableAt (by norm_num)).hasFDerivAt.comp z (hzPath z))
  have he := congrArg (fun D : PhaseSpace n →L[ℝ] PhaseSpace n => D v) (htm.unique hchain)
  have hslice := (hF.differentiableAt (by norm_num)).hasFDerivAt.comp z (hzPath z)
  have hsliceEq : fderiv ℝ (flow t) z v = fderiv ℝ F (t,z) w := by
    exact congrArg (fun D : PhaseSpace n →L[ℝ] PhaseSpace n => D v) hslice.fderiv
  have hsym : IsSymmSndFDerivAt ℝ F (t,z) := hF.isSymmSndFDerivAt (by simp)
  have hvalue : fderiv ℝ (fderiv ℝ F) (t,z) e w =
      fderiv ℝ (X t) (flow t z) (fderiv ℝ (flow t) z v) := by
    rw [hsym e w, hsliceEq]
    simpa [w, ContinuousLinearMap.comp_apply] using he
  have hsp' : HasDerivAt (fun u => fderiv ℝ F (u,z) w)
      (fderiv ℝ (fderiv ℝ F) (t,z) e w) t := by
    simpa [Function.comp_def] using hsp
  exact (hsp'.congr_of_eventuallyEq hspace).congr_deriv hvalue

private theorem volume_image_of_det_eq_one
    (μ : Measure (PhaseSpace n)) [Measure.IsAddHaarMeasure μ]
    {f : PhaseSpace n → PhaseSpace n} {s : Set (PhaseSpace n)}
    {D : PhaseSpace n → PhaseSpace n →L[ℝ] PhaseSpace n}
    (hs : MeasurableSet s) (hinj : Set.InjOn f s)
    (hD : ∀ z ∈ s, HasFDerivWithinAt f (D z) s z)
    (hdet : ∀ z ∈ s, (D z).det = 1) :
    μ (f '' s) = μ s := by
  rw [← lintegral_abs_det_fderiv_eq_addHaar_image μ hs hD hinj]
  calc
    _ = ∫⁻ _ in s, (1 : ℝ≥0∞) ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem hs] with z hz
      simp [hdet z hz]
    _ = _ := by simp

/-- A supplied Jacobian determinant equation implies phase volume preservation.
The Hamiltonian only needs to be locally `C²` along the supplied trajectories. -/
theorem hamiltonianFlow_volume_image_of_jacobian_equation (H : ℝ → Hamiltonian n)
    (μ : Measure (PhaseSpace n)) [Measure.IsAddHaarMeasure μ]
    (flow : ℝ → PhaseSpace n → PhaseSpace n)
    (D : ℝ → PhaseSpace n → PhaseSpace n →L[ℝ] PhaseSpace n)
    (hH : ∀ t z, ContDiffAt ℝ 2 (fun y : PhaseSpace n => H t y.1 y.2) (flow t z))
    (hD : ∀ t z, HasFDerivAt (flow t) (D t z) z)
    (hinit : flow 0 = id)
    (hJacobi : ∀ t z, HasDerivAt (fun s => (D s z).det)
      (phaseDivergence (hamiltonianVectorField (H t)) (flow t z) * (D t z).det) t)
    (t : ℝ) (s : Set (PhaseSpace n)) (hs : MeasurableSet s) (hinj : Set.InjOn (flow t) s) :
    μ (flow t '' s) = μ s := by
  have hone (u z) : (D u z).det = 1 := by
    have hz (v : ℝ) : HasDerivAt (fun w => (D w z).det) 0 v := by
      simpa [phaseDivergence_hamiltonianVectorField _ _ (hH v z)] using hJacobi v z
    have h0 := hD 0 z
    rw [hinit] at h0
    have he := h0.unique (hasFDerivAt_id (𝕜 := ℝ) z)
    rw [is_const_of_deriv_eq_zero (fun v => (hz v).differentiableAt) (fun v => (hz v).deriv) u 0,
      he]
    exact LinearMap.det_id
  exact volume_image_of_det_eq_one μ hs hinj
    (fun z _ => (hD t z).hasFDerivWithinAt) (fun z _ => hone t z)

/-- A canonical Hamiltonian flow preserves volume when its spatial Jacobian
satisfies the Liouville determinant equation. Time-dependent Hamiltonians are
allowed. The flow and its differentiability are supplied as hypotheses. -/
theorem hamiltonianFlow_volume_image (H : ℝ → Hamiltonian n)
    (μ : Measure (PhaseSpace n)) [Measure.IsAddHaarMeasure μ]
    (flow : ℝ → PhaseSpace n → PhaseSpace n)
    (D : ℝ → PhaseSpace n → PhaseSpace n →L[ℝ] PhaseSpace n)
    (hH : ∀ t z, ContDiffAt ℝ 2 (fun y : PhaseSpace n => H t y.1 y.2) z)
    (_hflow : ∀ t z, HasDerivAt (fun s => flow s z)
      (hamiltonianVectorField (H t) (flow t z)) t)
    (hD : ∀ t z, HasFDerivAt (flow t) (D t z) z)
    (hinit : flow 0 = id)
    (hJacobi : ∀ t z, HasDerivAt (fun s => (D s z).det)
      (phaseDivergence (hamiltonianVectorField (H t)) (flow t z) * (D t z).det) t)
    (t : ℝ) (s : Set (PhaseSpace n)) (hs : MeasurableSet s) (hinj : Set.InjOn (flow t) s) :
    μ (flow t '' s) = μ s :=
  hamiltonianFlow_volume_image_of_jacobian_equation H μ flow D
    (fun u z => hH u (flow u z)) hD hinit hJacobi t s hs hinj

/-- Liouville's theorem for a supplied smooth local Hamiltonian flow.
The measurable region lies in the open domain of initial conditions. -/
theorem localHamiltonianFlow_volume_image (H : ℝ → Hamiltonian n)
    (μ : Measure (PhaseSpace n)) [Measure.IsAddHaarMeasure μ]
    (flow : ℝ → PhaseSpace n → PhaseSpace n) (I : Set ℝ) (U : Set (PhaseSpace n))
    (hI : IsOpen I) (hIc : IsPreconnected I) (hU : IsOpen U)
    (h0 : (0 : ℝ) ∈ I) (hinit : Set.EqOn (flow 0) id U)
    (hH : ∀ t ∈ I, ∀ z ∈ U,
      ContDiffAt ℝ 2 (fun y : PhaseSpace n => H t y.1 y.2) (flow t z))
    (hF : ∀ t ∈ I, ∀ z ∈ U,
      ContDiffAt ℝ 2 (fun p : ℝ × PhaseSpace n => flow p.1 p.2) (t,z))
    (hflow : ∀ t ∈ I, ∀ z ∈ U, HasDerivAt (fun u => flow u z)
      (hamiltonianVectorField (H t) (flow t z)) t)
    (t : ℝ) (ht : t ∈ I) (s : Set (PhaseSpace n)) (hs : MeasurableSet s)
    (hsU : s ⊆ U) (hinj : Set.InjOn (flow t) s) :
    μ (flow t '' s) = μ s := by
  classical
  let b := (Pi.basisFun ℝ (Fin n)).prod (Pi.basisFun ℝ (Fin n))
  let D (u : ℝ) (z : PhaseSpace n) := fderiv ℝ (flow u) z
  have hD (u) (hu : u ∈ I) (z) (hz : z ∈ U) : HasFDerivAt (flow u) (D u z) z := by
    have hf := (hF u hu z hz).differentiableAt (by norm_num)
    exact (hf.comp z ((hasFDerivAt_const u z).prodMk
      (hasFDerivAt_id (𝕜 := ℝ) z)).differentiableAt).hasFDerivAt
  have hone (z) (hz : z ∈ U) : (D t z).det = 1 := by
    let J (u : ℝ) := LinearMap.toMatrix b b (D u z).toLinearMap
    have hzero (u) (hu : u ∈ I) : HasDerivAt (fun w => (J w).det) 0 u := by
      let X := hamiltonianVectorField (H u)
      let y := flow u z
      let A := fderiv ℝ X y
      let M := LinearMap.toMatrix b b A.toLinearMap
      have hH' := hH u hu z hz
      have hgrad : DifferentiableAt ℝ (fderiv ℝ (fun x : PhaseSpace n => H u x.1 x.2)) y :=
        (hH'.fderiv_right (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiableAt one_ne_zero
      have hX : DifferentiableAt ℝ X y := by
        unfold X hamiltonianVectorField
        apply DifferentiableAt.prodMk
        · exact differentiableAt_pi.mpr fun i =>
            hgrad.clm_apply (differentiableAt_const (phaseMomentumBasis i))
        · exact differentiableAt_pi.mpr fun i =>
            (hgrad.clm_apply (differentiableAt_const (phasePositionBasis i))).neg
      have htrace : M.trace = 0 := by
        rw [← phaseDivergence_hamiltonianVectorField (H u) y hH']
        have hq (i : Fin n) := (ContinuousLinearMap.proj (R := ℝ) i).hasFDerivAt.comp y
          hX.hasFDerivAt.fst
        have hp (i : Fin n) := (ContinuousLinearMap.proj (R := ℝ) i).hasFDerivAt.comp y
          hX.hasFDerivAt.snd
        simp only [M, b, Matrix.trace, Matrix.diag, Fintype.sum_sum_type,
          LinearMap.toMatrix_apply, Module.Basis.prod_repr_inl, Module.Basis.prod_repr_inr,
          Pi.basisFun_repr, Module.Basis.prod_apply, Sum.elim_inl, Sum.elim_inr,
          Function.comp_apply, LinearMap.inl_apply, LinearMap.inr_apply, Pi.basisFun_apply,
          ContinuousLinearMap.coe_coe, phaseDivergence, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        change (A (phasePositionBasis i)).1 i + (A (phaseMomentumBasis i)).2 i =
          fderiv ℝ (fun x => (X x).1 i) y (phasePositionBasis i) +
          fderiv ℝ (fun x => (X x).2 i) y (phaseMomentumBasis i)
        have eqQ : fderiv ℝ (fun x => (X x).1 i) y = _ := (hq i).fderiv
        have eqP : fderiv ℝ (fun x => (X x).2 i) y = _ := (hp i).fderiv
        rw [eqQ, eqP]
        rfl
      have hJ : HasDerivAt (fun w i j => J w i j) (fun i j => (M * J u) i j) u := by
        apply hasDerivAt_pi.mpr
        intro i
        apply hasDerivAt_pi.mpr
        intro j
        let c : PhaseSpace n →L[ℝ] ℝ := (b.coord i).toContinuousLinearMap
        have hh := flow_direction_derivative (fun v => hamiltonianVectorField (H v))
          flow I U hU hflow u hu z hz (hF u hu z hz) hX (b j)
        change HasDerivAt _ ((LinearMap.toMatrix b b A.toLinearMap *
          LinearMap.toMatrix b b (D u z).toLinearMap) i j) u
        rw [← LinearMap.toMatrix_comp b b b]
        simp only [J, LinearMap.toMatrix_apply]
        exact c.hasFDerivAt.comp_hasDerivAt u hh
      simpa [htrace] using matrix_det_evolution J M u hJ
    have hEq := hI.is_const_of_deriv_eq_zero hIc
      (fun u hu => (hzero u hu).differentiableAt.differentiableWithinAt)
      (fun u hu => (hzero u hu).deriv) ht h0
    have hinit' : (flow 0) =ᶠ[nhds z] id := by
      filter_upwards [hU.mem_nhds hz] with x hx
      exact hinit hx
    have hD0 := (hD 0 h0 z hz).unique ((hasFDerivAt_id (𝕜 := ℝ) z).congr_of_eventuallyEq hinit')
    calc
      (D t z).det = (J t).det := (LinearMap.det_toMatrix b _).symm
      _ = (J 0).det := hEq
      _ = 1 := by change (LinearMap.toMatrix b b (D 0 z).toLinearMap).det = 1
                  rw [LinearMap.det_toMatrix, hD0]
                  exact LinearMap.det_id
  exact volume_image_of_det_eq_one μ hs hinj
    (fun z hz => (hD t ht z (hsU hz)).hasFDerivWithinAt) (fun z hz => hone z (hsU hz))

end LeanSolid.AnalyticalMechanics
