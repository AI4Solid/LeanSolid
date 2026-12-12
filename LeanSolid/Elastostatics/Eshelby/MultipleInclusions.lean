module

public import LeanSolid.Elastostatics.Eshelby.InhomogeneousEnergy
public import LeanSolid.Elastostatics.Eshelby.InhomogeneousFields
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Interaction residual for finitely many ellipsoidal inclusions -/

@[expose] public section

namespace LeanSolid.Elastostatics.Eshelby

open LeanSolid.Math Sobolev MeasureTheory Filter
open scoped Topology

/-- The constitutive contrast supported on one ellipsoid. -/
noncomputable def inclusionLameContrast (e : Ellipsoid) (lam₀ mu₀ lam₁ mu₁ : ℝ) :
    G 3 →L[ℝ] G 3 →L[ℝ] ℝ :=
  bodyLameForm e.isOpen_interior e.isBounded_interior
      (continuousOn_const (c := lam₁)) (continuousOn_const (c := mu₁)) -
    bodyLameForm e.isOpen_interior e.isBounded_interior
      (continuousOn_const (c := lam₀)) (continuousOn_const (c := mu₀))

/-- Superposition of isolated equilibria has a residual consisting of
each inclusion's stiffness contrast acting on the other inclusions'
displacement fields. -/
theorem sum_isolatedInclusion_residual {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : ι → Ellipsoid) (lam₀ mu₀ : ℝ) (lam mu : ι → ℝ)
    (remote : Tensor 3) (U : ι → G 3) (V : G 3)
    (hu : ∀ i, inhomogeneousLameForm (e i) lam₀ mu₀ (lam i) (mu i) (U i) V =
      inhomogeneousLoad (e i) lam₀ mu₀ (lam i) (mu i) remote 0 V) :
    ((lameForm strain div mu₀ lam₀ + ∑ i, inclusionLameContrast (e i) lam₀ mu₀ (lam i) (mu i)) :
        G 3 →L[ℝ] G 3 →L[ℝ] ℝ)
        (∑ j, U j) V -
      ∑ i, inhomogeneousLoad (e i) lam₀ mu₀ (lam i) (mu i) remote 0 V =
    ∑ i, ∑ j ∈ Finset.univ.erase i, inclusionLameContrast (e i) lam₀ mu₀ (lam i) (mu i) (U j) V := by
  let B : G 3 →L[ℝ] G 3 →L[ℝ] ℝ := lameForm strain div mu₀ lam₀
  let K (i : ι) := inclusionLameContrast (e i) lam₀ mu₀ (lam i) (mu i)
  have he (i : ι) : inhomogeneousLoad (e i) lam₀ mu₀ (lam i) (mu i) remote 0 V =
      B (U i) V + K i (U i) V := (hu i).symm
  change (B + ∑ i, K i) (∑ j, U j) V -
    ∑ i, inhomogeneousLoad (e i) lam₀ mu₀ (lam i) (mu i) remote 0 V =
      ∑ i, ∑ j ∈ Finset.univ.erase i, K i (U j) V
  simp only [he, add_apply, sum_apply, map_sum, Finset.sum_add_distrib]
  have hcomm : (∑ j, ∑ i, K i (U j) V) = ∑ i, ∑ j, K i (U j) V := Finset.sum_comm
  rw [hcomm, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_erase_add Finset.univ (fun j => K i (U j) V) (Finset.mem_univ i),
    add_sub_cancel_right]

/-- A residual bounded in the strain norm controls the strain error,
without needing a Poincaré constant for the body. -/
theorem strain_error_le_of_work_residual (B : G 3 →L[ℝ] G 3 →L[ℝ] ℝ)
    (L : G 3 →L[ℝ] ℝ) (N : Submodule ℝ (G 3)) (U W : G 3)
    (hU : U ∈ N) (hW : W ∈ N) (c η : ℝ) (hc : 0 < c) (hη : 0 ≤ η)
    (hcoercive : ∀ V ∈ N, c * ‖strain V‖ ^ 2 ≤ B V V)
    (hEq : ∀ V ∈ N, B U V = L V)
    (hres : ∀ V ∈ N, |B W V - L V| ≤ η * ‖strain V‖) :
    ‖strain (W - U)‖ ≤ η / c := by
  let E := W - U
  have hE : E ∈ N := N.sub_mem hW hU
  have he : B E E = B W E - L E := by
    change B (W - U) E = _
    rw [map_sub B W U, sub_apply, hEq E hE]
  have hb : c * ‖strain E‖ ^ 2 ≤ η * ‖strain E‖ :=
    (hcoercive E hE).trans (he ▸ ((le_abs_self _).trans (hres E hE)))
  change ‖strain E‖ ≤ η / c
  rw [le_div_iff₀ hc]
  by_contra! hn
  have hpos : 0 < ‖strain E‖ := by
    by_contra! h
    have hz := le_antisymm h (norm_nonneg _)
    simp [hz, not_lt.mpr hη] at hn
  have hmul := mul_lt_mul_of_pos_right hn hpos
  nlinarith [hb, hmul]

/-- A moving region of uniformly bounded radius eventually leaves every
fixed point when its centre escapes to infinity. -/
theorem eventually_notMem_moving_region (s : ℝ → Set (Vector 3)) (z : ℝ → Vector 3) (R : ℝ)
    (hs : ∀ t, s t ⊆ Metric.ball (z t) R)
    (hz : Tendsto (fun t => ‖z t‖) atTop atTop) (x : Vector 3) :
    ∀ᶠ t in atTop, x ∉ s t := by
  filter_upwards [hz.eventually (eventually_gt_atTop (R + ‖x‖))] with t ht
  intro hx
  have hdist : dist x (z t) < R := hs t hx
  have htri := dist_triangle (z t) x 0
  rw [dist_zero_right, dist_zero_right, dist_comm (z t) x] at htri
  linarith

/-- The local squared strain integral of a fixed finite-energy field
vanishes on regions escaping to infinity. This controls a separated
inclusion in coordinates fixed to the source of the strain. -/
theorem tendsto_strain_sq_integral_moving_region
    (s : ℝ → Set (Vector 3)) (z : ℝ → Vector 3) (R : ℝ)
    (hm : ∀ t, MeasurableSet (s t)) (hs : ∀ t, s t ⊆ Metric.ball (z t) R)
    (hz : Tendsto (fun t => ‖z t‖) atTop atTop) (U : G 3) :
    Tendsto (fun t => ∫ x in s t, ∑ i, ∑ j, strain U i j x ^ 2) atTop (𝓝 0) := by
  let f (x : Vector 3) := ∑ i, ∑ j, strain U i j x ^ 2
  have hf : Integrable f :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      (memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable (strain U i j))).mp (Lp.memLp _)
  have hpos (x : Vector 3) : 0 ≤ f x :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have h := tendsto_integral_filter_of_dominated_convergence
    (μ := volume) (l := atTop) (F := fun t => (s t).indicator f) (f := fun _ => (0 : ℝ)) f
    (Eventually.of_forall fun t => (hf.indicator (hm t)).aestronglyMeasurable)
    (Eventually.of_forall fun t => Eventually.of_forall fun x => by
      by_cases hx : x ∈ s t
      · rw [Set.indicator_of_mem hx, Real.norm_of_nonneg (hpos x)]
      · rw [Set.indicator_of_notMem hx, norm_zero]
        exact hpos x)
    hf (Eventually.of_forall fun x => by
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_notMem_moving_region s z R hs hz x] with t ht
      rw [Set.indicator_of_notMem ht])
  simpa only [integral_indicator (hm _), integral_zero] using h

/-- Cauchy–Schwarz with the source norm restricted to the interaction
region and the test norm taken over the whole space. -/
theorem abs_integral_mul_L2_le (s : Set (Vector 3)) (f g : L2 3) :
    |∫ x in s, f x * g x| ≤ Real.sqrt (∫ x in s, f x ^ 2) * ‖g‖ := by
  have hf : MemLp (fun x => f x) 2 (volume.restrict s) :=
    (Lp.memLp f).mono_measure Measure.restrict_le_self
  have hg : MemLp (fun x => g x) 2 (volume.restrict s) :=
    (Lp.memLp g).mono_measure Measure.restrict_le_self
  have hh := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
    (show MemLp (fun x => f x) (ENNReal.ofReal 2) (volume.restrict s) by simpa using hf)
    (show MemLp (fun x => g x) (ENNReal.ofReal 2) (volume.restrict s) by simpa using hg)
  have hh' : (∫ x in s, ‖f x‖ * ‖g x‖) ≤
      Real.sqrt (∫ x in s, f x ^ 2) * Real.sqrt (∫ x in s, g x ^ 2) := by
    simpa only [Real.rpow_two, Real.norm_eq_abs, sq_abs, Real.sqrt_eq_rpow] using hh
  have hsq : Integrable (fun x => g x ^ 2) :=
    (memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable g)).mp (Lp.memLp g)
  have hnorm : (∫ x, g x ^ 2) = ‖g‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simp only [Real.inner_apply, pow_two]
  have hg₀ : Real.sqrt (∫ x in s, g x ^ 2) ≤ ‖g‖ := by
    rw [← Real.sqrt_sq (norm_nonneg g), ← hnorm]
    exact Real.sqrt_le_sqrt (integral_mono_measure Measure.restrict_le_self
      (Eventually.of_forall fun _ => sq_nonneg _) hsq)
  calc
    _ ≤ ∫ x in s, ‖f x‖ * ‖g x‖ := by
      simpa only [Real.norm_eq_abs, abs_mul] using
        (norm_integral_le_integral_norm (f := fun x => f x * g x) (μ := volume.restrict s))
    _ ≤ _ := hh'.trans (mul_le_mul_of_nonneg_left hg₀ (Real.sqrt_nonneg _))

/-- A moving interaction region contributes a strain-product integral
that is small uniformly in the test graph, relative to its strain norm. -/
theorem eventually_localStrainProduct_le_of_tail
    (s : ℝ → Set (Vector 3)) (U : ℝ → G 3)
    (htail : Tendsto (fun t => ∫ x in s t, ∑ i, ∑ j, strain (U t) i j x ^ 2) atTop (𝓝 0))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ t in atTop, ∀ (V : G 3) (i j k l : Fin 3),
      |∫ x in s t, strain (U t) i j x * strain V k l x| ≤ ε * ‖strain V‖ := by
  let F (t : ℝ) := ∫ x in s t, ∑ i, ∑ j, strain (U t) i j x ^ 2
  have hroot : Tendsto (fun t => Real.sqrt (F t)) atTop (𝓝 0) := by
    have h : Tendsto (fun t => Real.sqrt (F t)) atTop (𝓝 (Real.sqrt 0)) :=
      Real.continuous_sqrt.continuousAt.tendsto.comp htail
    rwa [Real.sqrt_zero] at h
  filter_upwards [Metric.tendsto_nhds.mp hroot ε hε] with t ht'
  have he : Real.sqrt (F t) ≤ ε := by
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (Real.sqrt_nonneg _)] using ht'.le
  intro V i j k l
  have hint (a b : Fin 3) : Integrable (fun x => strain (U t) a b x ^ 2) :=
    (memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable _)).mp (Lp.memLp _)
  have hi : (∫ x in s t, strain (U t) i j x ^ 2) ≤ F t :=
    integral_mono (hint i j).integrableOn
      (integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hint a b).integrableOn
      (fun x => (Finset.single_le_sum (fun b _ => sq_nonneg (strain (U t) i b x))
        (Finset.mem_univ j)).trans
        (Finset.single_le_sum
          (fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg (strain (U t) a b x)) (Finset.mem_univ i)))
  have hv : ‖strain V k l‖ ≤ ‖strain V‖ := by
    have h₁ := PiLp.norm_apply_le (strain V) k
    have h₂ := PiLp.norm_apply_le ((strain V).ofLp k) l
    exact h₂.trans h₁
  exact (abs_integral_mul_L2_le (s t) (strain (U t) i j) (strain V k l)).trans
    (mul_le_mul ((Real.sqrt_le_sqrt hi).trans he) hv (norm_nonneg _) hε.le)

theorem eventually_localStrainProduct_le
    (s : ℝ → Set (Vector 3)) (z : ℝ → Vector 3) (R : ℝ)
    (hm : ∀ t, MeasurableSet (s t)) (hs : ∀ t, s t ⊆ Metric.ball (z t) R)
    (hz : Tendsto (fun t => ‖z t‖) atTop atTop) (U : G 3)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ t in atTop, ∀ (V : G 3) (i j k l : Fin 3),
      |∫ x in s t, strain U i j x * strain V k l x| ≤ ε * ‖strain V‖ :=
  eventually_localStrainProduct_le_of_tail s (fun _ => U)
    (tendsto_strain_sq_integral_moving_region s z R hm hs hz U) ε hε

private theorem integral_localStressWork_eq_components (s : Set (Vector 3))
    (lam mu : ℝ) (U V : G 3) :
    (∫ x in s, contract (LinearElasticity.stress lam mu (weakStrainTensor U x))
      (weakStrainTensor V x)) =
      lam * (∑ i, ∑ j, ∫ x in s, strain U i i x * strain V j j x) +
        (2 * mu) * (∑ i, ∑ j, ∫ x in s, strain U i j x * strain V i j x) := by
  have hp (i j k l : Fin 3) : Integrable (fun x => strain U i j x * strain V k l x) :=
    (Lp.memLp _).integrable_mul (Lp.memLp _)
  have he (x : Vector 3) :
      contract (LinearElasticity.stress lam mu (weakStrainTensor U x)) (weakStrainTensor V x) =
        lam * (∑ i, ∑ j, strain U i i x * strain V j j x) +
          (2 * mu) * (∑ i, ∑ j, strain U i j x * strain V i j x) := by
    rw [LinearElasticity.stress, contract_add_left, contract_smul_left, contract_smul_left,
      contract_one_left]
    simp only [Matrix.trace, Matrix.diag_apply, weakStrainTensor, Matrix.of_apply, contract]
    rw [mul_assoc, Finset.sum_mul_sum]
  simp_rw [he]
  rw [integral_add
    ((integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hp i i j j).const_mul _).integrableOn
    ((integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hp i j i j).const_mul _).integrableOn,
    integral_const_mul, integral_const_mul,
    integral_finsetSum _ (fun i _ => (integrable_finsetSum _ fun j _ => hp i i j j).integrableOn),
    integral_finsetSum _ (fun i _ => (integrable_finsetSum _ fun j _ => hp i j i j).integrableOn)]
  simp_rw [integral_finsetSum _ (fun j _ => (hp _ _ j _).integrableOn)]
  simp_rw [integral_finsetSum _ (fun j _ => (hp _ j _ j).integrableOn)]

/-- The full local Lamé virtual work is small uniformly relative to the
test strain norm when the interaction region escapes a fixed source. -/
theorem eventually_localStressWork_le_of_tail
    (s : ℝ → Set (Vector 3)) (lam mu : ℝ) (U : ℝ → G 3)
    (htail : Tendsto (fun t => ∫ x in s t, ∑ i, ∑ j, strain (U t) i j x ^ 2) atTop (𝓝 0))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ t in atTop, ∀ V : G 3,
      |∫ x in s t, contract (LinearElasticity.stress lam mu (weakStrainTensor (U t) x))
        (weakStrainTensor V x)| ≤ ε * ‖strain V‖ := by
  let C := 9 * (|lam| + |2 * mu|) + 1
  have hC : 0 < C := by dsimp [C]; positivity
  let δ := ε / C
  have hδ : 0 < δ := div_pos hε hC
  filter_upwards [eventually_localStrainProduct_le_of_tail s U htail δ hδ] with t ht
  intro V
  have hsum (f : Fin 3 → Fin 3 → ℝ) (hf : ∀ i j, |f i j| ≤ δ * ‖strain V‖) :
      |∑ i, ∑ j, f i j| ≤ 9 * (δ * ‖strain V‖) := by
    calc
      _ ≤ ∑ i, ∑ j, |f i j| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ _i : Fin 3, ∑ _j : Fin 3, δ * ‖strain V‖ :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hf i j
      _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]; ring
  rw [integral_localStressWork_eq_components]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have h₁ := mul_le_mul_of_nonneg_left (hsum _ (fun i j => ht V i i j j)) (abs_nonneg lam)
  have h₂ := mul_le_mul_of_nonneg_left (hsum _ (fun i j => ht V i j i j)) (abs_nonneg (2 * mu))
  refine (add_le_add h₁ h₂).trans ?_
  have hd : C * δ = ε := by dsimp [δ]; field_simp
  have hrest : 0 ≤ δ * ‖strain V‖ := mul_nonneg hδ.le (norm_nonneg _)
  calc
    _ = C * δ * ‖strain V‖ - δ * ‖strain V‖ := by dsimp [C]; ring
    _ ≤ _ := by rw [hd]; exact sub_le_self _ hrest

theorem eventually_localStressWork_le
    (s : ℝ → Set (Vector 3)) (z : ℝ → Vector 3) (R : ℝ)
    (hm : ∀ t, MeasurableSet (s t)) (hs : ∀ t, s t ⊆ Metric.ball (z t) R)
    (hz : Tendsto (fun t => ‖z t‖) atTop atTop) (lam mu : ℝ) (U : G 3)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ t in atTop, ∀ V : G 3,
      |∫ x in s t, contract (LinearElasticity.stress lam mu (weakStrainTensor U x))
        (weakStrainTensor V x)| ≤ ε * ‖strain V‖ :=
  eventually_localStressWork_le_of_tail s lam mu (fun _ => U)
    (tendsto_strain_sq_integral_moving_region s z R hm hs hz U) ε hε

/-- The entire stiffness contrast on a receding ellipsoid has vanishing
virtual work relative to the whole-space test strain norm. -/
theorem eventually_inclusionLameContrast_le
    (e : ℝ → Ellipsoid) (z : ℝ → Vector 3) (R : ℝ)
    (hs : ∀ t, (e t).interior ⊆ Metric.ball (z t) R)
    (hz : Tendsto (fun t => ‖z t‖) atTop atTop)
    (lam₀ mu₀ lam₁ mu₁ : ℝ) (U : G 3) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ t in atTop, ∀ V : G 3,
      |inclusionLameContrast (e t) lam₀ mu₀ lam₁ mu₁ U V| ≤ ε * ‖strain V‖ := by
  have h₀ := eventually_localStressWork_le (fun t => (e t).interior) z R
    (fun t => (e t).isOpen_interior.measurableSet) hs hz lam₀ mu₀ U (ε / 2) (by positivity)
  have h₁ := eventually_localStressWork_le (fun t => (e t).interior) z R
    (fun t => (e t).isOpen_interior.measurableSet) hs hz lam₁ mu₁ U (ε / 2) (by positivity)
  filter_upwards [h₀, h₁] with t ht₀ ht₁
  intro V
  simp only [inclusionLameContrast, sub_apply, bodyLameForm_eq_interiorStressWork]
  exact (abs_sub _ _).trans ((add_le_add (ht₁ V) (ht₀ V)).trans_eq (by ring))

/-- Translate an ellipsoid while retaining its principal semiaxes. -/
def Ellipsoid.translate (e : Ellipsoid) (a : Vector 3) : Ellipsoid :=
  { e with center := e.center + a }

@[simp]
theorem Ellipsoid.normalized_translate (e : Ellipsoid) (a x : Vector 3) :
    (e.translate a).normalized x = e.normalized (x - a) := by
  funext i
  simp only [Ellipsoid.translate, Ellipsoid.normalized, Pi.add_apply, Pi.sub_apply]
  rw [sub_add_eq_sub_sub, sub_right_comm]

/-- Translating the centre changes the interior through the same
translation, leaving the principal strain response unchanged. -/
theorem Ellipsoid.interior_translate (e : Ellipsoid) (a : Vector 3) :
    (e.translate a).interior = (fun x => x - a) ⁻¹' e.interior := by
  ext x
  simp [Ellipsoid.interior]

@[simp]
theorem angularEshelby_translate (e : Ellipsoid) (a : Vector 3) (lam mu : ℝ) :
    angularEshelby (e.translate a) lam mu = angularEshelby e lam mu := rfl

/-- The explicit isolated displacement is covariant under translation. -/
theorem angularDisplacement_translate (e : Ellipsoid) (a : Vector 3) (lam mu : ℝ) (τ : Tensor 3) :
    angularDisplacement (e.translate a) lam mu τ =
      fun x => angularDisplacement e lam mu τ (x - a) := by
  funext x j
  have h (θ φ : ℝ) : angularResponse (e.translate a) lam mu τ θ φ j =
      angularResponse e lam mu τ θ φ j := rfl
  simp only [angularDisplacement, Ellipsoid.projection, Ellipsoid.normalized_translate, h]

/-- The classical strain representative is translated along with the
isolated displacement. -/
theorem strainField_angularDisplacement_translate (e : Ellipsoid)
    (a : Vector 3) (lam mu : ℝ) (τ : Tensor 3) (x : Vector 3) :
    LinearElasticity.strainField (angularDisplacement (e.translate a) lam mu τ) x =
      LinearElasticity.strainField (angularDisplacement e lam mu τ) (x - a) := by
  rw [angularDisplacement_translate]
  ext i j
  simp only [LinearElasticity.strainField_apply, partialDeriv]
  have hd (k : Fin 3) := fderiv_comp_sub (𝕜 := ℝ)
    (f := fun y : Vector 3 => angularDisplacement e lam mu τ y k) (x := x) a
  rw [hd i, hd j]

/-- On the exterior of a translated inclusion, its weak Fourier strain
agrees almost everywhere with the translated classical strain of the
original inclusion. -/
theorem weakStrainTensor_fourier_translate_exterior (e : Ellipsoid) (a : Vector 3)
    (lam mu : ℝ) (hμ : 0 < mu) (hb : 0 < 3 * lam + 2 * mu) (Q : symmetricTensors) :
    let U := fourierEigenstrainDisplacement (e.translate a) lam mu Q hμ.ne' (by linarith)
    weakStrainTensor U =ᵐ[volume.restrict {x | 1 < (cartesianPolarCoordinates (e.translate a) x).1}]
      fun x => LinearElasticity.strainField
        (angularDisplacement e lam mu (LinearElasticity.stress lam mu Q)) (x - a) := by
  intro U
  let e' := e.translate a
  have hm : MatchesInteriorStress e' lam mu lam mu 0 Q Q := rfl
  have he := isInhomogeneousEquilibrium_of_matchesInteriorStress e' lam mu lam mu
    0 Q Q Q.property hμ hb hm
  filter_upwards [inhomogeneousTotalStrain_exterior_ae e' lam mu lam mu hμ hb hμ hb
    0 Q Q hm U he] with x hx
  rw [inhomogeneousTotalStrain, zero_add, zero_add,
    strainField_angularDisplacement_translate] at hx
  exact hx

/-- Translating both the isolated source and an exterior observation
region preserves the squared weak strain integrated over that region. -/
theorem integral_weakStrainSq_translate_exterior (e : Ellipsoid) (a : Vector 3)
    (lam mu : ℝ) (hμ : 0 < mu) (hb : 0 < 3 * lam + 2 * mu) (Q : symmetricTensors)
    (s : Set (Vector 3)) (hs : s ⊆ {x | 1 < (cartesianPolarCoordinates e x).1}) :
    let U := fourierEigenstrainDisplacement e lam mu Q hμ.ne' (by linarith)
    let V := fourierEigenstrainDisplacement (e.translate a) lam mu Q hμ.ne' (by linarith)
    (∫ x in (fun y => y - a) ⁻¹' s, ∑ i, ∑ j, strain V i j x ^ 2) =
      ∫ x in s, ∑ i, ∑ j, strain U i j x ^ 2 := by
  intro U V
  let A := LinearElasticity.strainField (angularDisplacement e lam mu (LinearElasticity.stress lam mu Q))
  let f (x : Vector 3) := ∑ i, ∑ j, A x i j ^ 2
  have he₀ : e.translate 0 = e := by cases e; simp [Ellipsoid.translate]
  have hU : weakStrainTensor U =ᵐ[volume.restrict s] A := by
    apply ae_restrict_of_ae_restrict_of_subset hs
    have h := weakStrainTensor_fourier_translate_exterior e 0 lam mu hμ hb Q
    dsimp only at h
    simp only [he₀, sub_zero] at h
    exact h
  have hsub : (fun y => y - a) ⁻¹' s ⊆ {x | 1 < (cartesianPolarCoordinates (e.translate a) x).1} := by
    intro x hx
    have hx' := hs hx
    change 1 < ‖normalizedEuclidean e (x - a)‖ at hx'
    change 1 < ‖normalizedEuclidean (e.translate a) x‖
    simpa only [normalizedEuclidean, Ellipsoid.normalized_translate] using hx'
  have hV := ae_restrict_of_ae_restrict_of_subset hsub
    (weakStrainTensor_fourier_translate_exterior e a lam mu hμ hb Q)
  have hm : MeasurePreserving (fun x : Vector 3 => x - a) volume volume := by
    simpa only [sub_eq_add_neg] using measurePreserving_add_right volume (-a)
  have hb' : MeasurableEmbedding (fun x : Vector 3 => x - a) :=
    (Homeomorph.subRight a).toMeasurableEquiv.measurableEmbedding
  calc
    _ = ∫ x in (fun y => y - a) ⁻¹' s, f (x - a) := by
      apply integral_congr_ae
      filter_upwards [hV] with x hx
      change (∑ i, ∑ j, weakStrainTensor V x i j ^ 2) = _
      rw [hx]
    _ = ∫ x in s, f x := hm.setIntegral_preimage_emb hb' f s
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hU] with x hx
      change f x = ∑ i, ∑ j, weakStrainTensor U x i j ^ 2
      rw [hx]

/-- For two translated ellipsoids, the strain of the source inclusion
has vanishing squared integral over the target if the relative
translation diverges and the target is eventually in the open exterior. -/
theorem tendsto_isolatedCrossStrainSq
    (source target : Ellipsoid) (a b : ℝ → Vector 3)
    (hsep : Tendsto (fun t => ‖b t - a t‖) atTop atTop)
    (hext : ∀ᶠ t in atTop, (target.translate (b t)).interior ⊆
      {x | 1 < (cartesianPolarCoordinates (source.translate (a t)) x).1})
    (lam mu : ℝ) (hμ : 0 < mu) (hb : 0 < 3 * lam + 2 * mu) (Q : symmetricTensors) :
    let U (t : ℝ) := fourierEigenstrainDisplacement (source.translate (a t)) lam mu Q
      hμ.ne' (by linarith)
    Tendsto (fun t => ∫ x in (target.translate (b t)).interior,
      ∑ i, ∑ j, strain (U t : G 3) i j x ^ 2) atTop (𝓝 0) := by
  intro U
  let d (t : ℝ) := b t - a t
  let s (t : ℝ) := (target.translate (d t)).interior
  have hdomain (t : ℝ) :
      (target.translate (b t)).interior = (fun x => x - a t) ⁻¹' s t := by
    rw [target.interior_translate (b t)]
    change _ = (fun x => x - a t) ⁻¹' (target.translate (b t - a t)).interior
    rw [target.interior_translate (b t - a t)]
    ext x
    change (x - b t ∈ target.interior) ↔ (x - a t - (b t - a t)) ∈ target.interior
    rw [show x - a t - (b t - a t) = x - b t by abel]
  obtain ⟨R, _, hR⟩ := target.isBounded_interior.subset_ball_lt 0 (0 : Vector 3)
  have hball (t : ℝ) : s t ⊆ Metric.ball (d t) R := by
    intro x hx
    change x ∈ (target.translate (d t)).interior at hx
    rw [target.interior_translate (d t)] at hx
    have hx' := hR hx
    simpa only [Metric.mem_ball, dist_eq_norm, sub_zero] using hx'
  let U₀ := fourierEigenstrainDisplacement source lam mu Q hμ.ne'
    (show lam + 2 * mu ≠ 0 by linarith)
  have h := tendsto_strain_sq_integral_moving_region s d R
    (fun t => (target.translate (d t)).isOpen_interior.measurableSet) hball hsep (U₀ : G 3)
  apply h.congr'
  filter_upwards [hext] with t ht
  have hst : s t ⊆ {x | 1 < (cartesianPolarCoordinates source x).1} := by
    intro x hx
    have hx' : x + a t ∈ (target.translate (b t)).interior := by
      rw [hdomain]
      change x + a t - a t ∈ s t
      rwa [add_sub_cancel_right]
    have hy := ht hx'
    change 1 < ‖normalizedEuclidean (source.translate (a t)) (x + a t)‖ at hy
    change 1 < ‖normalizedEuclidean source x‖
    simpa only [normalizedEuclidean, Ellipsoid.normalized_translate, add_sub_cancel_right] using hy
  rw [hdomain]
  exact (integral_weakStrainSq_translate_exterior source (a t) lam mu hμ hb Q (s t) hst).symm

/-- The region on and inside the ellipsoid is bounded, as is seen by
mapping the closed coordinate cube through the affine denormalization. -/
theorem Ellipsoid.isBounded_nonExterior (e : Ellipsoid) :
    Bornology.IsBounded {x | (cartesianPolarCoordinates e x).1 ≤ 1} := by
  let K : Set (Vector 3) := Set.Icc (fun _ => -1) (fun _ => 1)
  have hK : IsCompact K := isCompact_Icc
  have hcont : Continuous e.denormalized := by
    apply continuous_pi
    intro i
    exact continuous_const.add (continuous_const.mul (continuous_apply i))
  apply (hK.image hcont).isBounded.subset
  intro x hx
  refine ⟨e.normalized x, ?_, e.denormalized_normalized x⟩
  have hn (i : Fin 3) : |e.normalized x i| ≤ 1 := by
    calc
      _ = ‖(normalizedEuclidean e x).ofLp i‖ := by rw [Real.norm_eq_abs]; rfl
      _ ≤ ‖normalizedEuclidean e x‖ := PiLp.norm_apply_le _ _
      _ ≤ 1 := hx
  exact ⟨fun i => (abs_le.mp (hn i)).1, fun i => (abs_le.mp (hn i)).2⟩

/-- Divergence of the relative translation puts the target strictly
outside the source for all sufficiently large parameters. -/
theorem eventually_translatedInterior_subset_exterior
    (source target : Ellipsoid) (a b : ℝ → Vector 3)
    (hsep : Tendsto (fun t => ‖b t - a t‖) atTop atTop) :
    ∀ᶠ t in atTop, (target.translate (b t)).interior ⊆
      {x | 1 < (cartesianPolarCoordinates (source.translate (a t)) x).1} := by
  obtain ⟨R, _, hR⟩ := source.isBounded_nonExterior.subset_ball_lt 0 (0 : Vector 3)
  obtain ⟨S, _, hS⟩ := target.isBounded_interior.subset_ball_lt 0 (0 : Vector 3)
  filter_upwards [hsep.eventually (eventually_gt_atTop (R + S))] with t ht
  intro x hx
  change 1 < ‖normalizedEuclidean (source.translate (a t)) x‖
  by_contra! hn
  have h₁ : ‖x - a t‖ < R := by
    apply (show x - a t ∈ Metric.ball (0 : Vector 3) R ↔ ‖x - a t‖ < R by
      rw [Metric.mem_ball, dist_zero_right]).mp
    apply hR
    change ‖normalizedEuclidean source (x - a t)‖ ≤ 1
    simpa only [normalizedEuclidean, Ellipsoid.normalized_translate] using hn
  have h₂ : ‖x - b t‖ < S := by
    rw [target.interior_translate] at hx
    exact (show dist (x - b t) 0 < S from hS hx) |> fun h => by simpa only [dist_zero_right] using h
  have htri := norm_sub_le (x - a t) (x - b t)
  rw [show x - a t - (x - b t) = b t - a t by abel] at htri
  linarith

/-- Relative separation alone makes one translated ellipsoid's squared
isolated strain integral vanish on the other translated ellipsoid. -/
theorem tendsto_isolatedCrossStrainSq_of_separation
    (source target : Ellipsoid) (a b : ℝ → Vector 3)
    (hsep : Tendsto (fun t => ‖b t - a t‖) atTop atTop)
    (lam mu : ℝ) (hμ : 0 < mu) (hb : 0 < 3 * lam + 2 * mu) (Q : symmetricTensors) :
    let U (t : ℝ) := fourierEigenstrainDisplacement (source.translate (a t)) lam mu Q
      hμ.ne' (by linarith)
    Tendsto (fun t => ∫ x in (target.translate (b t)).interior,
      ∑ i, ∑ j, strain (U t : G 3) i j x ^ 2) atTop (𝓝 0) :=
  tendsto_isolatedCrossStrainSq source target a b hsep
    (eventually_translatedInterior_subset_exterior source target a b hsep) lam mu hμ hb Q

/-- The stiffness contrast of a moving target has vanishing work on the
isolated solution of a relatively receding source. -/
theorem eventually_isolatedCrossContrast_le
    (source target : Ellipsoid) (a b : ℝ → Vector 3)
    (hsep : Tendsto (fun t => ‖b t - a t‖) atTop atTop)
    (lam₀ mu₀ lam₁ mu₁ : ℝ) (hμ : 0 < mu₀) (hb : 0 < 3 * lam₀ + 2 * mu₀)
    (Q : symmetricTensors) (ε : ℝ) (hε : 0 < ε) :
    let U (t : ℝ) := fourierEigenstrainDisplacement (source.translate (a t)) lam₀ mu₀ Q
      hμ.ne' (by linarith)
    ∀ᶠ t in atTop, ∀ V : G 3,
      |inclusionLameContrast (target.translate (b t)) lam₀ mu₀ lam₁ mu₁ (U t) V| ≤ ε * ‖strain V‖ := by
  intro U
  let s (t : ℝ) := (target.translate (b t)).interior
  let G (t : ℝ) := (U t : G 3)
  have hd := tendsto_isolatedCrossStrainSq_of_separation source target a b hsep lam₀ mu₀ hμ hb Q
  have h₀ := eventually_localStressWork_le_of_tail s lam₀ mu₀ G hd (ε / 2) (by positivity)
  have h₁ := eventually_localStressWork_le_of_tail s lam₁ mu₁ G hd (ε / 2) (by positivity)
  filter_upwards [h₀, h₁] with t ht₀ ht₁
  intro V
  simp only [inclusionLameContrast, sub_apply, bodyLameForm_eq_interiorStressWork]
  exact (abs_sub _ _).trans ((add_le_add (ht₁ V) (ht₀ V)).trans_eq (by ring))

/-- For finitely many mutually separating ellipsoids, the superposed
isolated solutions have vanishing residual uniformly over test strains. -/
theorem eventually_superposedInclusions_residual_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : ι → Ellipsoid) (a : ι → ℝ → Vector 3)
    (hsep : ∀ i j, i ≠ j → Tendsto (fun t => ‖a i t - a j t‖) atTop atTop)
    (lam₀ mu₀ : ℝ) (hμ : 0 < mu₀) (hb : 0 < 3 * lam₀ + 2 * mu₀)
    (lam mu : ι → ℝ) (remote : Tensor 3) (Q : ι → symmetricTensors)
    (hmatch : ∀ i, MatchesInteriorStress (e i) lam₀ mu₀ (lam i) (mu i) remote 0 (Q i))
    (ε : ℝ) (hε : 0 < ε) :
    let E (i : ι) (t : ℝ) := (e i).translate (a i t)
    let U (i : ι) (t : ℝ) :=
      (fourierEigenstrainDisplacement (E i t) lam₀ mu₀ (Q i) hμ.ne' (by linarith) : G 3)
    ∀ᶠ t in atTop, ∀ V : WholeSpaceDisplacement,
      |((lameForm strain div mu₀ lam₀ + ∑ i, inclusionLameContrast (E i t) lam₀ mu₀ (lam i) (mu i)) :
        G 3 →L[ℝ] G 3 →L[ℝ] ℝ) (∑ j, U j t) V -
          ∑ i, inhomogeneousLoad (E i t) lam₀ mu₀ (lam i) (mu i) remote 0 V| ≤
        ε * ‖strain (V : G 3)‖ := by
  intro E U
  let n : ℝ := Fintype.card ι
  let δ := ε / (n * n + 1)
  have hn : 0 ≤ n := by dsimp [n]; positivity
  have hN : 0 < n * n + 1 := by positivity
  have hδ : 0 < δ := div_pos hε hN
  have hcross (i j : ι) : ∀ᶠ t in atTop, i ≠ j → ∀ V : G 3,
      |inclusionLameContrast (E i t) lam₀ mu₀ (lam i) (mu i) (U j t) V| ≤ δ * ‖strain V‖ := by
    by_cases h : i = j
    · exact Eventually.of_forall fun _ hne => (hne h).elim
    · exact (eventually_isolatedCrossContrast_le (e j) (e i) (a j) (a i)
        (hsep i j h) lam₀ mu₀ (lam i) (mu i) hμ hb (Q j) δ hδ).mono (fun _ ht _ => ht)
  have hall : ∀ᶠ t in atTop, ∀ i j : ι, i ≠ j → ∀ V : G 3,
      |inclusionLameContrast (E i t) lam₀ mu₀ (lam i) (mu i) (U j t) V| ≤ δ * ‖strain V‖ :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => hcross i j
  filter_upwards [hall] with t ht
  intro V
  have hU (i : ι) : inhomogeneousLameForm (E i t) lam₀ mu₀ (lam i) (mu i) (U i t) V =
      inhomogeneousLoad (E i t) lam₀ mu₀ (lam i) (mu i) remote 0 V := by
    have hmi : MatchesInteriorStress (E i t) lam₀ mu₀ (lam i) (mu i) remote 0 (Q i) := by
      unfold MatchesInteriorStress
      dsimp only [E]
      rw [angularEshelby_translate]
      exact hmatch i
    exact (isInhomogeneousEquilibrium_iff_lameForm ..).mp
      (isInhomogeneousEquilibrium_of_matchesInteriorStress (E i t) lam₀ mu₀ (lam i) (mu i)
        remote 0 (Q i) (Q i).property hμ hb hmi) V
  rw [sum_isolatedInclusion_residual (fun i => E i t) lam₀ mu₀ lam mu remote
    (fun j => U j t) V hU]
  let f (i j : ι) := inclusionLameContrast (E i t) lam₀ mu₀ (lam i) (mu i) (U j t) (V : G 3)
  let k := δ * ‖strain (V : G 3)‖
  have hk : 0 ≤ k := mul_nonneg hδ.le (norm_nonneg _)
  have hi (i : ι) : (∑ j ∈ Finset.univ.erase i, |f i j|) ≤ n * k := by
    calc
      _ ≤ ∑ _j ∈ Finset.univ.erase i, k := by
        apply Finset.sum_le_sum
        intro j hj
        exact ht i j (Finset.ne_of_mem_erase hj).symm V
      _ ≤ n * k := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by
          change ((Finset.univ.erase i).card : ℝ) ≤ (Fintype.card ι : ℝ)
          exact_mod_cast (Finset.card_le_univ (Finset.univ.erase i))) hk
  change |∑ i, ∑ j ∈ Finset.univ.erase i, f i j| ≤ _
  calc
    _ ≤ ∑ i, ∑ j ∈ Finset.univ.erase i, |f i j| :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _i : ι, n * k := Finset.sum_le_sum fun i _ => hi i
    _ = n * n * k := by simp [n, Finset.sum_const, nsmul_eq_mul, mul_assoc]
    _ ≤ ε * ‖strain (V : G 3)‖ := by
      have hδe : (n * n + 1) * δ = ε := by dsimp [δ]; field_simp
      dsimp only [k]
      rw [← hδe]
      nlinarith [mul_nonneg hδ.le (norm_nonneg (strain (V : G 3)))]

/-- The Lamé form of the matrix with finitely many inclusion contrasts. -/
noncomputable def multipleInclusionLameForm {ι : Type*} [Fintype ι]
    (e : ι → Ellipsoid) (lam₀ mu₀ : ℝ) (lam mu : ι → ℝ) :
    G 3 →L[ℝ] G 3 →L[ℝ] ℝ :=
  lameForm strain div mu₀ lam₀ + ∑ i, inclusionLameContrast (e i) lam₀ mu₀ (lam i) (mu i)

/-- For disjoint inclusions a common material margin bounds the full
strain energy, independently of the positions of the inclusions. -/
theorem multipleInclusionLameForm_strain_lower {ι : Type*} [Fintype ι]
    (e : ι → Ellipsoid) (hd : Pairwise (fun i j => Disjoint (e i).interior (e j).interior))
    (lam₀ mu₀ : ℝ) (lam mu : ι → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (hm₀ : c ≤ mu₀) (hk₀ : c ≤ 3 * lam₀ + 2 * mu₀)
    (hm : ∀ i, c ≤ mu i) (hk : ∀ i, c ≤ 3 * lam i + 2 * mu i) (U : G 3) :
    c * ‖strain U‖ ^ 2 ≤ multipleInclusionLameForm e lam₀ mu₀ lam mu U U := by
  let s (i : ι) := (e i).interior
  let S := ⋃ i, s i
  let F (x : Vector 3) := ∑ i, ∑ j, strain U i j x ^ 2
  let W (l m : ℝ) (x : Vector 3) := LinearElasticity.energyDensity l m (weakStrainTensor U x)
  have hs (i : ι) : MeasurableSet (s i) := (e i).isOpen_interior.measurableSet
  have hS : MeasurableSet S := MeasurableSet.iUnion hs
  have hpartition (f : Vector 3 → ℝ) (hf : Integrable f) :
      (∑ i, ∫ x in s i, f x) + (∫ x in Sᶜ, f x) = ∫ x, f x := by
    have h := integral_add_compl hS hf
    change (∫ x in ⋃ i, s i, f x) + (∫ x in Sᶜ, f x) = _ at h
    rwa [integral_iUnion_fintype hs hd fun _ => hf.integrableOn] at h
  have hF := hpartition F (integrable_strainSq U)
  rw [show (∫ x, F x) = ‖strain U‖ ^ 2 from integral_strainSq U] at hF
  have hW := hpartition (W lam₀ mu₀) (integrable_energyDensity_weakStrainTensor lam₀ mu₀ U)
  rw [show (∫ x, W lam₀ mu₀ x) = lameForm strain div mu₀ lam₀ U U / 2 from
    integral_energyDensity_weakStrainTensor lam₀ mu₀ U] at hW
  have hout : c * (∫ x in Sᶜ, F x) ≤ 2 * (∫ x in Sᶜ, W lam₀ mu₀ x) :=
    integral_energyDensity_strain_lower Sᶜ lam₀ mu₀ c hc hm₀ hk₀ U
  have hin : c * (∑ i, ∫ x in s i, F x) ≤ 2 * ∑ i, ∫ x in s i, W (lam i) (mu i) x := by
    simp only [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ =>
      integral_energyDensity_strain_lower (s i) (lam i) (mu i) c hc (hm i) (hk i) U
  have hK (i : ι) :
      inclusionLameContrast (e i) lam₀ mu₀ (lam i) (mu i) U U =
        2 * ((∫ x in s i, W (lam i) (mu i) x) - (∫ x in s i, W lam₀ mu₀ x)) := by
    dsimp only [s, W]
    rw [integral_interiorEnergyDensity_eq_bodyLameForm, integral_interiorEnergyDensity_eq_bodyLameForm]
    simp only [inclusionLameContrast, sub_apply]
    ring
  simp only [multipleInclusionLameForm, add_apply, sum_apply, hK,
    ← Finset.mul_sum, Finset.sum_sub_distrib]
  linarith only [congrArg (c * ·) hF, hW, hin, hout]

/-- Uniform affine loading of the matrix gives the sum of local
polarization loads from the inclusion contrasts. -/
noncomputable def multipleInclusionLoad {ι : Type*} [Fintype ι]
    (e : ι → Ellipsoid) (lam₀ mu₀ : ℝ) (lam mu : ι → ℝ) (remote : Tensor 3) : G 3 →L[ℝ] ℝ :=
  ∑ i, inhomogeneousLoad (e i) lam₀ mu₀ (lam i) (mu i) remote 0

/-- A bounded body with disjoint inclusions and a common positive
material margin has a unique affine-Dirichlet equilibrium perturbation. -/
theorem existsUnique_multipleInclusionDirichlet {ι : Type*} [Fintype ι]
    (e : ι → Ellipsoid) (hd : Pairwise (fun i j => Disjoint (e i).interior (e j).interior))
    (lam₀ mu₀ : ℝ) (lam mu : ι → ℝ) (c : ℝ) (hc : 0 < c)
    (hm₀ : c ≤ mu₀) (hk₀ : c ≤ 3 * lam₀ + 2 * mu₀)
    (hm : ∀ i, c ≤ mu i) (hk : ∀ i, c ≤ 3 * lam i + 2 * mu i)
    (remote : Tensor 3) {Ω : Set (Vector 3)} (hΩ : Bornology.IsBounded Ω) :
    ∃! U : H10 Ω, ∀ V : H10 Ω,
      multipleInclusionLameForm e lam₀ mu₀ lam mu (U : G 3) V =
        multipleInclusionLoad e lam₀ mu₀ lam mu remote V :=
  existsUnique_weakSolution_of_strain_lower (n := 3) (Ω := Ω) hΩ
    (multipleInclusionLameForm e lam₀ mu₀ lam mu) (multipleInclusionLoad e lam₀ mu₀ lam mu remote)
    hc (fun U => multipleInclusionLameForm_strain_lower e hd lam₀ mu₀ lam mu c hc.le hm₀ hk₀ hm hk U)

private theorem norm_strainComponent_le (U : G 3) (i j : Fin 3) :
    ‖strain U i j‖ ≤ ‖strain U‖ :=
  (PiLp.norm_apply_le ((strain U).ofLp i) j).trans (PiLp.norm_apply_le (strain U) i)

private theorem abs_integral_strain_mul_le (s : Set (Vector 3)) (U V : G 3)
    (i j k l : Fin 3) :
    |∫ x in s, strain U i j x * strain V k l x| ≤ ‖strain U‖ * ‖strain V‖ := by
  let f := strain U i j
  have hf : Integrable (fun x => f x ^ 2) :=
    (memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)
  have hnorm : (∫ x, f x ^ 2) = ‖f‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simp only [Real.inner_apply, pow_two]
  have hf₀ : Real.sqrt (∫ x in s, f x ^ 2) ≤ ‖f‖ := by
    rw [← Real.sqrt_sq (norm_nonneg f), ← hnorm]
    exact Real.sqrt_le_sqrt (integral_mono_measure Measure.restrict_le_self
      (Eventually.of_forall fun _ => sq_nonneg _) hf)
  exact (abs_integral_mul_L2_le s f (strain V k l)).trans
    (mul_le_mul (hf₀.trans (norm_strainComponent_le U i j)) (norm_strainComponent_le V k l)
      (norm_nonneg _) (norm_nonneg _))

/-- The Lamé work over any region is bounded by the product of the
whole-space strain norms, with a material constant independent of the region. -/
theorem abs_integral_localStressWork_le (s : Set (Vector 3)) (lam mu : ℝ) (U V : G 3) :
    |∫ x in s, contract (LinearElasticity.stress lam mu (weakStrainTensor U x)) (weakStrainTensor V x)| ≤
      (9 * (|lam| + |2 * mu|)) * ‖strain U‖ * ‖strain V‖ := by
  let k := ‖strain U‖ * ‖strain V‖
  have hsum (f : Fin 3 → Fin 3 → ℝ) (hf : ∀ i j, |f i j| ≤ k) :
      |∑ i, ∑ j, f i j| ≤ 9 * k := by
    calc
      _ ≤ ∑ i, ∑ j, |f i j| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ _i : Fin 3, ∑ _j : Fin 3, k :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hf i j
      _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]; ring
  rw [integral_localStressWork_eq_components]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have h₁ := mul_le_mul_of_nonneg_left
    (hsum _ (fun i j => abs_integral_strain_mul_le s U V i i j j)) (abs_nonneg lam)
  have h₂ := mul_le_mul_of_nonneg_left
    (hsum _ (fun i j => abs_integral_strain_mul_le s U V i j i j)) (abs_nonneg (2 * mu))
  exact (add_le_add h₁ h₂).trans_eq (by dsimp [k]; ring)

private theorem norm_div_le_three_strain (U : G 3) : ‖div U‖ ≤ 3 * ‖strain U‖ := by
  have h (i : Fin 3) : grad U i i = strain U i i := by
    rw [strain_apply, ← two_smul ℝ, smul_smul]
    norm_num
  rw [div_apply]
  simp_rw [h]
  calc
    _ ≤ ∑ i, ‖strain U i i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin 3, ‖strain U‖ := Finset.sum_le_sum fun i _ => norm_strainComponent_le U i i
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]

/-- The matrix Lamé form is bounded in the strain seminorm. -/
theorem abs_lameForm_le_strain (lam mu : ℝ) (U V : G 3) :
    |lameForm strain div mu lam U V| ≤ (|2 * mu| + 9 * |lam|) * ‖strain U‖ * ‖strain V‖ := by
  rw [lameForm_apply]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul (2 * mu) _, abs_mul lam _]
  have h₁ := mul_le_mul_of_nonneg_left
    (abs_real_inner_le_norm (strain U) (strain V)) (abs_nonneg (2 * mu))
  have hd := (abs_real_inner_le_norm (div U) (div V)).trans
    (mul_le_mul (norm_div_le_three_strain U) (norm_div_le_three_strain V) (norm_nonneg _) (by positivity))
  have h₂ := mul_le_mul_of_nonneg_left hd (abs_nonneg lam)
  refine (add_le_add h₁ h₂).trans_eq ?_
  generalize |2 * mu| = m
  ring

/-- The multiple-inclusion form is uniformly bounded in the strain
norm, with a constant depending only on the material coefficients. -/
theorem abs_multipleInclusionLameForm_le_strain {ι : Type*} [Fintype ι]
    (e : ι → Ellipsoid) (lam₀ mu₀ : ℝ) (lam mu : ι → ℝ) (U V : G 3) :
    |multipleInclusionLameForm e lam₀ mu₀ lam mu U V| ≤
      ((|2 * mu₀| + 9 * |lam₀|) +
        ∑ i, (9 * (|lam i| + |2 * mu i|) + 9 * (|lam₀| + |2 * mu₀|))) *
        ‖strain U‖ * ‖strain V‖ := by
  let k := ‖strain U‖ * ‖strain V‖
  let M (i : ι) := 9 * (|lam i| + |2 * mu i|) + 9 * (|lam₀| + |2 * mu₀|)
  have hK (i : ι) : |inclusionLameContrast (e i) lam₀ mu₀ (lam i) (mu i) U V| ≤ M i * k := by
    simp only [inclusionLameContrast, sub_apply, bodyLameForm_eq_interiorStressWork]
    refine (abs_sub _ _).trans ((add_le_add
      (abs_integral_localStressWork_le (e i).interior (lam i) (mu i) U V)
      (abs_integral_localStressWork_le (e i).interior lam₀ mu₀ U V)).trans_eq ?_)
    dsimp [M, k]
    ring
  simp only [multipleInclusionLameForm, add_apply, sum_apply]
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add (abs_lameForm_le_strain lam₀ mu₀ U V)
    ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hK i))).trans_eq ?_
  rw [← Finset.sum_mul]
  change (|2 * mu₀| + 9 * |lam₀|) * ‖strain U‖ * ‖strain V‖ + (∑ i, M i) * k =
    ((|2 * mu₀| + 9 * |lam₀|) + ∑ i, M i) * ‖strain U‖ * ‖strain V‖
  dsimp only [k]
  ring

/-- A trial whole-space graph with small strain-norm residual approximates
any finite-ball equilibrium once the ball is large enough to admit a
compactly supported approximation of the trial field. -/
theorem exists_radius_strain_error_le_of_work_residual
    (B : G 3 →L[ℝ] G 3 →L[ℝ] ℝ) (L : G 3 →L[ℝ] ℝ)
    (W : WholeSpaceDisplacement) (c C η ε : ℝ)
    (hc : 0 < c) (hC : 0 ≤ C) (hη : 0 ≤ η) (hε : 0 < ε)
    (hcoercive : ∀ V : G 3, c * ‖strain V‖ ^ 2 ≤ B V V)
    (hbounded : ∀ U V : G 3, |B U V| ≤ C * ‖strain U‖ * ‖strain V‖)
    (hres : ∀ V : WholeSpaceDisplacement, |B (W : G 3) V - L V| ≤ η * ‖strain (V : G 3)‖) :
    ∃ R : ℝ, ∀ r ≥ R, ∀ U : H10 (Metric.ball (0 : Vector 3) r),
      (∀ V : H10 (Metric.ball (0 : Vector 3) r), B (U : G 3) V = L V) →
        ‖strain ((W : G 3) - (U : G 3))‖ ≤ η / c + ε := by
  let δ := ε / (1 + C / c)
  have hd : 0 < 1 + C / c := by positivity
  have hδ : 0 < δ := div_pos hε hd
  have hcontinuity : ContinuousAt (strain : G 3 → Mat 3) (W : G 3) := strain.continuous.continuousAt
  obtain ⟨ρ, hρ, hclose⟩ := Metric.continuousAt_iff.mp hcontinuity δ hδ
  obtain ⟨Z, hZ, R, hR⟩ := exists_testGraph_approx_in_largeBalls W.property hρ
  have hnorm : ‖strain (Z - (W : G 3))‖ ≤ δ := by
    have h := hclose (show dist Z (W : G 3) < ρ by rwa [dist_comm])
    exact le_of_lt (by simpa only [dist_eq_norm, map_sub] using h)
  refine ⟨R, fun r hr U hEq => ?_⟩
  let N := H10 (Metric.ball (0 : Vector 3) r)
  obtain ⟨w, hw⟩ := hR r hr
  have hZN : Z ∈ N := hw ▸ graph_mem_H10 w
  have hZres (V : G 3) (hV : V ∈ N) :
      |B Z V - L V| ≤ (η + C * δ) * ‖strain V‖ := by
    let V' : WholeSpaceDisplacement := ⟨V, H10_mono (Set.subset_univ _) hV⟩
    have he : B Z V - L V = (B (W : G 3) V - L V) + B (Z - (W : G 3)) V := by
      rw [map_sub B Z (W : G 3), sub_apply]
      ring
    rw [he]
    refine (abs_add_le _ _).trans ?_
    have h₁ : |B (W : G 3) V - L V| ≤ η * ‖strain V‖ := hres V'
    have h₂ := (hbounded (Z - (W : G 3)) V).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnorm hC) (norm_nonneg _))
    exact (add_le_add h₁ h₂).trans_eq (by ring)
  have hu := strain_error_le_of_work_residual B L N (U : G 3) Z U.property hZN c
    (η + C * δ) hc (by positivity) (fun V _ => hcoercive V) (fun V hV => hEq ⟨V, hV⟩) hZres
  have hsym : ‖strain ((W : G 3) - Z)‖ ≤ δ := by
    rw [← neg_sub, map_neg, norm_neg]
    exact hnorm
  calc
    _ = ‖strain ((W : G 3) - Z) + strain (Z - (U : G 3))‖ := by
      rw [← map_add, sub_add_sub_cancel]
    _ ≤ δ + (η + C * δ) / c := (norm_add_le _ _).trans (add_le_add hsym hu)
    _ = η / c + ε := by
      have hdε : δ * (1 + C / c) = ε := by dsimp [δ]; field_simp
      rw [← hdε]
      field_simp [hc.ne']
      ring

/-- Relative separation gives disjoint interiors for the entire finite family. -/
theorem eventually_translatedInteriors_pairwiseDisjoint {ι : Type*} [Fintype ι]
    (e : ι → Ellipsoid) (a : ι → ℝ → Vector 3)
    (hsep : ∀ i j, i ≠ j → Tendsto (fun t => ‖a i t - a j t‖) atTop atTop) :
    ∀ᶠ t in atTop, Pairwise (fun i j =>
      Disjoint ((e i).translate (a i t)).interior ((e j).translate (a j t)).interior) := by
  apply eventually_all.mpr
  intro i
  apply eventually_all.mpr
  intro j
  by_cases hij : i = j
  · exact Eventually.of_forall fun _ h => (h hij).elim
  · filter_upwards [eventually_translatedInterior_subset_exterior
      (e j) (e i) (a j) (a i) (hsep i j hij)] with t ht
    intro _
    apply Set.disjoint_left.mpr
    intro x hxi hxj
    have hi := ht hxi
    change 1 < ‖normalizedEuclidean ((e j).translate (a j t)) x‖ at hi
    change (∑ k, (((e j).translate (a j t)).normalized x k) ^ 2) < 1 at hxj
    rw [← normalizedEuclidean_norm_sq] at hxj
    nlinarith

/-- Once the inclusions have separated sufficiently, all sufficiently
large Dirichlet balls have equilibrium strains close to the superposed
isolated strains. The radius threshold may depend on the configuration. -/
theorem eventually_exists_radius_multipleInclusion_strain_error_le {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (e : ι → Ellipsoid) (a : ι → ℝ → Vector 3)
    (hsep : ∀ i j, i ≠ j → Tendsto (fun t => ‖a i t - a j t‖) atTop atTop)
    (lam₀ mu₀ : ℝ) (lam mu : ι → ℝ) (c : ℝ) (hc : 0 < c)
    (hm₀ : c ≤ mu₀) (hk₀ : c ≤ 3 * lam₀ + 2 * mu₀)
    (hm : ∀ i, c ≤ mu i) (hk : ∀ i, c ≤ 3 * lam i + 2 * mu i)
    (remote : Tensor 3) (Q : ι → symmetricTensors)
    (hmatch : ∀ i, MatchesInteriorStress (e i) lam₀ mu₀ (lam i) (mu i) remote 0 (Q i))
    (ε : ℝ) (hε : 0 < ε) :
    let E (i : ι) (t : ℝ) := (e i).translate (a i t)
    let W (t : ℝ) : WholeSpaceDisplacement := ∑ i,
      fourierEigenstrainDisplacement (E i t) lam₀ mu₀ (Q i) (hc.trans_le hm₀).ne' (by linarith)
    ∀ᶠ t in atTop, ∃ R : ℝ, ∀ r ≥ R, ∀ U : H10 (Metric.ball (0 : Vector 3) r),
      (∀ V : H10 (Metric.ball (0 : Vector 3) r),
        multipleInclusionLameForm (fun i => E i t) lam₀ mu₀ lam mu (U : G 3) V =
          multipleInclusionLoad (fun i => E i t) lam₀ mu₀ lam mu remote V) →
      ‖strain ((W t : G 3) - (U : G 3))‖ ≤ ε := by
  intro E W
  let η := c * ε / 2
  have hη : 0 < η := by dsimp [η]; positivity
  have hres := eventually_superposedInclusions_residual_le e a hsep lam₀ mu₀
    (hc.trans_le hm₀) (hc.trans_le hk₀) lam mu remote Q hmatch η hη
  filter_upwards [eventually_translatedInteriors_pairwiseDisjoint e a hsep, hres] with t hd ht
  let B := multipleInclusionLameForm (fun i => E i t) lam₀ mu₀ lam mu
  let L := multipleInclusionLoad (fun i => E i t) lam₀ mu₀ lam mu remote
  let C := |2 * mu₀| + 9 * |lam₀| +
    ∑ i, (9 * (|lam i| + |2 * mu i|) + 9 * (|lam₀| + |2 * mu₀|))
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hW : ∀ V : WholeSpaceDisplacement, |B (W t : G 3) V - L V| ≤ η * ‖strain (V : G 3)‖ := by
    intro V
    simp only [B, L, W, multipleInclusionLameForm, multipleInclusionLoad, Submodule.coe_sum, sum_apply]
    exact ht V
  have h := exists_radius_strain_error_le_of_work_residual B L (W t) c C η (ε / 2)
    hc hC hη.le (by positivity)
    (multipleInclusionLameForm_strain_lower (fun i => E i t) hd lam₀ mu₀ lam mu c hc.le hm₀ hk₀ hm hk)
    (abs_multipleInclusionLameForm_le_strain (fun i => E i t) lam₀ mu₀ lam mu) hW
  have heq : η / c + ε / 2 = ε := by dsimp [η]; field_simp; ring
  simpa only [heq] using h

/-- Translating an ellipsoid preserves its interior volume. -/
@[simp]
theorem Ellipsoid.volume_interior_translate (e : Ellipsoid) (a : Vector 3) :
    volume (e.translate a).interior = volume e.interior := by
  have h : MeasurePreserving (fun x : Vector 3 => x - a) volume volume := by
    simpa only [sub_eq_add_neg] using measurePreserving_add_right volume (-a)
  rw [e.interior_translate, h.measure_preimage e.isOpen_interior.measurableSet.nullMeasurableSet]

/-- A constant stress paired with the strain on an ellipsoid is bounded
by its componentwise absolute sum times the local strain norm and the
square root of the observation volume. -/
theorem abs_polarizationLoad_le_localStrain (e : Ellipsoid) (σ : Tensor 3) (U : G 3) :
    |polarizationLoad e σ U| ≤
      (∑ i, ∑ j, |σ i j|) * Real.sqrt (volume.real e.interior) *
        Real.sqrt (∫ x in e.interior, ∑ i, ∑ j, strain U i j x ^ 2) := by
  let g : L2 3 := indicatorConstLp 2 e.isOpen_interior.measurableSet e.volume_interior_lt_top.ne 1
  let F := ∫ x in e.interior, ∑ i, ∑ j, strain U i j x ^ 2
  have hg : ‖g‖ = Real.sqrt (volume.real e.interior) := by
    unfold g
    rw [norm_indicatorConstLp (by norm_num) (by simp)]
    simp [Measure.real, Real.sqrt_eq_rpow]
  have hcomponent (i j : Fin 3) :
      |∫ x in e.interior, strain U i j x| ≤ Real.sqrt (volume.real e.interior) * Real.sqrt F := by
    have he : (∫ x in e.interior, strain U i j x * g x) =
        ∫ x in e.interior, strain U i j x := by
      apply integral_congr_ae
      have hg' : (g : Vector 3 → ℝ) =ᵐ[volume] e.interior.indicator (fun _ => 1) :=
        indicatorConstLp_coeFn
      filter_upwards [ae_restrict_of_ae hg',
        ae_restrict_mem e.isOpen_interior.measurableSet] with x hx hmem
      rw [show g x = 1 by simpa only [Set.indicator_of_mem hmem] using hx, mul_one]
    have hi : (∫ x in e.interior, strain U i j x ^ 2) ≤ F :=
      integral_mono
        ((memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable (strain U i j))).mp
          (Lp.memLp _)).integrableOn (integrable_strainSq U).integrableOn
        (fun x => (Finset.single_le_sum (fun b _ => sq_nonneg (strain U i b x))
          (Finset.mem_univ j)).trans
          (Finset.single_le_sum
            (fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg (strain U a b x)) (Finset.mem_univ i)))
    rw [← he, mul_comm, ← hg]
    exact (abs_integral_mul_L2_le _ (strain U i j) g).trans
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hi) (norm_nonneg g))
  rw [polarizationLoad_eq_contract_integral]
  unfold contract
  calc
    _ ≤ ∑ i, ∑ j, |σ i j * ∫ x in e.interior, strain U i j x| :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ i, ∑ j, |σ i j| * (Real.sqrt (volume.real e.interior) * Real.sqrt F) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hcomponent i j) (abs_nonneg _)
    _ = _ := by
      change (∑ i, ∑ j, |σ i j| * (Real.sqrt (volume.real e.interior) * Real.sqrt F)) =
        (∑ i, ∑ j, |σ i j|) * Real.sqrt (volume.real e.interior) * Real.sqrt F
      rw [mul_assoc]
      simp only [Finset.sum_mul]

/-- The same volume-dependent constant bounds the polarization load in
the full strain norm. -/
theorem abs_polarizationLoad_le_strain (e : Ellipsoid) (σ : Tensor 3) (U : G 3) :
    |polarizationLoad e σ U| ≤
      (∑ i, ∑ j, |σ i j|) * Real.sqrt (volume.real e.interior) * ‖strain U‖ := by
  have hi : (∫ x in e.interior, ∑ i, ∑ j, strain U i j x ^ 2) ≤ ‖strain U‖ ^ 2 := by
    rw [← integral_strainSq]
    exact integral_mono_measure Measure.restrict_le_self
      (Eventually.of_forall fun _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (integrable_strainSq U)
  exact (abs_polarizationLoad_le_localStrain e σ U).trans
    (mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt hi).trans_eq (Real.sqrt_sq (norm_nonneg _))) (by positivity))

/-- The integrated strain of an isolated source, paired against a
constant stress over the target, tends to zero under separation. -/
theorem tendsto_isolatedCrossPolarizationLoad
    (source target : Ellipsoid) (a b : ℝ → Vector 3)
    (hsep : Tendsto (fun t => ‖b t - a t‖) atTop atTop)
    (lam mu : ℝ) (hμ : 0 < mu) (hb : 0 < 3 * lam + 2 * mu)
    (Q : symmetricTensors) (σ : Tensor 3) :
    let U (t : ℝ) := fourierEigenstrainDisplacement (source.translate (a t)) lam mu Q
      hμ.ne' (by linarith)
    Tendsto (fun t => polarizationLoad (target.translate (b t)) σ (U t)) atTop (𝓝 0) := by
  intro U
  let F (t : ℝ) := ∫ x in (target.translate (b t)).interior, ∑ i, ∑ j, strain (U t : G 3) i j x ^ 2
  let K := (∑ i, ∑ j, |σ i j|) * Real.sqrt (volume.real target.interior)
  have ht : Tendsto F atTop (𝓝 0) :=
    tendsto_isolatedCrossStrainSq_of_separation source target a b hsep lam mu hμ hb Q
  have hs : Tendsto (fun t => Real.sqrt (F t)) atTop (𝓝 (Real.sqrt 0)) :=
    Real.continuous_sqrt.continuousAt.tendsto.comp ht
  have hs' : Tendsto (fun t => K * Real.sqrt (F t)) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero, mul_zero] using hs.const_mul K
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp hs' ε hε] with t ht'
  have h := abs_polarizationLoad_le_localStrain (target.translate (b t)) σ (U t)
  change |polarizationLoad (target.translate (b t)) σ (U t)| ≤
      (∑ i, ∑ j, |σ i j|) * Real.sqrt (volume.real (target.translate (b t)).interior) *
        Real.sqrt (F t) at h
  simp only [Measure.real, Ellipsoid.volume_interior_translate] at h
  change |polarizationLoad (target.translate (b t)) σ (U t)| ≤ K * Real.sqrt (F t) at h
  rw [Real.dist_eq, sub_zero]
  rw [Real.dist_eq, sub_zero] at ht'
  exact h.trans_lt ((le_abs_self (K * Real.sqrt (F t))).trans_lt ht')

/-- Sum of the integrated material stress contrasts, paired with a
constant test tensor, for a given affine strain and perturbation. -/
noncomputable def multipleInclusionStressContrast {ι : Type*} [Fintype ι]
    (e : ι → Ellipsoid) (lam₀ mu₀ : ℝ) (lam mu : ι → ℝ)
    (remote T : Tensor 3) (U : G 3) : ℝ :=
  ∑ i, (volume.real (e i).interior *
      contract (LinearElasticity.stress (lam i) (mu i) remote -
        LinearElasticity.stress lam₀ mu₀ remote) T +
    polarizationLoad (e i) (LinearElasticity.stress (lam i) (mu i) T -
      LinearElasticity.stress lam₀ mu₀ T) U)

private theorem polarizationLoad_fourier_self (e : Ellipsoid) (lam mu : ℝ)
    (hμ : 0 < mu) (hb : 0 < 3 * lam + 2 * mu) (Q σ : Tensor 3) :
    let U := fourierEigenstrainDisplacement e lam mu Q hμ.ne' (by linarith)
    polarizationLoad e σ U = volume.real e.interior * contract σ (angularEshelby e lam mu Q) := by
  intro U
  rw [polarizationLoad_apply]
  have hs (i j : Fin 3) := strain_fourierEigenstrainDisplacement_ae e lam mu Q hμ hb i j
  have he : (fun x i j => strain (U : G 3) i j x) =ᵐ[volume.restrict e.interior]
      fun _ => angularEshelby e lam mu Q := by
    filter_upwards [ae_all_iff.mpr (fun i => ae_all_iff.mpr (hs i))] with x hx
    funext i j
    exact hx i j
  rw [integral_congr_ae (he.mono fun _ hx => congrArg (contract σ) hx),
    integral_const, measureReal_restrict_apply_univ, smul_eq_mul]

/-- The sum of integrated stress contrasts for the superposed isolated
fields converges to the volume-weighted sum of the isolated polarizations. -/
theorem tendsto_superposedInclusions_stressContrast {ι : Type*} [Fintype ι]
    (e : ι → Ellipsoid) (a : ι → ℝ → Vector 3)
    (hsep : ∀ i j, i ≠ j → Tendsto (fun t => ‖a i t - a j t‖) atTop atTop)
    (lam₀ mu₀ : ℝ) (hμ : 0 < mu₀) (hb : 0 < 3 * lam₀ + 2 * mu₀)
    (lam mu : ι → ℝ) (remote T : Tensor 3) (Q : ι → symmetricTensors)
    (hmatch : ∀ i, MatchesInteriorStress (e i) lam₀ mu₀ (lam i) (mu i) remote 0 (Q i)) :
    let E (i : ι) (t : ℝ) := (e i).translate (a i t)
    let U (i : ι) (t : ℝ) :=
      (fourierEigenstrainDisplacement (E i t) lam₀ mu₀ (Q i) hμ.ne' (by linarith) : G 3)
    Tendsto (fun t => multipleInclusionStressContrast (fun i => E i t) lam₀ mu₀ lam mu remote T
      (∑ j, U j t)) atTop
      (𝓝 (∑ i, volume.real (e i).interior *
        contract (-LinearElasticity.stress lam₀ mu₀ (Q i)) T)) := by
  classical
  intro E U
  let C := LinearElasticity.stiffness 3 lam₀ mu₀
  let D (i : ι) := LinearElasticity.stiffness 3 (lam i) (mu i)
  let σ (i : ι) := D i T - C T
  let S (i : ι) := angularEshelby (e i) lam₀ mu₀ (Q i)
  let v (i : ι) := volume.real (e i).interior
  let f (i j : ι) (t : ℝ) := polarizationLoad (E i t) (σ i) (U j t)
  have hself (i : ι) (t : ℝ) : f i i t = v i * contract (σ i) (S i) := by
    have h := polarizationLoad_fourier_self (E i t) lam₀ mu₀ hμ hb (Q i) (σ i)
    dsimp only [E] at h
    simp only [Measure.real, Ellipsoid.volume_interior_translate, angularEshelby_translate] at h
    exact h
  have hcross (i : ι) :
      Tendsto (fun t => ∑ j ∈ Finset.univ.erase i, f i j t) atTop (𝓝 0) := by
    have h := tendsto_finsetSum (Finset.univ.erase i) (fun j hj =>
      tendsto_isolatedCrossPolarizationLoad (e j) (e i) (a j) (a i)
        (hsep i j (Finset.ne_of_mem_erase hj).symm) lam₀ mu₀ hμ hb (Q j) (σ i))
    change Tendsto (fun t => ∑ j ∈ Finset.univ.erase i, f i j t) atTop
      (𝓝 (∑ _j ∈ Finset.univ.erase i, (0 : ℝ))) at h
    simpa only [Finset.sum_const_zero] using h
  have hsub (A B R : Tensor 3) : contract (A - B) R = contract A R - contract B R := by
    rw [sub_eq_add_neg, ← neg_one_smul ℝ B, contract_add_left, contract_smul_left]
    ring
  have ha (i : ι) : contract (D i remote - C remote) T + contract (σ i) (S i) =
      contract (-C (Q i)) T := by
    have h := hmatch i
    change C (remote + S i - (Q i : Tensor 3)) = D i (remote + S i - 0) at h
    rw [sub_zero, map_sub] at h
    have hc : contract (C T) (S i) = contract (C (S i)) T :=
      LinearElasticity.stress_contract_comm lam₀ mu₀ T (S i)
    have hd : contract (D i T) (S i) = contract (D i (S i)) T :=
      LinearElasticity.stress_contract_comm (lam i) (mu i) T (S i)
    calc
      _ = contract (D i (remote + S i) - C (remote + S i)) T := by
        dsimp only [σ]
        rw [hsub, hsub, hc, hd, map_add (D i), map_add C]
        rw [hsub, contract_add_left, contract_add_left]
        ring
      _ = _ := by rw [← h, sub_sub_cancel_left]
  have hi (i : ι) : Tendsto (fun t => volume.real (E i t).interior *
      contract (D i remote - C remote) T + polarizationLoad (E i t) (σ i) (∑ j, U j t))
      atTop (𝓝 (v i * contract (-C (Q i)) T)) := by
    have hconst : Tendsto (fun _ : ℝ =>
        v i * (contract (D i remote - C remote) T + contract (σ i) (S i)))
        atTop (𝓝 (v i * (contract (D i remote - C remote) T + contract (σ i) (S i)))) :=
      tendsto_const_nhds
    have ht := hconst.add (hcross i)
    rw [ha, add_zero] at ht
    apply ht.congr'
    apply Eventually.of_forall
    intro t
    change _ = volume.real (E i t).interior * contract (D i remote - C remote) T +
      polarizationLoad (E i t) (σ i) (∑ j, U j t)
    rw [map_sum]
    change _ = volume.real (E i t).interior * contract (D i remote - C remote) T + ∑ j, f i j t
    have hv : volume.real (E i t).interior = v i := by
      simp only [E, v, Measure.real, Ellipsoid.volume_interior_translate]
    rw [hv, ← Finset.sum_erase_add Finset.univ (fun j => f i j t) (Finset.mem_univ i), hself]
    rw [← ha i]
    ring
  exact tendsto_finsetSum _ fun i _ => hi i

/-- The integrated stress contrast is stable in the strain norm, with a
bound that depends on the inclusion volumes and stiffness contrasts. -/
theorem abs_multipleInclusionStressContrast_sub_le {ι : Type*} [Fintype ι]
    (e : ι → Ellipsoid) (lam₀ mu₀ : ℝ) (lam mu : ι → ℝ)
    (remote T : Tensor 3) (U V : G 3) :
    let σ (i : ι) := LinearElasticity.stress (lam i) (mu i) T -
      LinearElasticity.stress lam₀ mu₀ T
    |multipleInclusionStressContrast e lam₀ mu₀ lam mu remote T U -
      multipleInclusionStressContrast e lam₀ mu₀ lam mu remote T V| ≤
      (∑ i, (∑ k, ∑ l, |σ i k l|) * Real.sqrt (volume.real (e i).interior)) *
        ‖strain (U - V)‖ := by
  intro σ
  have hdiff : multipleInclusionStressContrast e lam₀ mu₀ lam mu remote T U -
      multipleInclusionStressContrast e lam₀ mu₀ lam mu remote T V =
        ∑ i, polarizationLoad (e i) (σ i) (U - V) := by
    unfold multipleInclusionStressContrast
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    change (_ + polarizationLoad (e i) (σ i) U) -
      (_ + polarizationLoad (e i) (σ i) V) = polarizationLoad (e i) (σ i) (U - V)
    rw [map_sub, add_sub_add_left_eq_sub]
  rw [hdiff, Finset.sum_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i _ => abs_polarizationLoad_le_strain (e i) (σ i) (U - V))

/-- The integrated stress contrasts of the actual Dirichlet equilibria
approach the sum of isolated polarizations in the separated-configuration
and large-body limit. -/
theorem eventually_exists_radius_multipleInclusion_stressContrast {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (e : ι → Ellipsoid) (a : ι → ℝ → Vector 3)
    (hsep : ∀ i j, i ≠ j → Tendsto (fun t => ‖a i t - a j t‖) atTop atTop)
    (lam₀ mu₀ : ℝ) (lam mu : ι → ℝ) (c : ℝ) (hc : 0 < c)
    (hm₀ : c ≤ mu₀) (hk₀ : c ≤ 3 * lam₀ + 2 * mu₀)
    (hm : ∀ i, c ≤ mu i) (hk : ∀ i, c ≤ 3 * lam i + 2 * mu i)
    (remote T : Tensor 3) (Q : ι → symmetricTensors)
    (hmatch : ∀ i, MatchesInteriorStress (e i) lam₀ mu₀ (lam i) (mu i) remote 0 (Q i))
    (ε : ℝ) (hε : 0 < ε) :
    let E (i : ι) (t : ℝ) := (e i).translate (a i t)
    ∀ᶠ t in atTop, ∃ R : ℝ, ∀ r ≥ R, ∀ U : H10 (Metric.ball (0 : Vector 3) r),
      (∀ V : H10 (Metric.ball (0 : Vector 3) r),
        multipleInclusionLameForm (fun i => E i t) lam₀ mu₀ lam mu (U : G 3) V =
          multipleInclusionLoad (fun i => E i t) lam₀ mu₀ lam mu remote V) →
      |multipleInclusionStressContrast (fun i => E i t) lam₀ mu₀ lam mu remote T U -
        ∑ i, volume.real (e i).interior * contract (-LinearElasticity.stress lam₀ mu₀ (Q i)) T| ≤ ε := by
  intro E
  let W (t : ℝ) : WholeSpaceDisplacement := ∑ i,
    fourierEigenstrainDisplacement (E i t) lam₀ mu₀ (Q i) (hc.trans_le hm₀).ne' (by linarith)
  let σ (i : ι) := LinearElasticity.stress (lam i) (mu i) T -
    LinearElasticity.stress lam₀ mu₀ T
  let K := ∑ i, (∑ k, ∑ l, |σ i k l|) * Real.sqrt (volume.real (e i).interior)
  let δ := ε / (2 * (K + 1))
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let p := ∑ i, volume.real (e i).interior * contract (-LinearElasticity.stress lam₀ mu₀ (Q i)) T
  let F (t : ℝ) := multipleInclusionStressContrast (fun i => E i t) lam₀ mu₀ lam mu remote T
  have hf : Tendsto (fun t => F t (W t : G 3)) atTop (𝓝 p) := by
    have h := tendsto_superposedInclusions_stressContrast e a hsep lam₀ mu₀
      (hc.trans_le hm₀) (hc.trans_le hk₀) lam mu remote T Q hmatch
    dsimp only at h
    simpa only [W, F, E, p, Submodule.coe_sum] using h
  have happrox := eventually_exists_radius_multipleInclusion_strain_error_le
    e a hsep lam₀ mu₀ lam mu c hc hm₀ hk₀ hm hk remote Q hmatch δ hδ
  dsimp only at happrox
  filter_upwards [happrox, Metric.tendsto_nhds.mp hf (ε / 2) (by positivity)] with t ht hf'
  obtain ⟨R, hR⟩ := ht
  refine ⟨R, fun r hr U hU => ?_⟩
  have herr : ‖strain ((W t : G 3) - (U : G 3))‖ ≤ δ := hR r hr U hU
  have hbound := abs_multipleInclusionStressContrast_sub_le (fun i => E i t) lam₀ mu₀ lam mu
    remote T (W t : G 3) U
  dsimp only [E] at hbound
  simp only [Measure.real, Ellipsoid.volume_interior_translate] at hbound
  have hdiff : |F t (U : G 3) - F t (W t : G 3)| ≤ K * δ := by
    rw [abs_sub_comm]
    exact hbound.trans (mul_le_mul_of_nonneg_left herr hK)
  have hsmall : K * δ ≤ ε / 2 := by
    have he : (K + 1) * δ = ε / 2 := by dsimp [δ]; field_simp
    linarith only [he, hδ.le]
  have hf'' : |F t (W t : G 3) - p| ≤ ε / 2 := by
    rw [Real.dist_eq] at hf'
    exact hf'.le
  change |F t (U : G 3) - p| ≤ ε
  rw [show F t (U : G 3) - p = (F t (U : G 3) - F t (W t : G 3)) +
      (F t (W t : G 3) - p) by ring]
  exact (abs_add_le _ _).trans ((add_le_add (hdiff.trans hsmall) hf'').trans_eq (by ring))

/-- Constitutive stress for the affine strain and its displacement
perturbation in a body with disjoint inclusions. The indicator terms
replace the matrix stiffness by the inclusion stiffness on each phase. -/
noncomputable def multipleInclusionStress {ι : Type*} [Fintype ι]
    (e : ι → Ellipsoid) (lam₀ mu₀ : ℝ) (lam mu : ι → ℝ)
    (remote : Tensor 3) (U : G 3) (x : Vector 3) : Tensor 3 :=
  LinearElasticity.stress lam₀ mu₀ (remote + weakStrainTensor U x) +
    ∑ i, (e i).interior.indicator (fun y =>
      LinearElasticity.stress (lam i) (mu i) (remote + weakStrainTensor U y) -
        LinearElasticity.stress lam₀ mu₀ (remote + weakStrainTensor U y)) x

/-- For affine boundary displacement, the integral of the stress
increment over the body is precisely the sum of the local material
contrasts. The matrix part cancels by the zero-trace condition. -/
theorem integral_multipleInclusionStress_sub_background {ι : Type*} [Fintype ι]
    (e : ι → Ellipsoid) (lam₀ mu₀ : ℝ) (lam mu : ι → ℝ) (remote T : Tensor 3)
    {Ω : Set (Vector 3)} (hΩ : MeasurableSet Ω) (hbounded : Bornology.IsBounded Ω)
    (hsub : ∀ i, (e i).interior ⊆ Ω) (U : H10 Ω) :
    (∫ x in Ω, contract (multipleInclusionStress e lam₀ mu₀ lam mu remote U x -
      LinearElasticity.stress lam₀ mu₀ remote) T) =
      multipleInclusionStressContrast e lam₀ mu₀ lam mu remote T U := by
  let C := LinearElasticity.stiffness 3 lam₀ mu₀
  let D (i : ι) := LinearElasticity.stiffness 3 (lam i) (mu i)
  let S (x : Vector 3) := weakStrainTensor U x
  let σ (i : ι) := D i T - C T
  let f (x : Vector 3) := contract (C T) (S x)
  let g (i : ι) (x : Vector 3) := contract (D i remote - C remote) T + contract (σ i) (S x)
  have hcon (A B R : Tensor 3) : contract (A - B) R = contract A R - contract B R := by
    rw [sub_eq_add_neg, ← neg_one_smul ℝ B, contract_add_left, contract_smul_left]
    ring
  have hlocal (i : ι) (x : Vector 3) :
      contract (D i (remote + S x) - C (remote + S x)) T = g i x := by
    unfold g σ
    rw [map_add (D i), map_add C, hcon, hcon, hcon, contract_add_left, contract_add_left]
    have hC : contract (C (S x)) T = contract (C T) (S x) :=
      LinearElasticity.stress_contract_comm lam₀ mu₀ _ _
    have hD : contract (D i (S x)) T = contract (D i T) (S x) :=
      LinearElasticity.stress_contract_comm (lam i) (mu i) _ _
    rw [hC, hD]
    ring
  have hsum (X : ι → Tensor 3) : contract (∑ i, X i) T = ∑ i, contract (X i) T := by
    simp only [contract, Matrix.sum_apply, Finset.sum_mul]
    calc
      _ = ∑ j : Fin 3, ∑ i : ι, ∑ k : Fin 3, X i j k * T j k := by
        exact Finset.sum_congr rfl fun j _ =>
          (Finset.sum_comm (f := fun (k : Fin 3) (i : ι) => X i j k * T j k))
      _ = _ := Finset.sum_comm
  have hp (x : Vector 3) :
      contract (multipleInclusionStress e lam₀ mu₀ lam mu remote U x -
        LinearElasticity.stress lam₀ mu₀ remote) T =
      f x + ∑ i, (e i).interior.indicator (g i) x := by
    change contract ((C (remote + S x) +
      ∑ i, (e i).interior.indicator (fun y => D i (remote + S y) - C (remote + S y)) x) -
      C remote) T = _
    rw [map_add C, add_sub_right_comm, add_sub_cancel_left, contract_add_left, hsum]
    have hf : contract (C (S x)) T = f x :=
      LinearElasticity.stress_contract_comm lam₀ mu₀ _ _
    rw [hf]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : x ∈ (e i).interior
    · rw [Set.indicator_of_mem hi, Set.indicator_of_mem hi, hlocal]
    · simp [Set.indicator_of_notMem hi, contract]
  have hi (s : Set (Vector 3)) (hs : volume s ≠ ⊤) (A : Tensor 3) :
      IntegrableOn (fun x => contract A (S x)) s := by
    unfold contract S weakStrainTensor
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      (integrableOn_Lp_of_measure_ne_top (strain (U : G 3) i j) (by norm_num) hs).const_mul _
  have hf : IntegrableOn f Ω := hi Ω hbounded.measure_lt_top.ne _
  have hg (i : ι) : IntegrableOn (g i) (e i).interior :=
    (integrableOn_const (hs := (e i).volume_interior_lt_top.ne)).add
      (hi (e i).interior (e i).volume_interior_lt_top.ne _)
  have hgΩ (i : ι) : IntegrableOn ((e i).interior.indicator (g i)) Ω :=
    ((hg i).integrable_indicator (e i).isOpen_interior.measurableSet).integrableOn
  have hfzero : (∫ x in Ω, f x) = 0 := integral_constantStress_work_H10 hΩ hbounded (C T) U
  simp_rw [hp]
  rw [integral_add hf (integrable_finsetSum _ fun i _ => hgΩ i), hfzero, zero_add,
    integral_finsetSum _ (fun i _ => hgΩ i)]
  unfold multipleInclusionStressContrast
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_indicator (e i).isOpen_interior.measurableSet,
    Measure.restrict_restrict (e i).isOpen_interior.measurableSet, Set.inter_eq_left.mpr (hsub i)]
  unfold g
  rw [integral_add (integrableOn_const (hs := (e i).volume_interior_lt_top.ne))
    (hi (e i).interior (e i).volume_interior_lt_top.ne _), integral_const,
    measureReal_restrict_apply_univ, smul_eq_mul, polarizationLoad_apply]
  rfl

/-- In the separated-configuration and large-body limit, the average
stress increment divided by the total inclusion volume fraction is the
volume-weighted average of the isolated stiffness increments. The
estimate holds for each constant test tensor. -/
theorem eventually_multipleInclusion_diluteStress {ι : Type*}
    [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (e : ι → Ellipsoid) (a : ι → ℝ → Vector 3)
    (hsep : ∀ i j, i ≠ j → Tendsto (fun t => ‖a i t - a j t‖) atTop atTop)
    (lam₀ mu₀ : ℝ) (lam mu : ι → ℝ) (c : ℝ) (hc : 0 < c)
    (hm₀ : c ≤ mu₀) (hk₀ : c ≤ 3 * lam₀ + 2 * mu₀)
    (hm : ∀ i, c ≤ mu i) (hk : ∀ i, c ≤ 3 * lam i + 2 * mu i)
    (remote T : Tensor 3) (Q : ι → symmetricTensors)
    (hmatch : ∀ i, MatchesInteriorStress (e i) lam₀ mu₀ (lam i) (mu i) remote 0 (Q i))
    (ε : ℝ) (hε : 0 < ε) :
    let E (i : ι) (t : ℝ) := (e i).translate (a i t)
    ∀ᶠ t in atTop, ∃ R : ℝ, ∀ r ≥ R, ∀ U : H10 (Metric.ball (0 : Vector 3) r),
      (∀ V : H10 (Metric.ball (0 : Vector 3) r),
        multipleInclusionLameForm (fun i => E i t) lam₀ mu₀ lam mu (U : G 3) V =
          multipleInclusionLoad (fun i => E i t) lam₀ mu₀ lam mu remote V) →
      let body := Metric.ball (0 : Vector 3) r
      let φ := volume.real (⋃ i, (E i t).interior) / volume.real body
      |((∫ x in body, contract (multipleInclusionStress (fun i => E i t) lam₀ mu₀ lam mu remote U x -
          LinearElasticity.stress lam₀ mu₀ remote) T) / volume.real body) / φ -
        (∑ i, volume.real (e i).interior * contract (-LinearElasticity.stress lam₀ mu₀ (Q i)) T) /
          (∑ i, volume.real (e i).interior)| ≤ ε := by
  intro E
  let g := ∑ i, volume.real (e i).interior
  let p := ∑ i, volume.real (e i).interior * contract (-LinearElasticity.stress lam₀ mu₀ (Q i)) T
  have hg : 0 < g := by
    inhabit ι
    have hi (i : ι) : 0 < volume.real (e i).interior :=
      ENNReal.toReal_pos
        ((e i).isOpen_interior.measure_pos volume ⟨(e i).center, (e i).center_mem_interior⟩).ne'
        (e i).volume_interior_lt_top.ne
    exact (hi default).trans_le
      (Finset.single_le_sum (f := fun i => volume.real (e i).interior)
        (fun i _ => (hi i).le) (Finset.mem_univ default))
  have ht := eventually_exists_radius_multipleInclusion_stressContrast e a hsep lam₀ mu₀
    lam mu c hc hm₀ hk₀ hm hk remote T Q hmatch (ε * g) (mul_pos hε hg)
  dsimp only at ht
  filter_upwards [ht, eventually_translatedInteriors_pairwiseDisjoint e a hsep] with t ht' hd
  obtain ⟨R₀, hR₀⟩ := ht'
  have hbounded : Bornology.IsBounded (⋃ i, (E i t).interior) :=
    Bornology.isBounded_iUnion.mpr fun i => (E i t).isBounded_interior
  obtain ⟨R₁, hR₁pos, hR₁⟩ := hbounded.subset_ball_lt 0 (0 : Vector 3)
  refine ⟨max R₀ R₁, ?_⟩
  intro r hr U hU
  have hr₁ : R₁ ≤ r := (le_max_right _ _).trans hr
  have hrpos : 0 < r := hR₁pos.trans_le hr₁
  let body := Metric.ball (0 : Vector 3) r
  have hsub (i : ι) : (E i t).interior ⊆ body :=
    (Set.subset_iUnion (fun i => (E i t).interior) i).trans (hR₁.trans (Metric.ball_subset_ball hr₁))
  have hvol : volume.real (⋃ i, (E i t).interior) = g := by
    rw [measureReal_iUnion_fintype hd (fun i => (E i t).isOpen_interior.measurableSet)
      (fun i => (E i t).volume_interior_lt_top.ne)]
    simp only [g, Measure.real, Ellipsoid.volume_interior_translate]
  have hbody : volume.real body ≠ 0 :=
    (ENNReal.toReal_pos (Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self hrpos⟩).ne'
      Metric.isBounded_ball.measure_lt_top.ne).ne'
  let J := multipleInclusionStressContrast (fun i => E i t) lam₀ mu₀ lam mu remote T U
  have hJ := integral_multipleInclusionStress_sub_background (fun i => E i t) lam₀ mu₀
    lam mu remote T Metric.isOpen_ball.measurableSet Metric.isBounded_ball hsub U
  change |((∫ x in body, contract (multipleInclusionStress (fun i => E i t) lam₀ mu₀ lam mu remote U x -
    LinearElasticity.stress lam₀ mu₀ remote) T) / volume.real body) /
      (volume.real (⋃ i, (E i t).interior) / volume.real body) - p / g| ≤ ε
  rw [hvol, hJ]
  change |(J / volume.real body) / (g / volume.real body) - p / g| ≤ ε
  rw [show (J / volume.real body) / (g / volume.real body) = J / g by field_simp,
    ← sub_div, abs_div, abs_of_pos hg, div_le_iff₀ hg]
  exact hR₀ r ((le_max_left _ _).trans hr) U hU

end LeanSolid.Elastostatics.Eshelby
