module

public import LeanSolid.Elastostatics.Eshelby.BackgroundWork
public import LeanSolid.Elastostatics.Eshelby.EquivalentInclusion
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Matrix.Normed

/-! # Equivalent strain and constrained equilibrium of a rigid ellipsoid -/

@[expose] public section

namespace LeanSolid.Elastostatics.Eshelby

open LeanSolid.Math MeasureTheory Sobolev Set Filter
open scoped Topology Matrix.Norms.Elementwise

/-- Any constant symmetric Cartesian strain on the inclusion is realized
there by a whole-space displacement with compactly supported representative. -/
theorem exists_weakStrainTensor_eqOn_interior (e : Ellipsoid) (A : Tensor 3)
    (hA : A.transpose = A) : ∃ V : WholeSpaceDisplacement,
    weakStrainTensor V =ᵐ[volume.restrict e.interior] fun _ => A := by
  obtain ⟨R, hR, hs⟩ := e.isBounded_interior.subset_ball_lt 0 (0 : Vector 3)
  let χ : ContDiffBump (0 : Vector 3) := ⟨R, R + 1, hR, by linarith⟩
  let L := (Matrix.toLin' A).toContinuousLinearMap
  let Li (i : Fin 3) : Vector 3 →L[ℝ] ℝ := (ContinuousLinearMap.proj i).comp L
  let f (i : Fin 3) (x : Vector 3) := Li i x
  let w (i : Fin 3) (x : Vector 3) := χ x * f i x
  have hc (i : Fin 3) : ContDiff ℝ (⊤ : ℕ∞) (w i) := χ.contDiff.mul (Li i).contDiff
  have hk (i : Fin 3) : HasCompactSupport (w i) := χ.hasCompactSupport.mul_right
  let s (i : Fin 3) := (hk i).toSchwartzMap (hc i)
  let V : WholeSpaceDisplacement := ⟨schwartzGraph s, schwartzGraph_mem_H10 s⟩
  have hrep (i : Fin 3) : (disp (V : G 3) i : Vector 3 → ℝ) =ᵐ[volume.restrict e.interior] f i := by
    change (((s i).toLp 2 volume : MeasureTheory.Lp ℝ 2 volume) : Vector 3 → ℝ) =ᵐ[_] _
    filter_upwards [ae_restrict_of_ae ((s i).coeFn_toLp 2 volume),
      ae_restrict_mem e.isOpen_interior.measurableSet] with x hx hxE
    change _ = w i x at hx
    rw [hx]
    change χ x * f i x = f i x
    rw [χ.one_of_mem_closedBall (Metric.ball_subset_closedBall (hs hxE)), one_mul]
  have hg (i j : Fin 3) : (grad (V : G 3) i j : Vector 3 → ℝ) =ᵐ[
      volume.restrict e.interior] fun _ => A i j := by
    have hd := grad_ae_eq_partialDeriv V.property e.isOpen_interior i j (Li i).contDiff (hrep i)
    filter_upwards [hd] with x hx
    rw [hx]
    change fderiv ℝ (Li i) x (Pi.single j 1) = A i j
    rw [ContinuousLinearMap.fderiv]
    change (A.mulVec (Pi.single j 1)) i = A i j
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  refine ⟨V, ?_⟩
  have hstrain (i j : Fin 3) : (strain (V : G 3) i j : Vector 3 → ℝ) =ᵐ[
      volume.restrict e.interior] fun _ => A i j := by
    let G := grad (V : Sobolev.G 3)
    rw [strain_apply]
    filter_upwards [ae_restrict_of_ae (Lp.coeFn_smul (1 / 2 : ℝ) (G i j + G j i)),
      ae_restrict_of_ae (Lp.coeFn_add (G i j) (G j i)), hg i j, hg j i] with x hs ha hij hji
    change ((1 / 2 : ℝ) • (G i j + G j i)) x = _
    rw [hs]
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul] at ha ⊢
    have hAij := congrFun (congrFun hA i) j
    change A j i = A i j at hAij
    rw [ha, hij, hji, hAij]
    ring
  filter_upwards [ae_all_iff.mpr (fun i => ae_all_iff.mpr (hstrain i))] with x hx
  funext i j
  exact hx i j

/-- A constant symmetric polarization whose work vanishes against every
localized test displacement is zero. -/
theorem eq_zero_of_polarizationLoad_zero (e : Ellipsoid) (τ : Tensor 3)
    (hτ : τ.transpose = τ)
    (h : ∀ V : WholeSpaceDisplacement, polarizationLoad e τ (V : G 3) = 0) : τ = 0 := by
  obtain ⟨V, hV⟩ := exists_weakStrainTensor_eqOn_interior e τ hτ
  have hs (i j : Fin 3) : (strain (V : G 3) i j : Vector 3 → ℝ) =ᵐ[
      volume.restrict e.interior] fun _ => τ i j :=
    hV.mono fun x hx => congrFun (congrFun hx i) j
  have hw := h V
  rw [polarizationLoad_eq_volume_mul_contract e τ τ (V : G 3) hs] at hw
  have hv : 0 < volume.real e.interior := by
    apply ENNReal.toReal_pos _ e.volume_interior_lt_top.ne
    exact (e.isOpen_interior.measure_pos volume ⟨e.center, e.center_mem_interior⟩).ne'
  by_contra hz
  exact (mul_pos hv (contract_self_pos τ hz)).ne' hw

/-- For physical Lamé moduli, a symmetric transformation with zero
constrained strain must itself vanish. -/
theorem eq_zero_of_angularEshelby_eq_zero (e : Ellipsoid) (lam mu : ℝ)
    (hμ : 0 < mu) (hbulk : 0 < 3 * lam + 2 * mu) (Q : Tensor 3)
    (hQ : Q.transpose = Q) (hS : angularEshelby e lam mu Q = 0) : Q = 0 := by
  have hLong : lam + 2 * mu ≠ 0 := by linarith
  let U := fourierEigenstrainDisplacement e lam mu Q hμ.ne' hLong
  have hzero := lameForm_fourierEigenstrainDisplacement_self e lam mu Q hQ hμ hbulk
  simp [hS, contract] at hzero
  change lameForm strain div mu lam (U : G 3) (U : G 3) = 0 at hzero
  rw [lameForm_self] at hzero
  have hk := congrArg (fun t : ℝ => mu * t) (korn_identity U.property)
  have hlam : 0 ≤ lam + mu := by linarith
  have hprod : mu * ‖grad (U : G 3)‖ ^ 2 = 0 := by
    nlinarith only [hzero, hk, mul_nonneg hlam (sq_nonneg ‖div (U : G 3)‖),
      mul_nonneg hμ.le (sq_nonneg ‖grad (U : G 3)‖)]
  have hg : grad (U : G 3) = 0 := by simpa [hμ.ne'] using hprod
  have hU := eq_zero_of_grad_eq_zero_wholeSpace U.property hg
  have he := (isEigenstrainEquilibrium_iff_polarizationLoad e lam mu Q U).mp
    (fourierEigenstrainDisplacement_equilibrium e lam mu Q hQ hμ.ne' hLong)
  have hτ : LinearElasticity.stress lam mu Q = 0 := by
    apply eq_zero_of_polarizationLoad_zero e _ (LinearElasticity.stress_transpose _ _ _ hQ)
    intro V
    rw [← he V, hU, map_zero, zero_apply]
  have hcomp := LinearElasticity.compliance_stress lam mu Q hμ.ne' (by simpa using hbulk.ne')
  rw [hτ] at hcomp
  exact hcomp.symm.trans (by simp [LinearElasticity.compliance])

/-- The equivalent strain for a rigid ellipsoid under a prescribed symmetric
remote strain is uniquely determined by cancellation of the interior strain. -/
theorem existsUnique_rigidEquivalentStrain (e : Ellipsoid) (lam mu : ℝ)
    (hμ : 0 < mu) (hbulk : 0 < 3 * lam + 2 * mu) (remote : Tensor 3)
    (hr : remote.transpose = remote) :
    ∃! Q : symmetricTensors, remote + angularEshelby e lam mu (Q : Tensor 3) = 0 := by
  let S : symmetricTensors →ₗ[ℝ] symmetricTensors :=
    ((angularEshelby e lam mu).comp symmetricTensors.subtype).codRestrict symmetricTensors
      (fun Q => angularEshelby_symmetric e lam mu Q)
  have hi : Function.Injective S := by
    intro P Q hPQ
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply eq_zero_of_angularEshelby_eq_zero e lam mu hμ hbulk _
    · rw [Matrix.transpose_sub, P.property, Q.property]
    · rw [map_sub, sub_eq_zero]
      exact congrArg Subtype.val hPQ
  let target : symmetricTensors := -⟨remote, hr⟩
  obtain ⟨Q, hQ⟩ := LinearMap.surjective_of_injective hi target
  have iff_target (P : symmetricTensors) :
      remote + angularEshelby e lam mu (P : Tensor 3) = 0 ↔ S P = target := by
    rw [add_eq_zero_iff_eq_neg']
    constructor
    · intro h
      apply Subtype.ext
      change angularEshelby e lam mu (P : Tensor 3) = -remote
      exact h
    · intro h
      exact congrArg Subtype.val h
  exact ⟨Q, (iff_target Q).mpr hQ, fun P hP => hi ((iff_target P).mp hP |>.trans hQ.symm)⟩

/-- In the rigid problem the total strain vanishes in the inclusion, and
the matrix does no virtual work against localized displacements whose
strain vanishes there. The uniform remote strain is prescribed separately;
the whole-space Lamé pairing acts on its localized perturbation. -/
def IsRigidInclusionEquilibrium (e : Ellipsoid) (lam mu : ℝ) (remote : Tensor 3)
    (U : WholeSpaceDisplacement) : Prop :=
  (inhomogeneousTotalStrain remote U =ᵐ[volume.restrict e.interior] fun _ => 0) ∧
  ∀ V : WholeSpaceDisplacement,
    (weakStrainTensor V =ᵐ[volume.restrict e.interior] fun _ => 0) →
    lameForm strain div mu lam (U : G 3) (V : G 3) = 0

/-- The equivalent eigenstrain which cancels the interior strain generates
a solution of the rigid inclusion's constrained virtual-work equations. -/
theorem isRigidInclusionEquilibrium_fourier (e : Ellipsoid) (lam mu : ℝ)
    (hμ : 0 < mu) (hbulk : 0 < 3 * lam + 2 * mu) (remote : Tensor 3)
    (Q : symmetricTensors) (hQ : remote + angularEshelby e lam mu (Q : Tensor 3) = 0) :
    let hLong : lam + 2 * mu ≠ 0 := by linarith
    IsRigidInclusionEquilibrium e lam mu remote
      (fourierEigenstrainDisplacement e lam mu Q hμ.ne' hLong) := by
  intro hLong
  let U := fourierEigenstrainDisplacement e lam mu Q hμ.ne' hLong
  constructor
  · have h (i j : Fin 3) := strain_fourierEigenstrainDisplacement_ae e lam mu Q hμ hbulk i j
    filter_upwards [ae_all_iff.mpr (fun i => ae_all_iff.mpr (h i))] with x hx
    have he : weakStrainTensor U x = angularEshelby e lam mu Q := by
      funext i j
      exact hx i j
    rw [inhomogeneousTotalStrain, he, hQ]
  · intro V hV
    have hp := (isEigenstrainEquilibrium_iff_polarizationLoad e lam mu Q U).mp
      (fourierEigenstrainDisplacement_equilibrium e lam mu Q Q.property hμ.ne' hLong)
    have hs (i j : Fin 3) : (strain (V : G 3) i j : Vector 3 → ℝ) =ᵐ[
        volume.restrict e.interior] fun _ => (0 : Tensor 3) i j :=
      hV.mono fun x hx => congrFun (congrFun hx i) j
    rw [hp V, polarizationLoad_eq_volume_mul_contract e _ 0 (V : G 3) hs]
    simp [contract]

/-- A rigid ellipsoid admits a constrained weak solution under any
uniform symmetric remote strain. -/
theorem exists_rigidInclusionEquilibrium (e : Ellipsoid) (lam mu : ℝ)
    (hμ : 0 < mu) (hbulk : 0 < 3 * lam + 2 * mu) (remote : Tensor 3)
    (hr : remote.transpose = remote) :
    ∃ U, IsRigidInclusionEquilibrium e lam mu remote U := by
  obtain ⟨Q, hQ, _⟩ := existsUnique_rigidEquivalentStrain e lam mu hμ hbulk remote hr
  exact ⟨_, isRigidInclusionEquilibrium_fourier e lam mu hμ hbulk remote Q hQ⟩

/-- Two rigid equilibria with the same remote strain coincide. Their
difference is an admissible virtual displacement with zero elastic energy. -/
theorem eq_of_rigidInclusionEquilibrium (e : Ellipsoid) (lam mu : ℝ)
    (hμ : 0 < mu) (hbulk : 0 < 3 * lam + 2 * mu) (remote : Tensor 3)
    {U V : WholeSpaceDisplacement} (hU : IsRigidInclusionEquilibrium e lam mu remote U)
    (hV : IsRigidInclusionEquilibrium e lam mu remote V) : U = V := by
  let W : WholeSpaceDisplacement := U - V
  have hw (i j : Fin 3) : (strain (W : G 3) i j : Vector 3 → ℝ) =ᵐ[volume.restrict e.interior]
      fun _ => (0 : Tensor 3) i j := by
    have hmap : strain (W : G 3) i j = strain (U : G 3) i j - strain (V : G 3) i j := by
      change strain ((U : G 3) - (V : G 3)) i j = _
      rw [map_sub]
      rfl
    rw [hmap]
    filter_upwards [hU.1, hV.1, ae_restrict_of_ae
      (Lp.coeFn_sub (strain (U : G 3) i j) (strain (V : G 3) i j))] with x hx hy hs
    have he : weakStrainTensor U x = weakStrainTensor V x :=
      add_left_cancel (hx.trans hy.symm)
    rw [hs]
    change weakStrainTensor U x i j - weakStrainTensor V x i j = 0
    rw [he, sub_self]
  have hw0 : weakStrainTensor W =ᵐ[volume.restrict e.interior] fun _ => 0 := by
    filter_upwards [ae_all_iff.mpr (fun i => ae_all_iff.mpr (hw i))] with x hx
    funext i j
    exact hx i j
  have hzero : lameForm strain div mu lam (W : G 3) (W : G 3) = 0 := by
    change lameForm strain div mu lam ((U : G 3) - (V : G 3)) (W : G 3) = 0
    rw [map_sub, sub_apply, hU.2 W hw0, hV.2 W hw0, sub_self]
  rw [lameForm_self] at hzero
  have hk := congrArg (fun t : ℝ => mu * t) (korn_identity W.property)
  have hlam : 0 ≤ lam + mu := by linarith
  have hprod : mu * ‖grad (W : G 3)‖ ^ 2 = 0 := by
    nlinarith only [hzero, hk, mul_nonneg hlam (sq_nonneg ‖div (W : G 3)‖),
      mul_nonneg hμ.le (sq_nonneg ‖grad (W : G 3)‖)]
  have hg : grad (W : G 3) = 0 := by simpa [hμ.ne'] using hprod
  have he := eq_zero_of_grad_eq_zero_wholeSpace W.property hg
  apply Subtype.ext
  exact sub_eq_zero.mp he

/-- Stress matching after division by the inclusion stiffness multiplier.
At zero inverse multiplier the inclusion law enforces zero elastic strain. -/
def RigidScaledMatch (e : Ellipsoid) (lam₀ mu₀ lam₁ mu₁ δ : ℝ)
    (remote Q : Tensor 3) : Prop :=
  let A := remote + angularEshelby e lam₀ mu₀ Q
  δ • LinearElasticity.stress lam₀ mu₀ (A - Q) = LinearElasticity.stress lam₁ mu₁ A

theorem rigidScaledMatch_iff_matchesInteriorStress (e : Ellipsoid)
    (lam₀ mu₀ lam₁ mu₁ δ : ℝ) (hδ : δ ≠ 0) (remote Q : Tensor 3) :
    RigidScaledMatch e lam₀ mu₀ lam₁ mu₁ δ remote Q ↔
      MatchesInteriorStress e lam₀ mu₀ (δ⁻¹ * lam₁) (δ⁻¹ * mu₁) remote 0 Q := by
  let A := remote + angularEshelby e lam₀ mu₀ Q
  have hscale : LinearElasticity.stress (δ⁻¹ * lam₁) (δ⁻¹ * mu₁) A =
      δ⁻¹ • LinearElasticity.stress lam₁ mu₁ A := by
    have h₁ : δ⁻¹ * lam₁ * A.trace = δ⁻¹ * (lam₁ * A.trace) := by ring
    have h₂ : 2 * (δ⁻¹ * mu₁) = δ⁻¹ * (2 * mu₁) := by ring
    simp only [LinearElasticity.stress, h₁, h₂, smul_add, smul_smul]
  change δ • LinearElasticity.stress lam₀ mu₀ (A - Q) = _ ↔
    LinearElasticity.stress lam₀ mu₀ (A - Q) = LinearElasticity.stress (δ⁻¹ * lam₁) (δ⁻¹ * mu₁) (A - 0)
  rw [sub_zero, hscale]
  constructor
  · intro h
    have he := congrArg (δ⁻¹ • · : Tensor 3 → Tensor 3) h
    simpa only [smul_smul, inv_mul_cancel₀ hδ, one_smul] using he
  · intro h
    have he := congrArg (δ • · : Tensor 3 → Tensor 3) h
    simpa only [smul_smul, mul_inv_cancel₀ hδ, one_smul] using he

/-- The zero-inverse-stiffness matching equation is exactly the rigid
interior constraint for any fixed positive reference inclusion stiffness. -/
theorem rigidScaledMatch_zero_iff (e : Ellipsoid) (lam₀ mu₀ lam₁ mu₁ : ℝ)
    (hμ₁ : 0 < mu₁) (hb₁ : 0 < 3 * lam₁ + 2 * mu₁) (remote Q : Tensor 3) :
    RigidScaledMatch e lam₀ mu₀ lam₁ mu₁ 0 remote Q ↔
      remote + angularEshelby e lam₀ mu₀ Q = 0 := by
  let A := remote + angularEshelby e lam₀ mu₀ Q
  change (0 : ℝ) • LinearElasticity.stress lam₀ mu₀ (A - Q) =
    LinearElasticity.stress lam₁ mu₁ A ↔ A = 0
  rw [zero_smul]
  constructor
  · intro h
    have hc := LinearElasticity.compliance_stress lam₁ mu₁ A hμ₁.ne' (by simpa using hb₁.ne')
    rw [← h] at hc
    exact hc.symm.trans (by simp [LinearElasticity.compliance])
  · intro h
    rw [h]
    simp [← LinearElasticity.stiffness_apply]

/-- Any limit of finite-stiffness matching strains as the inverse multiplier
tends to zero satisfies the rigid interior cancellation equation. -/
theorem rigidConstraint_of_tendsto_scaledMatch {ι : Type*} {l : Filter ι} [l.NeBot]
    (e : Ellipsoid) (lam₀ mu₀ lam₁ mu₁ : ℝ) (hμ₁ : 0 < mu₁) (hb₁ : 0 < 3 * lam₁ + 2 * mu₁)
    (remote Q : Tensor 3) (δ : ι → ℝ) (q : ι → Tensor 3)
    (hδ : Tendsto δ l (𝓝 0)) (hq : Tendsto q l (𝓝 Q))
    (hm : ∀ᶠ a in l, RigidScaledMatch e lam₀ mu₀ lam₁ mu₁ (δ a) remote (q a)) :
    remote + angularEshelby e lam₀ mu₀ Q = 0 := by
  let S := (angularEshelby e lam₀ mu₀).toContinuousLinearMap
  let C₀ := (LinearElasticity.stiffness 3 lam₀ mu₀).toContinuousLinearMap
  let C₁ := (LinearElasticity.stiffness 3 lam₁ mu₁).toContinuousLinearMap
  have ha : Tendsto (fun a => remote + S (q a)) l (𝓝 (remote + S Q)) :=
    tendsto_const_nhds.add (S.continuous.continuousAt.tendsto.comp hq)
  have h₀ := hδ.smul (C₀.continuous.continuousAt.tendsto.comp (ha.sub hq))
  have h₁ := C₁.continuous.continuousAt.tendsto.comp ha
  have he : (fun a => δ a • C₀ (remote + S (q a) - q a)) =ᶠ[l]
      fun a => C₁ (remote + S (q a)) := hm
  exact (rigidScaledMatch_zero_iff e lam₀ mu₀ lam₁ mu₁ hμ₁ hb₁ remote Q).mp
    (tendsto_nhds_unique (h₀.congr' he) h₁)

/-- A small linear perturbation of an invertible matching equation gives
convergence to its endpoint, without assuming boundedness of the solutions. -/
theorem tendsto_of_small_linear_residual {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : Filter ι} (δ : ι → ℝ) (q : ι → E) (q₀ b : E) (L : E →L[ℝ] E)
    (hδ : Tendsto δ l (𝓝 0))
    (hq : ∀ᶠ a in l, q a - q₀ = δ a • (b + L (q a - q₀))) :
    Tendsto q l (𝓝 q₀) := by
  have hn : Tendsto (fun a => ‖δ a‖) l (𝓝 0) := by simpa only [norm_zero] using hδ.norm
  have hs : Tendsto (fun a => ‖δ a‖ * ‖L‖) l (𝓝 0) := by
    simpa only [zero_mul] using hn.mul (tendsto_const_nhds (x := ‖L‖))
  have hbound : ∀ᶠ a in l, ‖q a - q₀‖ ≤ 2 * ‖δ a‖ * ‖b‖ := by
    filter_upwards [hq, hs.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with a ha hs'
    let z := q a - q₀
    have he : ‖z‖ ≤ ‖δ a‖ * (‖b‖ + ‖L‖ * ‖z‖) := calc
      ‖z‖ = ‖δ a‖ * ‖b + L z‖ := (congrArg norm ha).trans (norm_smul _ _)
      _ ≤ ‖δ a‖ * (‖b‖ + ‖L‖ * ‖z‖) :=
        mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
          (add_le_add le_rfl (L.le_opNorm z))) (norm_nonneg _)
    have hsmall : ‖δ a‖ * ‖L‖ ≤ 1 / 2 := le_of_lt hs'
    have hp := mul_le_mul_of_nonneg_right hsmall (norm_nonneg z)
    change ‖z‖ ≤ _
    nlinarith only [he, hp]
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun a => norm_nonneg (q a - q₀)) hbound ?_
  have he := (tendsto_const_nhds (x := (2 : ℝ))).mul (hn.mul (tendsto_const_nhds (x := ‖b‖)))
  simpa only [zero_mul, mul_zero, mul_assoc] using he

/-- Solutions of an affine family of linear equations converge as the
perturbation goes to zero when the endpoint operator is invertible. -/
theorem tendsto_of_affine_linear_equation {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : Filter ι} (δ : ι → ℝ) (q : ι → E) (q₀ b : E) (S : E ≃L[ℝ] E)
    (M : E →L[ℝ] E) (hδ : Tendsto δ l (𝓝 0))
    (hq : ∀ᶠ a in l, S (q a - q₀) = δ a • (b + M (q a))) :
    Tendsto q l (𝓝 q₀) := by
  apply tendsto_of_small_linear_residual δ q q₀ (S.symm (b + M q₀))
    (S.symm.toContinuousLinearMap.comp M) hδ
  filter_upwards [hq] with a ha
  have he : b + M (q a) = (b + M q₀) + M (q a - q₀) := by
    rw [map_sub]
    abel
  have h := congrArg S.symm ha
  rw [S.symm_apply_apply, map_smul, he, map_add] at h
  exact h

/-- As the inverse inclusion stiffness multiplier tends to zero, the
matched equivalent strains converge to the rigid equivalent strain. -/
theorem tendsto_rigidEquivalentStrain {ι : Type*} {l : Filter ι}
    (e : Ellipsoid) (lam₀ mu₀ lam₁ mu₁ : ℝ)
    (hμ₀ : 0 < mu₀) (hb₀ : 0 < 3 * lam₀ + 2 * mu₀)
    (hμ₁ : 0 < mu₁) (hb₁ : 0 < 3 * lam₁ + 2 * mu₁)
    (remote : Tensor 3) (hr : remote.transpose = remote)
    (Q : symmetricTensors) (hQ : remote + angularEshelby e lam₀ mu₀ (Q : Tensor 3) = 0)
    (δ : ι → ℝ) (q : ι → symmetricTensors) (hδ : Tendsto δ l (𝓝 0))
    (hm : ∀ᶠ a in l, RigidScaledMatch e lam₀ mu₀ lam₁ mu₁ (δ a) remote (q a)) :
    Tendsto q l (𝓝 Q) := by
  let S := angularEshelby e lam₀ mu₀
  let C₀ := LinearElasticity.stiffness 3 lam₀ mu₀
  let C₁ := LinearElasticity.stiffness 3 lam₁ mu₁
  let T : symmetricTensors →ₗ[ℝ] symmetricTensors :=
    ((C₁.comp S).comp symmetricTensors.subtype).codRestrict symmetricTensors (fun P =>
      LinearElasticity.stress_transpose _ _ _ (angularEshelby_symmetric e lam₀ mu₀ P))
  have hT : Function.Injective T := by
    intro P R hPR
    have he : C₁ (S (P : Tensor 3)) = C₁ (S (R : Tensor 3)) := congrArg Subtype.val hPR
    have hc := congrArg (LinearElasticity.compliance lam₁ mu₁) he
    change LinearElasticity.compliance lam₁ mu₁ (LinearElasticity.stress lam₁ mu₁ (S P)) =
      LinearElasticity.compliance lam₁ mu₁ (LinearElasticity.stress lam₁ mu₁ (S R)) at hc
    rw [LinearElasticity.compliance_stress _ _ _ hμ₁.ne' (by simpa using hb₁.ne'),
      LinearElasticity.compliance_stress _ _ _ hμ₁.ne' (by simpa using hb₁.ne')] at hc
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply eq_zero_of_angularEshelby_eq_zero e lam₀ mu₀ hμ₀ hb₀ _
    · rw [Matrix.transpose_sub, P.property, R.property]
    · change S ((P : Tensor 3) - (R : Tensor 3)) = 0
      rw [map_sub, hc, sub_self]
  let E := (LinearEquiv.ofBijective T ⟨hT, LinearMap.surjective_of_injective hT⟩).toContinuousLinearEquiv
  let M : symmetricTensors →ₗ[ℝ] symmetricTensors :=
    ((C₀.comp (S - LinearMap.id)).comp symmetricTensors.subtype).codRestrict symmetricTensors (by
      intro P
      have hp : (S (P : Tensor 3) - (P : Tensor 3)).transpose = S (P : Tensor 3) - (P : Tensor 3) := by
        rw [Matrix.transpose_sub, angularEshelby_symmetric, P.property]
      exact LinearElasticity.stress_transpose _ _ _ hp)
  let b : symmetricTensors := ⟨C₀ remote, LinearElasticity.stress_transpose _ _ _ hr⟩
  apply tendsto_of_affine_linear_equation δ q Q b E M.toContinuousLinearMap hδ
  filter_upwards [hm] with a ha
  apply Subtype.ext
  change C₁ (S ((q a : Tensor 3) - (Q : Tensor 3))) =
    δ a • (C₀ remote + C₀ (S (q a : Tensor 3) - (q a : Tensor 3)))
  have hrQ : S (Q : Tensor 3) = -remote := add_eq_zero_iff_eq_neg'.mp hQ
  change δ a • C₀ (remote + S (q a : Tensor 3) - (q a : Tensor 3)) =
    C₁ (remote + S (q a : Tensor 3)) at ha
  rw [map_sub S, hrQ, sub_neg_eq_add, add_comm (S (q a : Tensor 3)), ← ha,
    add_sub_assoc, map_add]

/-- Along a family whose positive inclusion stiffness multiplier tends to
infinity, the two-phase equivalent strain converges to the rigid one. -/
theorem tendsto_rigidEquivalentStrain_atTop (e : Ellipsoid) (lam₀ mu₀ lam₁ mu₁ : ℝ)
    (hμ₀ : 0 < mu₀) (hb₀ : 0 < 3 * lam₀ + 2 * mu₀)
    (hμ₁ : 0 < mu₁) (hb₁ : 0 < 3 * lam₁ + 2 * mu₁)
    (remote : Tensor 3) (hr : remote.transpose = remote)
    (Q : symmetricTensors) (hQ : remote + angularEshelby e lam₀ mu₀ (Q : Tensor 3) = 0)
    (q : ℝ → symmetricTensors)
    (hm : ∀ᶠ t in atTop, MatchesInteriorStress e lam₀ mu₀ (t * lam₁) (t * mu₁) remote 0 (q t)) :
    Tendsto q atTop (𝓝 Q) := by
  apply tendsto_rigidEquivalentStrain e lam₀ mu₀ lam₁ mu₁ hμ₀ hb₀ hμ₁ hb₁ remote hr Q hQ
    (fun t : ℝ => t⁻¹) q tendsto_inv_atTop_zero
  filter_upwards [hm, eventually_gt_atTop (0 : ℝ)] with t ht hpos
  apply (rigidScaledMatch_iff_matchesInteriorStress e lam₀ mu₀ lam₁ mu₁ t⁻¹
    (inv_ne_zero hpos.ne') remote (q t)).mpr
  simpa only [inv_inv] using ht

/-- The Fourier equilibrium depends continuously and linearly on the
prescribed symmetric eigenstrain in the whole-space Sobolev graph. -/
noncomputable def fourierEigenstrainDisplacementCLM (e : Ellipsoid) (lam mu : ℝ)
    (hμ : 0 < mu) (hb : 0 < 3 * lam + 2 * mu) :
    symmetricTensors →L[ℝ] WholeSpaceDisplacement := by
  have hLong : lam + 2 * mu ≠ 0 := by linarith
  let F (P : symmetricTensors) :=
    fourierEigenstrainDisplacement e lam mu (P : Tensor 3) hμ.ne' hLong
  have he (P : symmetricTensors) :=
    fourierEigenstrainDisplacement_equilibrium e lam mu (P : Tensor 3) P.property hμ.ne' hLong
  have hw (P : symmetricTensors) := (isEigenstrainEquilibrium_iff_polarizationLoad ..).mp (he P)
  refine LinearMap.toContinuousLinearMap
    { toFun := F
      map_add' := ?_
      map_smul' := ?_ }
  · intro P R
    apply eq_of_eigenstrainEquilibrium hμ hb (he (P + R))
    apply (isEigenstrainEquilibrium_iff_polarizationLoad ..).mpr
    intro V
    change lameForm strain div mu lam ((F P : G 3) + (F R : G 3)) (V : G 3) =
      polarizationLoad e (LinearElasticity.stress lam mu ((P : Tensor 3) + (R : Tensor 3))) (V : G 3)
    rw [map_add, add_apply, hw P V, hw R V, LinearElasticity.stress_add]
    simp only [polarizationLoad_eq_contract_integral]
    exact (contract_add_left _ _ _).symm
  · intro c P
    apply eq_of_eigenstrainEquilibrium hμ hb (he (c • P))
    apply (isEigenstrainEquilibrium_iff_polarizationLoad ..).mpr
    intro V
    change lameForm strain div mu lam (c • (F P : G 3)) (V : G 3) =
      polarizationLoad e (LinearElasticity.stress lam mu (c • (P : Tensor 3))) (V : G 3)
    rw [map_smul, smul_apply, hw P V, LinearElasticity.stress_smul]
    simp only [polarizationLoad_eq_contract_integral, smul_eq_mul]
    exact (contract_smul_left _ _ _).symm

/-- The localized displacement perturbations converge to the rigid
ellipsoid's perturbation in the whole-space Sobolev graph norm. -/
theorem tendsto_rigidDisplacement_atTop (e : Ellipsoid) (lam₀ mu₀ lam₁ mu₁ : ℝ)
    (hμ₀ : 0 < mu₀) (hb₀ : 0 < 3 * lam₀ + 2 * mu₀)
    (hμ₁ : 0 < mu₁) (hb₁ : 0 < 3 * lam₁ + 2 * mu₁)
    (remote : Tensor 3) (hr : remote.transpose = remote)
    (Q : symmetricTensors) (hQ : remote + angularEshelby e lam₀ mu₀ (Q : Tensor 3) = 0)
    (q : ℝ → symmetricTensors)
    (hm : ∀ᶠ t in atTop, MatchesInteriorStress e lam₀ mu₀ (t * lam₁) (t * mu₁) remote 0 (q t)) :
    Tendsto (fun t => fourierEigenstrainDisplacement e lam₀ mu₀ (q t) hμ₀.ne' (by linarith))
      atTop (𝓝 (fourierEigenstrainDisplacement e lam₀ mu₀ Q hμ₀.ne' (by linarith))) :=
  (fourierEigenstrainDisplacementCLM e lam₀ mu₀ hμ₀ hb₀).continuous.continuousAt.tendsto.comp
    (tendsto_rigidEquivalentStrain_atTop e lam₀ mu₀ lam₁ mu₁ hμ₀ hb₀ hμ₁ hb₁ remote hr Q hQ q hm)

end LeanSolid.Elastostatics.Eshelby
