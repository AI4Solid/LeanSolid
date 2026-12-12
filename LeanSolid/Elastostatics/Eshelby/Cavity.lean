module

public import LeanSolid.Elastostatics.Eshelby.InhomogeneousFields
public import LeanSolid.Elastostatics.Eshelby.RigidInclusion

/-! # Traction-free ellipsoidal cavity in an infinite matrix -/

@[expose] public section

namespace LeanSolid.Elastostatics.Eshelby

open LeanSolid.Math Filter
open scoped Topology Matrix.Norms.Elementwise

/-- The zero-stiffness matching equation uniquely determines the
equivalent strain that cancels the interior stress for a prescribed remote strain. -/
theorem existsUnique_cavityEquivalentStrain (e : Ellipsoid) (lam mu : ℝ)
    (hμ : 0 < mu) (hb : 0 < 3 * lam + 2 * mu)
    (remote : Tensor 3) (hr : remote.transpose = remote) :
    ∃! Q : symmetricTensors, MatchesInteriorStress e lam mu 0 0 remote 0 Q := by
  let F := symmetricMatchingOperator e lam mu 0 0
  let b : symmetricTensors :=
    ⟨LinearElasticity.stress lam mu remote, LinearElasticity.stress_transpose _ _ _ hr⟩
  have hF := bijective_cavityMatchingOperator e lam mu hμ hb
  obtain ⟨Q, hQ⟩ := hF.2 b
  have he (P : symmetricTensors) :
      MatchesInteriorStress e lam mu 0 0 remote 0 P ↔ F P = b := by
    rw [matchesInteriorStress_iff_matchingOperator]
    have hz : LinearElasticity.stress 0 0 (remote - 0) = 0 := by simp [LinearElasticity.stress]
    rw [hz, sub_zero]
    change (F P : Tensor 3) = (b : Tensor 3) ↔ F P = b
    exact ⟨Subtype.ext, congrArg Subtype.val⟩
  exact ⟨Q, (he Q).2 hQ, fun P hP => hF.1 (((he P).1 hP).trans hQ.symm)⟩

/-- The matched cavity field satisfies the weak matrix equilibrium and
has a classical exterior stress trace with zero traction at every surface
point. The Fourier perturbation supplies a whole-space extension of the
exterior displacement. -/
theorem ellipsoidalCavity (e : Ellipsoid) (lam mu : ℝ)
    (hμ : 0 < mu) (hb : 0 < 3 * lam + 2 * mu)
    (remote : Tensor 3) (hr : remote.transpose = remote) :
    ∃ Q : symmetricTensors,
      MatchesInteriorStress e lam mu 0 0 remote 0 Q ∧
      (∀ P : symmetricTensors, MatchesInteriorStress e lam mu 0 0 remote 0 P → P = Q) ∧
      IsInhomogeneousEquilibrium e lam mu 0 0 remote 0
        (fourierEigenstrainDisplacement e lam mu Q hμ.ne' (by linarith)) ∧
      ∀ x : Vector 3, (∑ i, (e.normalized x i) ^ 2) = 1 →
        let τ := LinearElasticity.stress lam mu Q
        let u := normalizedEuclidean e x
        let σ := LinearElasticity.stress lam mu
          (remote + symPart (exteriorBoundaryGradient e lam mu τ u))
        Tendsto (fun y => LinearElasticity.stress lam mu
          (remote + LinearElasticity.strainField (angularDisplacement e lam mu τ) y))
          (𝓝[{y | 1 < ∑ i, (e.normalized y i) ^ 2}] x) (𝓝 σ) ∧
        σ.mulVec (reciprocalDirection e u) = 0 := by
  obtain ⟨Q, hQ, huniq⟩ := existsUnique_cavityEquivalentStrain e lam mu hμ hb remote hr
  refine ⟨Q, hQ, huniq,
    isInhomogeneousEquilibrium_of_matchesInteriorStress e lam mu 0 0 remote 0 Q
      Q.property hμ hb hQ, ?_⟩
  intro x hx
  obtain ⟨ht, htr⟩ := inhomogeneousStress_exteriorTrace_traction e lam mu 0 0 hμ hb remote 0 Q hQ x hx
  refine ⟨ht, ?_⟩
  simpa [LinearElasticity.stress] using htr

/-- The equivalent strains of positive-stiffness inclusions approach the
cavity equivalent strain when both inclusion Lamé moduli vanish in fixed proportion. -/
theorem tendsto_cavityEquivalentStrain {ι : Type*} {l : Filter ι}
    (e : Ellipsoid) (lam mu lam₁ mu₁ : ℝ)
    (hμ : 0 < mu) (hb : 0 < 3 * lam + 2 * mu)
    (remote : Tensor 3) (hr : remote.transpose = remote)
    (Q : symmetricTensors) (hQ : MatchesInteriorStress e lam mu 0 0 remote 0 Q)
    (δ : ι → ℝ) (q : ι → symmetricTensors) (hδ : Tendsto δ l (𝓝 0))
    (hm : ∀ᶠ a in l, MatchesInteriorStress e lam mu (δ a * lam₁) (δ a * mu₁) remote 0 (q a)) :
    Tendsto q l (𝓝 Q) := by
  let F := symmetricMatchingOperator e lam mu 0 0
  let E := (LinearEquiv.ofBijective F (bijective_cavityMatchingOperator e lam mu hμ hb)).toContinuousLinearEquiv
  let S := angularEshelby e lam mu
  let C := LinearElasticity.stiffness 3 lam mu
  let D := -(LinearElasticity.stiffness 3 lam₁ mu₁)
  let M : symmetricTensors →ₗ[ℝ] symmetricTensors :=
    ((D.comp S).comp symmetricTensors.subtype).codRestrict symmetricTensors (by
      intro P
      change (-LinearElasticity.stress lam₁ mu₁ (S P)).transpose = _
      rw [Matrix.transpose_neg, LinearElasticity.stress_transpose _ _ _
        (angularEshelby_symmetric e lam mu P)]
      rfl)
  let b : symmetricTensors := ⟨D remote, by
    change (-LinearElasticity.stress lam₁ mu₁ remote).transpose = _
    rw [Matrix.transpose_neg, LinearElasticity.stress_transpose _ _ _ hr]
    rfl⟩
  have hf (P : symmetricTensors) : (F P : Tensor 3) = C P - C (S P) := by
    change C P + (LinearElasticity.stress 0 0 (S P) - C (S P)) = _
    have hz : LinearElasticity.stress 0 0 (S P) = 0 := by simp [LinearElasticity.stress]
    rw [hz, zero_sub, sub_eq_add_neg]
  have hbase : C (S Q) - C Q = -C remote := by
    have h := hQ
    change C (remote + S Q - (Q : Tensor 3)) =
      LinearElasticity.stress 0 0 (remote + S Q - 0) at h
    have hz : LinearElasticity.stress 0 0 (remote + S Q - 0) = 0 := by simp [LinearElasticity.stress]
    rw [hz, map_sub, map_add, add_sub_assoc] at h
    exact eq_neg_of_add_eq_zero_right h
  apply tendsto_of_affine_linear_equation δ q Q b E M.toContinuousLinearMap hδ
  filter_upwards [hm] with a ha
  apply Subtype.ext
  let A := remote + S (q a)
  have hscale : LinearElasticity.stress (δ a * lam₁) (δ a * mu₁) A =
      -(δ a • D A) := by
    change LinearElasticity.stress (δ a * lam₁) (δ a * mu₁) A =
      -(δ a • -LinearElasticity.stress lam₁ mu₁ A)
    rw [smul_neg, neg_neg]
    have h₁ : δ a * lam₁ * A.trace = δ a * (lam₁ * A.trace) := by ring
    have h₂ : 2 * (δ a * mu₁) = δ a * (2 * mu₁) := by ring
    simp only [LinearElasticity.stress, h₁, h₂, smul_add, smul_smul]
  change C (A - (q a : Tensor 3)) =
    LinearElasticity.stress (δ a * lam₁) (δ a * mu₁) (A - 0) at ha
  rw [sub_zero, hscale] at ha
  change (F (q a - Q) : Tensor 3) = δ a • (D remote + D (S (q a)))
  rw [map_sub F]
  change (F (q a) : Tensor 3) - (F Q : Tensor 3) = _
  rw [hf, hf, ← map_add D]
  have hneg : δ a • D A = -C (A - (q a : Tensor 3)) := by
    simpa only [neg_neg] using (congrArg (fun T : Tensor 3 => -T) ha).symm
  rw [hneg]
  change C (q a) - C (S (q a)) - (C Q - C (S Q)) = -C (remote + S (q a) - (q a : Tensor 3))
  rw [map_sub, map_add]
  rw [show C (q a) - C (S (q a)) - (C Q - C (S Q)) =
    C (q a) - C (S (q a)) + (C (S Q) - C Q) by abel, hbase]
  abel

/-- The matched displacement and its weak gradient approach the cavity
field in the whole-space Sobolev graph norm. -/
theorem tendsto_cavityDisplacement {ι : Type*} {l : Filter ι}
    (e : Ellipsoid) (lam mu lam₁ mu₁ : ℝ)
    (hμ : 0 < mu) (hb : 0 < 3 * lam + 2 * mu)
    (remote : Tensor 3) (hr : remote.transpose = remote)
    (Q : symmetricTensors) (hQ : MatchesInteriorStress e lam mu 0 0 remote 0 Q)
    (δ : ι → ℝ) (q : ι → symmetricTensors) (hδ : Tendsto δ l (𝓝 0))
    (hm : ∀ᶠ a in l, MatchesInteriorStress e lam mu (δ a * lam₁) (δ a * mu₁) remote 0 (q a)) :
    Tendsto (fun a => fourierEigenstrainDisplacement e lam mu (q a) hμ.ne' (by linarith))
      l (𝓝 (fourierEigenstrainDisplacement e lam mu Q hμ.ne' (by linarith))) :=
  (fourierEigenstrainDisplacementCLM e lam mu hμ hb).continuous.continuousAt.tendsto.comp
    (tendsto_cavityEquivalentStrain e lam mu lam₁ mu₁ hμ hb remote hr Q hQ δ q hδ hm)

end LeanSolid.Elastostatics.Eshelby
