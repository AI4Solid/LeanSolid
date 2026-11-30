module

public import LeanSolid.Elastostatics.Sobolev.RectangleWeak
public import LeanSolid.Elastostatics.Sobolev.DomainGraph
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Tactic.FinCases

/-! # Transport from the rectangular bulk graph to indexed domain coordinates -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ContDiff InnerProductSpace

namespace LeanSolid.Elastostatics.Rectangle

open LeanSolid.Math
open LeanSolid.Elastostatics.Sobolev

/-- The rectangle's bulk region expressed in the domain graph's indexed coordinates. -/
def coordinateBody (a b L : ℝ) : Set (Fin 2 → ℝ) :=
  MeasurableEquiv.finTwoArrow ⁻¹' (Icc a b ×ˢ Ioc 0 L)

theorem coordinateBody_isBounded (a b L : ℝ) : Bornology.IsBounded (coordinateBody a b L) := by
  let e := ContinuousLinearEquiv.finTwoArrow ℝ ℝ
  have hc : IsCompact (e.symm '' (Icc a b ×ˢ Icc 0 L)) :=
    (isCompact_Icc.prod isCompact_Icc).image e.symm.continuous
  refine hc.isBounded.subset ?_
  intro x hx
  change e x ∈ Icc a b ×ˢ Ioc 0 L at hx
  exact ⟨e x, ⟨hx.1, Ioc_subset_Icc_self hx.2⟩, e.symm_apply_apply x⟩

/-- The product and indexed-coordinate bulk measures agree under the coordinate map. -/
theorem coordinateBody_measurePreserving (a b L : ℝ) :
    MeasurePreserving (MeasurableEquiv.finTwoArrow : (Fin 2 → ℝ) → ℝ × ℝ)
      (volume.restrict (coordinateBody a b L)) (bulkMeasure a b L) := by
  rw [bulkMeasure, Measure.prod_restrict]
  exact (volume_preserving_finTwoArrow ℝ).restrict_preimage_emb
    MeasurableEquiv.finTwoArrow.measurableEmbedding _

/-- Pull a rectangular bulk scalar back to indexed coordinates isometrically. -/
def toDomainScalar (a b L : ℝ) : Interior a b L →ₗᵢ[ℝ] Domain.Scalar (coordinateBody a b L) :=
  Lp.compMeasurePreservingₗᵢ ℝ _ (coordinateBody_measurePreserving a b L)

/-- Transport the entire rectangular bulk graph to indexed coordinates.
The rectangular derivative columns become matrix entries with displacement
component first and derivative direction second. -/
def toDomainJet (a b L : ℝ) : Graph a b L →ₗᵢ[ℝ] Domain.Jet (coordinateBody a b L) where
  toFun G := WithLp.toLp 2
    (WithLp.toLp 2 fun i => toDomainScalar a b L (G.fst i),
      WithLp.toLp 2 fun i => WithLp.toLp 2 fun j =>
        toDomainScalar a b L (derivativeEntry i j G))
  map_add' G H := by
    apply WithLp.ofLp_injective
    apply Prod.ext
    · apply PiLp.ext
      intro i
      change toDomainScalar a b L (G.fst i + H.fst i) =
        toDomainScalar a b L (G.fst i) + toDomainScalar a b L (H.fst i)
      exact map_add _ _ _
    · apply PiLp.ext
      intro i
      apply PiLp.ext
      intro j
      change toDomainScalar a b L (derivativeEntry i j (G + H)) =
        toDomainScalar a b L (derivativeEntry i j G) +
          toDomainScalar a b L (derivativeEntry i j H)
      rw [map_add, map_add]
  map_smul' c G := by
    apply WithLp.ofLp_injective
    apply Prod.ext
    · apply PiLp.ext
      intro i
      change toDomainScalar a b L (c • G.fst i) = c • toDomainScalar a b L (G.fst i)
      exact map_smul _ _ _
    · apply PiLp.ext
      intro i
      apply PiLp.ext
      intro j
      change toDomainScalar a b L (derivativeEntry i j (c • G)) =
        c • toDomainScalar a b L (derivativeEntry i j G)
      rw [map_smul, map_smul]
  norm_map' G := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp only [WithLp.prod_norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    change (∑ i, ‖toDomainScalar a b L (G.fst i)‖ ^ 2) +
        ∑ i, ∑ j, ‖toDomainScalar a b L (derivativeEntry i j G)‖ ^ 2 =
      (∑ i, ‖G.fst i‖ ^ 2) +
        ((∑ i, ‖G.snd.fst i‖ ^ 2) + ∑ i, ‖G.snd.snd i‖ ^ 2)
    simp only [LinearIsometry.norm_map]
    congr 1
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp [Fin.sum_univ_two, derivativeEntry, gradient]

theorem toDomainJet_fst {a b L : ℝ} (G : Graph a b L) (i : Fin 2) :
    (toDomainJet a b L G).fst i = toDomainScalar a b L (G.fst i) := rfl

theorem toDomainJet_snd {a b L : ℝ} (G : Graph a b L) (i j : Fin 2) :
    (toDomainJet a b L G).snd i j = toDomainScalar a b L (derivativeEntry i j G) := rfl

/-- Interpret a smooth bottom-fixed trial as a smooth indexed-coordinate field.
Rectangle trials are only required to be C¹, so membership in the domain
graph's smooth generating space uses the additional smoothness hypothesis. -/
def toDomainSmooth {a b : ℝ} (u : Trials a b)
    (hu : ∀ i, ContDiff ℝ ∞ (u i).val) : Domain.smoothFields 2 :=
  ⟨fun i => (u i).val ∘ ContinuousLinearEquiv.finTwoArrow ℝ ℝ,
    fun i => (hu i).comp (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).contDiff⟩

/-- The chain rule sends coordinate derivatives to the rectangle's two column directions. -/
theorem partialDeriv_finTwoArrow {f : ℝ × ℝ → ℝ} (hf : Differentiable ℝ f)
    (j : Fin 2) (x : Fin 2 → ℝ) :
    partialDeriv (f ∘ ContinuousLinearEquiv.finTwoArrow ℝ ℝ) j x =
      fderiv ℝ f (ContinuousLinearEquiv.finTwoArrow ℝ ℝ x)
        (if j = 0 then (1, 0) else (0, 1)) := by
  let e := ContinuousLinearEquiv.finTwoArrow ℝ ℝ
  change fderiv ℝ (f ∘ e) x (Pi.single j 1) = fderiv ℝ f (e x) _
  rw [fderiv_comp x (hf (e x)) e.differentiableAt, e.fderiv]
  change fderiv ℝ f (e x) (e (Pi.single j 1)) = _
  congr 1
  fin_cases j
  · change (((Pi.single 0 (1 : ℝ) : Fin 2 → ℝ) 0),
      ((Pi.single 0 (1 : ℝ) : Fin 2 → ℝ) 1)) = _
    simp [Pi.single]
  · change (((Pi.single 1 (1 : ℝ) : Fin 2 → ℝ) 0),
      ((Pi.single 1 (1 : ℝ) : Fin 2 → ℝ) 1)) = _
    simp [Pi.single]

/-- Identify the transported L² class by its almost-everywhere representative. -/
theorem toDomainScalar_eq_of_ae {a b L : ℝ} (g : Interior a b L)
    {f : ℝ × ℝ → ℝ} (hg : ⇑g =ᵐ[bulkMeasure a b L] f)
    (k : Domain.Scalar (coordinateBody a b L))
    (hk : ⇑k =ᵐ[volume.restrict (coordinateBody a b L)] f ∘ MeasurableEquiv.finTwoArrow) :
    toDomainScalar a b L g = k := by
  apply Lp.ext
  exact (Lp.coeFn_compMeasurePreserving g (coordinateBody_measurePreserving a b L)).trans
    (((coordinateBody_measurePreserving a b L).quasiMeasurePreserving.ae_eq_comp hg).trans hk.symm)

/-- The two smooth graphs agree componentwise after transporting bulk L² classes. -/
theorem smoothGraph_trialGraph_components {a b L : ℝ} (u : Trials a b)
    (hu : ∀ i, ContDiff ℝ ∞ (u i).val) (i j : Fin 2) :
    let w := Domain.smoothGraph (coordinateBody_isBounded a b L) (toDomainSmooth u hu)
    toDomainScalar a b L ((trialGraph a b L u).fst i) = w.fst i ∧
      toDomainScalar a b L (derivativeEntry i j (trialGraph a b L u)) = w.snd i j := by
  let hB := coordinateBody_isBounded a b L
  let w := toDomainSmooth u hu
  have hg := trialGraph_components a b L u i
  constructor
  · rw [hg.1]
    exact toDomainScalar_eq_of_ae _ (valueMap_ae (u i)) _
      (Domain.smoothComponent hB w i).coeFn_toLp
  · have hder : derivativeEntry i j (trialGraph a b L u) =
        derivativeMap a b L (if j = 0 then (1, 0) else (0, 1)) (u i) := by
      fin_cases j
      · simpa [derivativeEntry, gradient] using hg.2.1
      · simpa [derivativeEntry, gradient] using hg.2.2
    rw [hder]
    apply toDomainScalar_eq_of_ae _ (derivativeMap_ae (u i) _) _
    refine (Domain.smoothDerivative hB w i j).coeFn_toLp.trans ?_
    exact Filter.Eventually.of_forall
      (partialDeriv_finTwoArrow ((u i).property.1.differentiable one_ne_zero) j)

/-- Transport of a smooth trial agrees with the indexed-coordinate smooth graph. -/
theorem toDomainJet_trialGraph {a b L : ℝ} (u : Trials a b)
    (hu : ∀ i, ContDiff ℝ ∞ (u i).val) :
    toDomainJet a b L (trialGraph a b L u) =
      Domain.smoothGraph (coordinateBody_isBounded a b L) (toDomainSmooth u hu) := by
  apply WithLp.ofLp_injective
  apply Prod.ext
  · apply PiLp.ext
    intro i
    exact (smoothGraph_trialGraph_components u hu i 0).1
  · apply PiLp.ext
    intro i
    apply PiLp.ext
    intro j
    exact (smoothGraph_trialGraph_components u hu i j).2

/-- Any bulk graph approximable by smooth bottom-fixed trials transports into
the domain's completed H¹ graph. -/
theorem toDomainJet_mem_H1_of_mem_closure {a b L : ℝ} {G : Graph a b L}
    (hG : G ∈ closure (Set.range fun u : {u : Trials a b // ∀ i, ContDiff ℝ ∞ (u i).val} =>
      trialGraph a b L u.val)) :
    toDomainJet a b L G ∈ Domain.H1 (coordinateBody_isBounded a b L) := by
  let hB := coordinateBody_isBounded a b L
  have hclosed : IsClosed (Domain.H1 hB : Set (Domain.Jet (coordinateBody a b L))) := by
    unfold Domain.H1
    exact Submodule.isClosed_topologicalClosure _
  change G ∈ (toDomainJet a b L) ⁻¹' (Domain.H1 hB : Set _)
  apply closure_minimal ?_ (hclosed.preimage (toDomainJet a b L).continuous) hG
  rintro _ ⟨u, rfl⟩
  change toDomainJet a b L (trialGraph a b L u.val) ∈ Domain.H1 (coordinateBody_isBounded a b L)
  rw [toDomainJet_trialGraph u.val u.property]
  exact Submodule.le_topologicalClosure _ ⟨toDomainSmooth u.val u.property, rfl⟩

/-- The scalar transport commutes with taking the symmetric part. -/
theorem toDomainJet_strain {a b L : ℝ} (G : Graph a b L) (i j : Fin 2) :
    toDomainScalar a b L (rectangleStrain G i j) =
      (1 / 2 : ℝ) • ((toDomainJet a b L G).snd i j + (toDomainJet a b L G).snd j i) := by
  rw [rectangleStrain_apply, map_smul, map_add, toDomainJet_snd, toDomainJet_snd]

/-- The scalar transport commutes with taking the trace of the gradient. -/
theorem toDomainJet_div {a b L : ℝ} (G : Graph a b L) :
    toDomainScalar a b L (rectangleDiv G) =
      (toDomainJet a b L G).snd 0 0 + (toDomainJet a b L G).snd 1 1 := by
  rw [rectangleDiv_apply, map_add, toDomainJet_snd, toDomainJet_snd]

/-- After the same transport, the rectangular strain entries are the symmetric
part of the indexed-coordinate gradient. -/
theorem smoothGraph_trialGraph_strain {a b L : ℝ} (u : Trials a b)
    (hu : ∀ i, ContDiff ℝ ∞ (u i).val) (i j : Fin 2) :
    let w := Domain.smoothGraph (coordinateBody_isBounded a b L) (toDomainSmooth u hu)
    toDomainScalar a b L (rectangleStrain (trialGraph a b L u) i j) =
      (1 / 2 : ℝ) • (w.snd i j + w.snd j i) := by
  dsimp only
  rw [← toDomainJet_trialGraph u hu]
  exact toDomainJet_strain _ i j

/-- The rectangular divergence transports to the trace of the indexed-coordinate gradient. -/
theorem smoothGraph_trialGraph_div {a b L : ℝ} (u : Trials a b)
    (hu : ∀ i, ContDiff ℝ ∞ (u i).val) :
    let w := Domain.smoothGraph (coordinateBody_isBounded a b L) (toDomainSmooth u hu)
    toDomainScalar a b L (rectangleDiv (trialGraph a b L u)) =
      w.snd 0 0 + w.snd 1 1 := by
  dsimp only
  rw [← toDomainJet_trialGraph u hu]
  exact toDomainJet_div _

/-- Embed a rectangular trial into the completed bottom-fixed space. -/
def bottomFixedTrial (a b L : ℝ) (u : Trials a b) : bottomFixedSpace a b L :=
  ⟨trialGraph a b L u, Submodule.le_topologicalClosure _ ⟨u, rfl⟩⟩

/-- The Lamé form on the completed rectangle space has the same integral
expression in its transported indexed-coordinate bulk graph. -/
theorem rectangleLameForm_toDomainJet_integral {a b L : ℝ} (μ lam : ℝ)
    (u v : bottomFixedSpace a b L) :
    let Ω := coordinateBody a b L
    let U := toDomainJet a b L u.val
    let V := toDomainJet a b L v.val
    let ε (W : Domain.Jet Ω) (i j : Fin 2) : Domain.Scalar Ω :=
      (1 / 2 : ℝ) • (W.snd i j + W.snd j i)
    let d (W : Domain.Jet Ω) : Domain.Scalar Ω := W.snd 0 0 + W.snd 1 1
    rectangleLameForm μ lam u v =
      2 * μ * (∑ i, ∑ j, ∫ x in Ω, ε U i j x * ε V i j x) +
        lam * (∫ x in Ω, d U x * d V x) := by
  let Ω := coordinateBody a b L
  let U := toDomainJet a b L u.val
  let V := toDomainJet a b L v.val
  let ε (W : Domain.Jet Ω) (i j : Fin 2) : Domain.Scalar Ω :=
    (1 / 2 : ℝ) • (W.snd i j + W.snd j i)
  let d (W : Domain.Jet Ω) : Domain.Scalar Ω := W.snd 0 0 + W.snd 1 1
  change rectangleLameForm μ lam u v =
    2 * μ * (∑ i, ∑ j, ∫ x in Ω, ε U i j x * ε V i j x) +
      lam * (∫ x in Ω, d U x * d V x)
  rw [rectangleLameForm, Sobolev.lameForm_apply]
  change 2 * μ * ⟪rectangleStrain u.val, rectangleStrain v.val⟫_ℝ +
      lam * ⟪rectangleDiv u.val, rectangleDiv v.val⟫_ℝ = _
  have hstrain (i j : Fin 2) :
      ⟪rectangleStrain u.val i j, rectangleStrain v.val i j⟫_ℝ =
        ⟪ε U i j, ε V i j⟫_ℝ := by
    rw [← (toDomainScalar a b L).inner_map_map, toDomainJet_strain, toDomainJet_strain]
  have hdiv : ⟪rectangleDiv u.val, rectangleDiv v.val⟫_ℝ = ⟪d U, d V⟫_ℝ := by
    rw [← (toDomainScalar a b L).inner_map_map, toDomainJet_div, toDomainJet_div]
  simp only [PiLp.inner_apply, hstrain, hdiv, L2.inner_def, Real.inner_apply]

/-- On smooth rectangle trials, the Lamé form equals the integral pairing of
the symmetric gradients and divergences in the general domain coordinates. -/
theorem rectangleLameForm_smooth_integral {a b L : ℝ} (μ lam : ℝ) (u v : Trials a b)
    (hu : ∀ i, ContDiff ℝ ∞ (u i).val) (hv : ∀ i, ContDiff ℝ ∞ (v i).val) :
    let Ω := coordinateBody a b L
    let U := Domain.smoothGraph (coordinateBody_isBounded a b L) (toDomainSmooth u hu)
    let V := Domain.smoothGraph (coordinateBody_isBounded a b L) (toDomainSmooth v hv)
    let ε (W : Domain.Jet Ω) (i j : Fin 2) : Domain.Scalar Ω :=
      (1 / 2 : ℝ) • (W.snd i j + W.snd j i)
    let d (W : Domain.Jet Ω) : Domain.Scalar Ω := W.snd 0 0 + W.snd 1 1
    rectangleLameForm μ lam (bottomFixedTrial a b L u) (bottomFixedTrial a b L v) =
      2 * μ * (∑ i, ∑ j, ∫ x in Ω, ε U i j x * ε V i j x) +
        lam * (∫ x in Ω, d U x * d V x) := by
  simpa only [bottomFixedTrial, toDomainJet_trialGraph u hu, toDomainJet_trialGraph v hv] using
    rectangleLameForm_toDomainJet_integral μ lam (bottomFixedTrial a b L u)
      (bottomFixedTrial a b L v)

end LeanSolid.Elastostatics.Rectangle
