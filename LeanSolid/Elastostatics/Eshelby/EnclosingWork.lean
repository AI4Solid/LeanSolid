module

public import LeanSolid.Elastostatics.Eshelby.ReciprocalFlux
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # Classical Betti integral around an inclusion with weak interior fields -/

@[expose] public section
namespace LeanSolid.Elastostatics.Eshelby
open LeanSolid.Math LeanSolid.ContinuumMechanics MeasureTheory Filter
open scoped Topology

variable {Ω s : Set (Vector 3)}

/-- Distributional equilibrium and weak gradient, expressed by testing
against independent compactly supported vector and tensor fields.
There is no surface traction or interface hypothesis in these two laws. -/
structure WeakStaticField (Ω : Set (Vector 3)) (u : Vector 3 → Vector 3)
    (G σ : Vector 3 → Tensor 3) : Prop where
  equilibrium : ∀ w : Vector 3 → Vector 3, (∀ i, ContDiff ℝ 1 (fun y => w y i)) →
    tsupport w ⊆ Ω →
    IntegrableOn (fun y => contract (σ y) (deformationGradient w y)) Ω ∧
    (∫ y in Ω, contract (σ y) (deformationGradient w y)) = 0
  gradient : ∀ P : Vector 3 → Tensor 3, (∀ i j, ContDiff ℝ 1 (fun y => P y i j)) →
    tsupport P ⊆ Ω →
    IntegrableOn (fun y => contract (P y) (G y) + u y ⬝ᵥ tensorDivergence P y) Ω ∧
    (∫ y in Ω, contract (P y) (G y) + u y ⬝ᵥ tensorDivergence P y) = 0

private theorem reciprocal_test {u v : Vector 3 → Vector 3} {G σ β : Vector 3 → Tensor 3}
    (lam mu : ℝ) (ε : Tensor 3) (he : ε.transpose = ε)
    (χ : Vector 3 → ℝ) (hc : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hone : ∀ x ∈ closure s, χ =ᶠ[𝓝 x] fun _ => 1)
    (hv : ∀ i, ContDiff ℝ 1 (fun y => v y i))
    (hβ : ∀ i j, ContDiff ℝ 1 (fun y => β y i j))
    (x : Vector 3) (hd : tensorDivergence β x = 0)
    (ha : σ x = LinearElasticity.stress lam mu
      (symPart (G x) - s.indicator (fun _ => ε) x))
    (hb : β x = LinearElasticity.stress lam mu (symPart (deformationGradient v x))) :
    contract (σ x) (deformationGradient (fun y => χ y • v y) x) -
      (contract (χ x • β x) (G x) + u x ⬝ᵥ tensorDivergence (fun y => χ y • β y) x) =
    reciprocalFlux σ β u v x ⬝ᵥ coordinateGradient χ x -
      s.indicator (fun y => contract (β y) ε) x := by
  have hχ := hc.differentiable (by simp) x
  rw [weighted_work χ v _ x hχ (fun i => (hv i).differentiable one_ne_zero x),
    weighted_divergence χ β x hχ (fun i j => (hβ i j).differentiable one_ne_zero x) hd,
    contract_smul_left, reciprocalFlux_normal]
  have hh : χ x * (contract (σ x) (deformationGradient v x) - contract (β x) (G x)) =
      -(s.indicator (fun y => contract (β y) ε) x) := by
    rw [ha, hb]
    by_cases hx : x ∈ s
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx,
        (hone x (subset_closure hx)).eq_of_nhds, one_mul, hb]
      exact reciprocal_density lam mu _ _ _ he
    rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx,
      reciprocal_density lam mu _ _ _ (by simp)]
    simp [contract]
  linear_combination hh

private theorem integral_reciprocal_test {u v : Vector 3 → Vector 3}
    {G σ β : Vector 3 → Tensor 3} (lam mu : ℝ) (ε : Tensor 3) (he : ε.transpose = ε)
    (ms : MeasurableSet s) (hs : Bornology.IsBounded s) (hsub : closure s ⊆ Ω)
    (hw : WeakStaticField Ω u G σ)
    (hv : ∀ i, ContDiff ℝ 1 (fun y => v y i))
    (hβ : ∀ i j, ContDiff ℝ 1 (fun y => β y i j))
    (hd : ∀ x ∈ Ω, tensorDivergence β x = 0)
    (ha : ∀ᵐ x ∂volume.restrict Ω, σ x = LinearElasticity.stress lam mu
      (symPart (G x) - s.indicator (fun _ => ε) x))
    (hb : ∀ x ∈ Ω, β x = LinearElasticity.stress lam mu (symPart (deformationGradient v x)))
    (χ : Vector 3 → ℝ) (hc : ContDiff ℝ (⊤ : ℕ∞) χ) (ht : tsupport χ ⊆ Ω)
    (hone : ∀ x ∈ closure s, χ =ᶠ[𝓝 x] fun _ => 1) (mo : MeasurableSet Ω) :
    (∫ x in Ω, reciprocalFlux σ β u v x ⬝ᵥ coordinateGradient χ x) =
      ∫ x in s, contract (β x) ε := by
  have hc' : ContDiff ℝ 1 χ := hc.of_le (by simp)
  obtain ⟨hi, hz⟩ := hw.equilibrium (fun y => χ y • v y)
    (fun i => hc'.mul (hv i)) ((tsupport_smul_subset_left χ v).trans ht)
  obtain ⟨hj, hy⟩ := hw.gradient (fun y => χ y • β y)
    (fun i j => hc'.mul (hβ i j)) ((tsupport_smul_subset_left χ β).trans ht)
  let g := fun x => contract (β x) ε
  have hg : Continuous g := continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    (hβ i j).continuous.mul continuous_const
  have hg' : IntegrableOn g s :=
    (hg.continuousOn.integrableOn_compact hs.isCompact_closure).mono_set subset_closure
  have ht' := integral_add (hi.sub hj) ((hg'.integrable_indicator ms).integrableOn (s := Ω))
  simp only [Pi.sub_apply] at ht'
  rw [integral_sub hi hj, hz, hy, sub_zero, zero_add, setIntegral_indicator ms,
    Set.inter_eq_self_of_subset_right (subset_closure.trans hsub)] at ht'
  refine Eq.trans (integral_congr_ae ?_) ht'
  filter_upwards [ha, ae_restrict_mem mo] with x hx hxo
  exact (sub_eq_iff_eq_add.mp (reciprocal_test (u := u) (G := G) (σ := σ)
    lam mu ε he χ hc hone hv hβ x (hd x hxo) hx (hb x hxo)).symm)

/-- Equations (2.22) and (2.23). The oriented surface flux on any
enclosing body with a geometric flux rule equals the negative volume
pairing with the transformation strain. The inclusion can have an
irregular boundary. Only the exterior needs classical derivatives. -/
theorem boundaryBettiInteraction (S : BoundaryFlux Ω) (ho : IsOpen Ω)
    (hΩ : Bornology.IsBounded Ω) (ms : MeasurableSet s) (hsub : closure s ⊆ Ω)
    (lam mu : ℝ) (ε : Tensor 3) (he : ε.transpose = ε)
    (u v : Vector 3 → Vector 3) (G σ β : Vector 3 → Tensor 3)
    (hw : WeakStaticField Ω u G σ)
    (ha : ∀ᵐ x ∂volume.restrict Ω, σ x = LinearElasticity.stress lam mu
      (symPart (G x) - s.indicator (fun _ => ε) x))
    (hv : ∀ i, ContDiff ℝ 1 (fun y => v y i))
    (hβ : ∀ i j, ContDiff ℝ 1 (fun y => β y i j))
    (hd : ∀ x ∈ Ω, tensorDivergence β x = 0)
    (hb : ∀ x ∈ Ω, β x = LinearElasticity.stress lam mu (symPart (deformationGradient v x)))
    (hu : ∀ i x, x ∉ closure s → ContDiffAt ℝ 1 (fun y => u y i) x)
    (hσ : ∀ i j x, x ∉ closure s → ContDiffAt ℝ 1 (fun y => σ y i j) x)
    (hdiv : ∀ x ∈ Ω, x ∉ closure s → tensorDivergence σ x = 0)
    (hmat : ∀ x ∈ Ω, x ∉ closure s →
      σ x = LinearElasticity.stress lam mu (symPart (deformationGradient u x))) :
    S.flux (reciprocalFlux σ β u v) = -(∫ x in s, contract (β x) ε) := by
  have hs := hΩ.subset (subset_closure.trans hsub)
  obtain ⟨χ, hc, _, ht, hone⟩ := enclosing_cutoff ho hs hsub
  have hj (i : Fin 3) (x : Vector 3) (hx : x ∉ closure s) :
      ContDiffAt ℝ 1 (fun y => reciprocalFlux σ β u v y i) x :=
    (power_smooth σ v x (fun k l => hσ k l x hx)
      (fun k => (hv k).contDiffAt) i).sub
      (power_smooth β u x (fun k l => (hβ k l).contDiffAt) (fun k => hu k x hx) i)
  have hz (x : Vector 3) (hx : x ∈ Ω) (hn : x ∉ closure s) :
      spatialDivergence (reciprocalFlux σ β u v) x = 0 :=
    reciprocalFlux_divergence lam mu σ β u v x (fun i j => hσ i j x hn)
      (fun i j => (hβ i j).contDiffAt) (fun i => hu i x hn) (fun i => (hv i).contDiffAt)
      (hdiv x hx hn) (hd x hx) (hmat x hx hn) (hb x hx)
  rw [S.flux_eq_cutoff ho _ χ hc ht hone hj hz,
    integral_reciprocal_test lam mu ε he ms hs hsub hw hv hβ hd ha hb χ hc ht hone ho.measurableSet]

/-- Projected-area version with the geometric rule proved by slicing. -/
theorem classicalBettiInteraction (S : AxialSections Ω) (ho : IsOpen Ω)
    (hΩ : Bornology.IsBounded Ω) (ms : MeasurableSet s) (hsub : closure s ⊆ Ω)
    (lam mu : ℝ) (ε : Tensor 3) (he : ε.transpose = ε)
    (u v : Vector 3 → Vector 3) (G σ β : Vector 3 → Tensor 3)
    (hw : WeakStaticField Ω u G σ)
    (ha : ∀ᵐ x ∂volume.restrict Ω, σ x = LinearElasticity.stress lam mu
      (symPart (G x) - s.indicator (fun _ => ε) x))
    (hv : ∀ i, ContDiff ℝ 1 (fun y => v y i))
    (hβ : ∀ i j, ContDiff ℝ 1 (fun y => β y i j))
    (hd : ∀ x ∈ Ω, tensorDivergence β x = 0)
    (hb : ∀ x ∈ Ω, β x = LinearElasticity.stress lam mu (symPart (deformationGradient v x)))
    (hu : ∀ i x, x ∉ closure s → ContDiffAt ℝ 1 (fun y => u y i) x)
    (hσ : ∀ i j x, x ∉ closure s → ContDiffAt ℝ 1 (fun y => σ y i j) x)
    (hdiv : ∀ x ∈ Ω, x ∉ closure s → tensorDivergence σ x = 0)
    (hmat : ∀ x ∈ Ω, x ∉ closure s →
      σ x = LinearElasticity.stress lam mu (symPart (deformationGradient u x))) :
    S.flux (reciprocalFlux σ β u v) = -(∫ x in s, contract (β x) ε) := by
  exact boundaryBettiInteraction (S.boundaryFlux ho hΩ) ho hΩ ms hsub lam mu ε he u v G σ β
    hw ha hv hβ hd hb hu hσ hdiv hmat

/-- Classical surface integral with the two outward traction terms. -/
theorem surfaceBettiInteraction (ho : IsOpen Ω)
    (hΩ : Bornology.IsBounded Ω) (ms : MeasurableSet s) (hsub : closure s ⊆ Ω)
    (lam mu : ℝ) (ε : Tensor 3) (he : ε.transpose = ε)
    (u v : Vector 3 → Vector 3) (G σ β : Vector 3 → Tensor 3)
    (hw : WeakStaticField Ω u G σ)
    (ha : ∀ᵐ x ∂volume.restrict Ω, σ x = LinearElasticity.stress lam mu
      (symPart (G x) - s.indicator (fun _ => ε) x))
    (hv : ∀ i, ContDiff ℝ 1 (fun y => v y i))
    (hβ : ∀ i j, ContDiff ℝ 1 (fun y => β y i j))
    (hd : ∀ x ∈ Ω, tensorDivergence β x = 0)
    (hb : ∀ x ∈ Ω, β x = LinearElasticity.stress lam mu (symPart (deformationGradient v x)))
    (hu : ∀ i x, x ∉ closure s → ContDiffAt ℝ 1 (fun y => u y i) x)
    (hσ : ∀ i j x, x ∉ closure s → ContDiffAt ℝ 1 (fun y => σ y i j) x)
    (hdiv : ∀ x ∈ Ω, x ∉ closure s → tensorDivergence σ x = 0)
    (area : Measure (Vector 3)) (n : Vector 3 → Vector 3)
    (hsurf : ∀ᵐ x ∂area, x ∈ frontier Ω)
    (hg : ∀ w : Vector 3 → Vector 3, (∀ i, ContDiff ℝ 1 (fun x => w x i)) →
      (∫ x in Ω, spatialDivergence w x) = ∫ x, w x ⬝ᵥ n x ∂area)
    (hmat : ∀ x ∈ Ω, x ∉ closure s →
      σ x = LinearElasticity.stress lam mu (symPart (deformationGradient u x))) :
    (∫ x, (v x ⬝ᵥ (σ x).mulVec (n x) - u x ⬝ᵥ (β x).mulVec (n x)) ∂area) = -(∫ x in s, contract (β x) ε) := by
  simp_rw [← reciprocalFlux_normal]
  exact boundaryBettiInteraction (normalBoundaryFlux ho area n hsurf hg) ho hΩ ms hsub
    lam mu ε he u v G σ β hw ha hv hβ hd hb hu hσ hdiv hmat

end LeanSolid.Elastostatics.Eshelby
