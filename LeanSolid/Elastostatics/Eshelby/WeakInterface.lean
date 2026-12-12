module

public import LeanSolid.Elastostatics.Eshelby.InterfaceJump
public import LeanSolid.Elastostatics.Eshelby.RegionInteraction
public import LeanSolid.Elastostatics.Eshelby.KelvinIdentification
public import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! # Pointwise strain jump from coherent displacement and weak interface balance -/

@[expose] public section
namespace LeanSolid.Elastostatics.Eshelby
open LeanSolid.Math MeasureTheory Filter Sobolev
open scoped Topology ContDiff

/-- A coherent displacement has matching tangential derivatives wherever
the two one-sided gradients exist and the interface contains all tangent
directions in its tangent cone. -/
theorem tangential_eq_of_coherent {s : Set (Vector 3)} {x : Vector 3}
    {u : Vector 3 → Vector 3} {A B : Tensor 3}
    (hi : HasFDerivWithinAt u A.toLin'.toContinuousLinearMap (closure s) x)
    (ho : HasFDerivWithinAt u B.toLin'.toContinuousLinearMap (closure sᶜ) x)
    (w : Vector 3) (hw : w ∈ tangentConeAt ℝ (frontier s) x) :
    B.mulVec w = A.mulVec w :=
  (ho.mono (show frontier s ⊆ closure sᶜ by rw [← frontier_compl]; exact frontier_subset_closure)).unique_on
    (hi.mono frontier_subset_closure) hw

/-- Distributional equality of two surface forces implies equality at
every support point where both tractions have continuous traces. -/
theorem traction_eq_of_weak_balance {σ : Measure (Vector 3)}
    {a b : Vector 3 → Vector 3} {x : Vector 3} (hx : x ∈ σ.support)
    (ha : LocallyIntegrable a σ) (hb : LocallyIntegrable b σ)
    (hca : ContinuousWithinAt a σ.support x) (hcb : ContinuousWithinAt b σ.support x)
    (hw : ∀ g : Vector 3 → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
      (∫ y, g y • a y ∂σ) = ∫ y, g y • b y ∂σ) :
    a x = b x := by
  have he := ae_eq_of_integral_contDiff_smul_eq ha hb hw
  by_contra hne
  have h : ∀ᶠ y in 𝓝[σ.support] x, a y ≠ b y :=
    ((hca.sub hcb).tendsto.eventually (isOpen_ne.mem_nhds
      (sub_ne_zero.mpr hne))).mono fun _ hy => sub_ne_zero.mp hy
  obtain ⟨U, hU, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp h
  have hz : ∀ᵐ y ∂σ, y ∉ U := by
    filter_upwards [he, σ.support_mem_ae] with y hy hys
    exact fun hyU => hsub ⟨hyU, hys⟩ hy
  exact (Measure.mem_support_iff_forall x |>.mp hx U hU).ne' (ae_iff.mp hz |>
    fun hzero => by simpa using hzero)

/-- Green representations of the two one-sided stresses. For each scalar
test, use its three coordinate lifts. Both surface forces use the inclusion's
outward normal, opposite to the exterior domain's outward normal. -/
def InterfaceGreen (s : Set (Vector 3)) (ho : IsOpen s) (hb : Bornology.IsBounded s)
    (hf : volume s ≠ ⊤) (lam mu : ℝ) (ε : Tensor 3) (U : WholeSpaceDisplacement)
    (σ : Measure (Vector 3)) (a b : Vector 3 → Vector 3) : Prop :=
  ∀ g : Vector 3 → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
    ∃ V : Fin 3 → WholeSpaceDisplacement,
      (∀ i j, (fun y => ((V i : G 3).ofLp.1 j) y) =ᵐ[volume]
        (fun y => if i = j then g y else 0)) ∧
      (∫ y, g y • a y ∂σ) =
        (fun i => inclusionTraction ho hb ho.measurableSet hf lam mu ε U (V i)) ∧
      (∫ y, g y • b y ∂σ) =
        (fun i => enclosingWork ho hb lam mu U (V i) -
          lameForm strain div mu lam (U : G 3) (V i))

/-- The Kelvin representative in the same coordinates as the Sobolev jets. -/
noncomputable def kelvinRegionField (s : Set (Vector 3)) (lam mu : ℝ)
    (ε : Tensor 3) (y : Vector 3) : Vector 3 :=
  kelvinVolumeDisplacement (Sobolev.Domain.coordinates ⁻¹' s) lam mu
    (LinearElasticity.stress lam mu ε) (Sobolev.Domain.coordinates.symm y)

/-- At a regular point of a coherent interface, the Fourier equilibrium
forces the jump (2.13) whenever the one-sided stresses admit Green traces.
Neither pointwise traction balance nor tangential compatibility is assumed. -/
theorem fourierRegion_strain_jump {s : Set (Vector 3)} (ho : IsOpen s)
    (hb : Bornology.IsBounded s) (hf : volume s ≠ ⊤) (lam mu : ℝ)
    (ε : Tensor 3) (he : ε.transpose = ε) (hm : mu ≠ 0) (hl : lam + 2 * mu ≠ 0)
    {σ : Measure (Vector 3)} (hs : σ.support = frontier s)
    {x : Vector 3} (hx : x ∈ frontier s) (n : Vector 3) (hn : n ⬝ᵥ n = 1)
    (ht : ∀ w : Vector 3, n ⬝ᵥ w = 0 → w ∈ tangentConeAt ℝ (frontier s) x)
    (A B : Tensor 3)
    (hi : HasFDerivWithinAt (kelvinRegionField s lam mu ε) A.toLin'.toContinuousLinearMap (closure s) x)
    (hout : HasFDerivWithinAt (kelvinRegionField s lam mu ε) B.toLin'.toContinuousLinearMap (closure sᶜ) x)
    (a b : Vector 3 → Vector 3) (ha : LocallyIntegrable a σ) (hbi : LocallyIntegrable b σ)
    (hca : ContinuousWithinAt a σ.support x) (hcb : ContinuousWithinAt b σ.support x)
    (hia : a x = (LinearElasticity.stress lam mu (symPart A - ε)).mulVec n)
    (hob : b x = (LinearElasticity.stress lam mu (symPart B)).mulVec n)
    (hg : InterfaceGreen s ho hb hf lam mu ε
      (fourierRegionEigenstrainDisplacement ho.measurableSet hf lam mu ε hm hl) σ a b) :
    symPart B = symPart A + symPart (Matrix.vecMulVec
      (-((inverseAcoustic lam mu n).mulVec ((LinearElasticity.stress lam mu ε).mulVec n))) n) := by
  apply exteriorStrain_eq_of_eigenstrain_interface lam mu A B ε n hn hm hl
  · exact fun w hw => tangential_eq_of_coherent hi hout w (ht w hw)
  rw [← hia, ← hob]
  symm
  apply traction_eq_of_weak_balance (hs.symm ▸ hx) ha hbi hca hcb
  intro g hgd hgc
  obtain ⟨V, _, h₁, h₂⟩ := hg g hgd hgc
  rw [h₁, h₂]
  funext i
  simp only [inclusionTraction, sub_apply,
    fourierRegionEigenstrainDisplacement_equilibrium ho.measurableSet hf lam mu ε he hm hl]

end LeanSolid.Elastostatics.Eshelby
