module

public import LeanSolid.Elastostatics.VirtualWork
public import LeanSolid.Elastostatics.Sobolev.DomainGraph
public import LeanSolid.Math.BoundedMultiplier

/-! # Betti reciprocity for local anisotropic elasticity -/

@[expose] public section
open MeasureTheory
open scoped ENNReal InnerProductSpace
noncomputable section
namespace LeanSolid.Elastostatics.VirtualWork

variable {n : ℕ} {X V : Type} [MeasurableSpace X] {m : Measure X}
  [NormedAddCommGroup V] [NormedSpace ℝ V]

abbrev Pair (n : ℕ) := Fin n × Fin n

/-- Both indices range over ordered component pairs. -/
abbrev TensorField (n : ℕ) {X : Type} [MeasurableSpace X] (m : Measure X) :=
  Pair n → Pair n → Lp ℝ ∞ m

variable (C : TensorField n m) (E : Pair n → V →L[ℝ] Lp ℝ 2 m)

/-- Equality in L∞ encodes major symmetry almost everywhere. -/
def MajorSymmetric : Prop := ∀ p q, C p q = C q p

/-- Component p of the stress σ = C ε. -/
def stress (p : Pair n) : V →L[ℝ] Lp ℝ 2 m :=
  ∑ q, (LeanSolid.Math.l2Multiplier (C p q)).comp (E q)

def internal : V →L[ℝ] V →L[ℝ] ℝ :=
  ∑ p, (innerSL ℝ (E := Lp ℝ 2 m)).bilinearComp (stress C E p) (E p)

theorem internal_apply (u v : V) :
    internal C E u v =
      ∑ p, ∑ q, ∫ x, C p q x * E q u x * E p v x ∂m := by
  simp only [internal, sum_apply, ContinuousLinearMap.bilinearComp_apply,
    innerSL_apply_apply, stress, ContinuousLinearMap.comp_apply, sum_inner,
    LeanSolid.Math.l2Multiplier_inner]

theorem internal_comm (hc : MajorSymmetric C) (u v : V) :
    internal C E u v = internal C E v u := by
  rw [internal_apply, internal_apply, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  rw [hc q p]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ => mul_right_comm _ _ _)

end LeanSolid.Elastostatics.VirtualWork

namespace LeanSolid.Elastostatics.Sobolev.Domain
open VirtualWork
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {Ω : Set (Fin n → ℝ)} {hΩ : Bornology.IsBounded Ω}
  (V : Submodule ℝ (H1 hΩ))

def displacementOn : V →L[ℝ] VectorL2 Ω :=
  (WithLp.fstL 2 ℝ (VectorL2 Ω) (MatrixL2 Ω)).comp
    ((H1 hΩ).subtypeL.comp V.subtypeL)

def derivativeOn (i j : Fin n) : V →L[ℝ] Scalar Ω :=
  (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin n => Scalar Ω) j).comp
    ((PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin n => VectorL2 Ω) i).comp
      ((WithLp.sndL 2 ℝ (VectorL2 Ω) (MatrixL2 Ω)).comp
        ((H1 hΩ).subtypeL.comp V.subtypeL)))

def strainOn (p : Pair n) : V →L[ℝ] Scalar Ω :=
  (1 / 2 : ℝ) • (derivativeOn V p.1 p.2 + derivativeOn V p.2 p.1)

theorem strainOn_apply (u : V) (i j : Fin n) :
    strainOn V (i,j) u = (1 / 2 : ℝ) • (u.val.val.snd i j + u.val.val.snd j i) := rfl

variable {Y : Type} [MeasurableSpace Y] {s : Measure Y}
  (C : TensorField n (volume.restrict Ω)) (T : V →L[ℝ] VirtualWork.Field n s)

/-- A supplied L² trace on the loaded boundary suffices. -/
theorem betti_anisotropic (hc : MajorSymmetric C)
    (b g : VectorL2 Ω) (t r : VirtualWork.Field n s) {u v : V}
    (hu : IsWeakSolution (internal C (strainOn V)) (load (displacementOn V) T b t) u)
    (hv : IsWeakSolution (internal C (strainOn V)) (load (displacementOn V) T g r) v) :
    (∑ i, ∫ x in Ω, displacementOn V v i x * b i x) + (∑ i, ∫ y, T v i y * t i y ∂s) =
    (∑ i, ∫ x in Ω, displacementOn V u i x * g i x) + (∑ i, ∫ y, T u i y * r i y ∂s) :=
  reciprocal (displacementOn V) T b g t r (internal_comm C (strainOn V) hc) hu hv

/-- Equation (35) with surface loading alone, allowing variable coefficients. -/
theorem betti_surface (hc : MajorSymmetric C)
    (t r : VirtualWork.Field n s) {u v : V}
    (hu : IsWeakSolution (internal C (strainOn V)) (work T t) u)
    (hv : IsWeakSolution (internal C (strainOn V)) (work T r) v) :
    (∑ i, ∫ y, T v i y * t i y ∂s) = ∑ i, ∫ y, T u i y * r i y ∂s :=
  surface T t r (internal_comm C (strainOn V) hc) hu hv

/-- A boundary trace has to agree with restriction on smooth displacements. -/
structure BoundaryTrace (h : Bornology.IsBounded Ω) (σ : Measure (Fin n → ℝ)) where
  toMap : H1 h →L[ℝ] VirtualWork.Field n (σ.restrict (frontier Ω))
  onSmooth : ∀ (w : smoothFields n) (i : Fin n),
    (toMap (smoothInH1 h w) i : (Fin n → ℝ) → ℝ) =ᵐ[σ.restrict (frontier Ω)] w.val i

/-- Classical surface formula for smooth fields in weak equilibrium.
The boundary integral uses the actual values of the two displacements. -/
theorem betti_frontier (hc : MajorSymmetric C) (σ : Measure (Fin n → ℝ))
    (τ : BoundaryTrace hΩ σ) (t r : VirtualWork.Field n (σ.restrict (frontier Ω)))
    (f g : smoothFields n) {u v : V}
    (hf : u.val = smoothInH1 hΩ f) (hg : v.val = smoothInH1 hΩ g)
    (hu : IsWeakSolution (internal C (strainOn V)) (work (τ.toMap.comp V.subtypeL) t) u)
    (hv : IsWeakSolution (internal C (strainOn V)) (work (τ.toMap.comp V.subtypeL) r) v) :
    (∑ i, ∫ y in frontier Ω, g.val i y * t i y ∂σ) =
      ∑ i, ∫ y in frontier Ω, f.val i y * r i y ∂σ := by
  have eq := betti_surface V C (τ.toMap.comp V.subtypeL) hc t r hu hv
  simp only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, hf, hg] at eq
  refine Eq.trans ?_ (eq.trans ?_)
  · refine Finset.sum_congr rfl fun i _ => integral_congr_ae ?_
    filter_upwards [τ.onSmooth g i] with y hy
    rw [hy]
  · refine Finset.sum_congr rfl fun i _ => integral_congr_ae ?_
    filter_upwards [τ.onSmooth f i] with y hy
    rw [hy]

end LeanSolid.Elastostatics.Sobolev.Domain
