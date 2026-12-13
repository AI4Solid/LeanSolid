module

public import LeanSolid.Elastostatics.Sobolev.BoundaryCoordinates
public import PDE.DistributionTheory.TestFunction.CompactCutoff
public import PDE.DistributionTheory.TestFunction.SmoothMultiplier
public import PDE.Spaces.Sobolev.Approximation.Density.Constructors
public import PDE.Spaces.Sobolev.GraphSpace.Topology.Completeness

/-! A continuous component map from LeanSolid's smooth graph closure
to the weak derivative graph of PDEAtlas. -/
@[expose] public section
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open LeanSolid.Elastostatics.Sobolev.Domain
noncomputable section
namespace LeanSolid.PDEAtlas
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 250000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
  (hb : Bornology.IsBounded (coordinates '' Ω))

def rowMap (i : Fin n) (a : DerivIndex n 1) :
    Jet (coordinates '' Ω) →L[ℝ] DerivLp n 2 Ω :=
  let U := coordinates '' Ω
  let π := PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin n => Scalar U)
  let d := (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin n => VectorL2 U) i).comp
    (WithLp.sndL 2 ℝ (VectorL2 U) (MatrixL2 U))
  let v := (π i).comp (WithLp.fstL 2 ℝ (VectorL2 U) (MatrixL2 U))
  (Lp.compMeasurePreservingₗᵢ ℝ coordinates (coordinates_measurePreservingOn Ω)
    (p := 2) (E := ℝ)).toContinuousLinearMap.comp
      (firstOrderRows v (fun j => (π j).comp d) a)

def bundle (i : Fin n) : Jet (coordinates '' Ω) →L[ℝ] WkpAmbientOn n 1 2 Ω :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : DerivIndex n 1 => DerivLp n 2 Ω)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (rowMap Ω i))

theorem smooth_row (w : smoothFields n) (i : Fin n) (a : DerivIndex n 1) :
    (bundle Ω i (smoothGraph hb w) a : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Ω]
      fun x => PDE.iteratedPartialDeriv a.toList (w.val i ∘ coordinates) x := by
  let e := coordinates_measurePreservingOn Ω
  change (rowMap Ω i a (smoothGraph hb w) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[_] _
  rcases a.eq_baseIndex_or_eq_singleDerivIndex with rfl | ⟨j,rfl⟩
  · simp only [rowMap, firstOrderRows_baseIndex, baseIndex_toList]
    exact (Lp.coeFn_compMeasurePreserving ((smoothGraph hb w).fst i) e).trans
      (e.quasiMeasurePreserving.ae (smoothComponent hb w i).coeFn_toLp)
  · simp only [rowMap, firstOrderRows_singleDerivIndex, singleDerivIndex_toList]
    refine (Lp.coeFn_compMeasurePreserving ((smoothGraph hb w).snd i j) e).trans ?_
    filter_upwards [e.quasiMeasurePreserving.ae (smoothDerivative hb w i j).coeFn_toLp] with x hx
    exact hx.trans (coordinates_partial (w.val i) x
      ((w.property i).differentiable (by simp) _) j).symm

theorem bundle_mem (i : Fin n) (u : H1 hb) :
    bundle Ω i u.val ∈ wkpSubmoduleOn n 1 2 Ω := by
  have hc := (isClosed_WkpSubmoduleOn n 1 2 Ω).preimage (bundle Ω i).continuous
  refine closure_minimal (s := Set.range (smoothGraph hb)) ?_ hc u.property
  rintro _ ⟨w, rfl⟩
  change IsWkpOn (bundle Ω i (smoothGraph hb w))
  intro a
  have h0 := smooth_row Ω hb w i (baseIndex n 1)
  rw [baseIndex_toList] at h0
  exact (hasWeakDerivativeOn_congr_ae (n := n) (Ω := Ω) (α := a.toList)
    (g := w.val i ∘ coordinates) h0 (smooth_row Ω hb w i a)).2
    (hasWeakDerivativeOn_iteratedPartialDeriv ((w.property i).comp coordinates.contDiff) a.toList)

def componentW12 (i : Fin n) : H1 hb →L[ℝ] WkpSpaceOn n 1 2 Ω :=
  ((bundle Ω i).comp (H1 hb).subtypeL).codRestrict _ (bundle_mem Ω hb i)

/-- A compact representative agreeing on a neighborhood of each closure point.
Both the boundary values and the entire first-order graph are preserved. -/
theorem compact_representative (ho : IsOpen Ω) (h : Bornology.IsBounded Ω)
    (w : smoothFields n) (i : Fin n) :
    ∃ φ : TestFunctionOn n univ,
      (∀ x ∈ frontier Ω, φ.val.toFun x = w.val i (coordinates x)) ∧
      componentW12 Ω hb i (smoothInH1 hb w) =
        mkWkpSpaceOnOfContDiff (n := n) (k := 1) (p := 2) (Ω := Ω)
          φ.val.toFun φ.val.contDiff φ.val.hasCompactSupport := by
  obtain ⟨ψ, _, _, he, _⟩ := TestFunction.exists_eq_one_on_compact
    isOpen_univ h.isCompact_closure (subset_univ _)
  let f := w.val i ∘ coordinates
  let φ : TestFunctionOn n univ :=
    ⟨TestFunction.smoothMultiplier f ((w.property i).comp coordinates.contDiff) ψ, subset_univ _⟩
  have heq (x) (hx : x ∈ closure Ω) : φ.val.toFun =ᶠ[nhds x] f := by
    filter_upwards [he x hx] with y hy
    change f y * ψ.toFun y = f y
    rw [hy, Pi.one_apply, mul_one]
  refine ⟨φ, fun x hx => (heq x (frontier_subset_closure hx)).eq_of_nhds, ?_⟩
  apply Subtype.ext
  apply PiLp.ext
  intro a
  apply Lp.ext
  refine (smooth_row Ω hb w i a).trans (Filter.EventuallyEq.trans ?_
    (mkWkpSpaceOnOfContDiff_apply_ae (n := n) (k := 1) (p := 2) (Ω := Ω)
      φ.val.toFun φ.val.contDiff φ.val.hasCompactSupport a).symm)
  filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
  have he' := heq x (subset_closure hx)
  rcases a.eq_baseIndex_or_eq_singleDerivIndex with rfl | ⟨j, rfl⟩
  · rw [baseIndex_toList]
    exact he'.eq_of_nhds.symm
  · rw [singleDerivIndex_toList]
    exact congrArg (fun A : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ =>
      A (EuclideanSpace.single j 1)) (he'.fderiv_eq (𝕜 := ℝ)).symm

end LeanSolid.PDEAtlas
