module

public import LeanSolid.Elastostatics.Eshelby.KelvinContinuity
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! # Localization of singularities in the Kelvin displacement -/

@[expose] public section
namespace LeanSolid.Elastostatics.Eshelby
open LeanSolid.Math MeasureTheory Filter
open scoped Topology
local notation "E" => EuclideanSpace ℝ (Fin 3)

theorem contDiffOn_kelvinPartial (lam mu : ℝ) (j k l : Fin 3) :
    ContDiffOn ℝ 1 (fun x : E => kelvinPartial lam mu x j k l) {x | x ≠ 0} := by
  let O : Set E := {x | x ≠ 0}
  have hc (i : Fin 3) : ContDiffOn ℝ 1 (fun x : E => x i) O :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffOn
  have hn (p : ℕ) : ContDiffOn ℝ 1 (fun x : E => ‖x‖ ^ p) O :=
    (contDiffOn_id.norm ℝ (fun _ hx => hx)).pow p
  have hne (p : ℕ) (x : E) (hx : x ∈ O) : ‖x‖ ^ p ≠ 0 :=
    pow_ne_zero _ (norm_ne_zero_iff.mpr hx)
  have c (r : ℝ) : ContDiffOn ℝ 1 (fun _ : E => r) O := contDiffOn_const
  have h₁ := (c ((lam + 3 * mu) * (if j = k then 1 else 0))).mul
    ((hc l).neg.div (hn 3) (hne 3))
  have h₂ := (((c (if l = j then 1 else 0)).mul (hc k)).add
    ((hc j).mul (c (if l = k then 1 else 0)))).div (hn 3) (hne 3)
  have h₃ := ((((c 3).mul (hc j)).mul (hc k)).mul (hc l)).div (hn 5) (hne 5)
  refine ((h₁.add ((c (lam + mu)).mul (h₂.sub h₃))).mul
    (c (8 * Real.pi * mu * (lam + 2 * mu))⁻¹)).congr ?_
  intro x hx
  rw [kelvinPartial_eq lam mu hx j k l, div_eq_mul_inv]
  rfl

/-- The polarized kernel is smooth to first order off the diagonal. -/
theorem contDiffOn_polarizedKelvin (lam mu : ℝ) (τ : Tensor 3) (j : Fin 3)
    (s : Set E) :
    ContDiffOn ℝ 1 (fun z : E × E => ∑ k, ∑ l,
      τ k l * kelvinPartial lam mu (z.1 - z.2) j k l) (sᶜ ×ˢ s) := by
  refine ContDiffOn.sum fun k _ => ContDiffOn.sum fun l _ => contDiffOn_const.mul ?_
  apply (contDiffOn_kelvinPartial lam mu j k l).comp (contDiff_fst.sub contDiff_snd).contDiffOn
  intro z hz
  exact sub_ne_zero.mpr (fun he => hz.1 (he.symm ▸ hz.2))

/-- Outside a bounded source the full Fréchet derivative is the ordinary
integral of the differentiated kernel. -/
theorem hasFDerivAt_kelvinVolume_exterior {s : Set E} (hs : Bornology.IsBounded s)
    (lam mu : ℝ) (τ : Tensor 3) (j : Fin 3) {x : E} (hx : x ∉ closure s) :
    HasFDerivAt (fun z => kelvinVolumeDisplacement s lam mu τ z j)
      (-(∫ y in s, fderiv ℝ (fun z : E => ∑ k, ∑ l,
        τ k l * kelvinPartial lam mu (z - y) j k l) x)) x := by
  have hk := Metric.isCompact_of_isClosed_isBounded isClosed_closure hs.closure
  exact (hasFDerivAt_integral_of_contDiffOn
    (f := fun z y : E => ∑ k, ∑ l, τ k l * kelvinPartial lam mu (z - y) j k l)
    (isClosed_closure.isOpen_compl.mem_nhds hx) hk
    ((measure_mono subset_closure).trans_lt hk.measure_lt_top).ne subset_closure
    (contDiffOn_polarizedKelvin lam mu τ j (closure s))).neg

private theorem kelvinVolume_sdiff {s t : Set E} (hs : Bornology.IsBounded s)
    (ht : MeasurableSet t) (h : t ⊆ s) (lam mu : ℝ) (τ : Tensor 3) (j : Fin 3) (x : E) :
    kelvinVolumeDisplacement (s \ t) lam mu τ x j =
      kelvinVolumeDisplacement s lam mu τ x j - kelvinVolumeDisplacement t lam mu τ x j := by
  unfold kelvinVolumeDisplacement
  rw [setIntegral_sdiff ht (integrableOn_kelvinVolume_all s hs lam mu τ x j) h]
  abel

/-- Changing the source away from an observation point adds a differentiable
field there, even if the observation point is on the common boundary. -/
theorem differentiableAt_kelvinVolume_sub {s t : Set E}
    (hs : Bornology.IsBounded s) (ht : Bornology.IsBounded t)
    (ms : MeasurableSet s) (mt : MeasurableSet t)
    {x : E} (he : s =ᶠ[𝓝 x] t) (lam mu : ℝ) (τ : Tensor 3) (j : Fin 3) :
    DifferentiableAt ℝ (fun z => kelvinVolumeDisplacement s lam mu τ z j -
      kelvinVolumeDisplacement t lam mu τ z j) x := by
  have h₁ : x ∉ closure (s \ (s ∩ t)) := by
    rw [mem_closure_iff_frequently, not_frequently]
    filter_upwards [he] with y hy
    exact fun h => h.2 ⟨h.1, hy.mp h.1⟩
  have h₂ : x ∉ closure (t \ (s ∩ t)) := by
    rw [mem_closure_iff_frequently, not_frequently]
    filter_upwards [he] with y hy
    exact fun h => h.2 ⟨hy.mpr h.1, h.1⟩
  have ha := (hasFDerivAt_kelvinVolume_exterior (hs.subset Set.sdiff_subset)
    lam mu τ j h₁).differentiableAt
  have hb := (hasFDerivAt_kelvinVolume_exterior (ht.subset Set.sdiff_subset)
    lam mu τ j h₂).differentiableAt
  apply (ha.sub hb).congr_of_eventuallyEq
  filter_upwards with z
  simp only [Pi.sub_apply, kelvinVolume_sdiff hs (ms.inter mt) Set.inter_subset_left,
    kelvinVolume_sdiff ht (ms.inter mt) Set.inter_subset_right]
  abel

/-- In the open ellipsoid the singular integral itself agrees pointwise
with the angular formula. -/
theorem kelvinRegionField_eqOn_angular (e : Ellipsoid) (lam mu : ℝ)
    (ε : Tensor 3) (hm : mu ≠ 0) (hl : lam + 2 * mu ≠ 0) :
    Set.EqOn (kelvinRegionField e.interior lam mu ε)
      (angularDisplacement e lam mu (LinearElasticity.stress lam mu ε)) e.interior := by
  have hk := ((fourierRegion_unique_continuous e.isOpen_interior.measurableSet
    e.isBounded_interior e.volume_interior_lt_top.ne lam mu ε hm hl _).mpr rfl).2
  have h : kelvinRegionField e.interior lam mu ε =ᵐ[volume]
      angularDisplacement e lam mu (LinearElasticity.stress lam mu ε) := by
    apply (ae_all_iff.mpr (fun j => (hk j).trans
      (angularDisplacement_ae_eq_fourierEigenstrainDisplacement_wholeSpace
        e lam mu ε hm hl j).symm)).mono
    exact fun _ h => funext h
  exact Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae h) e.isOpen_interior
    (continuous_kelvinRegionField e.isBounded_interior lam mu ε).continuousOn
    (contDiffOn_angularDisplacement e lam mu _ hm hl).continuousOn

/-- Every interior point has a classical derivative. Compare with a unit
ball centered there, removing the singularity in the difference. -/
theorem differentiableAt_kelvinVolume_interior {s : Set E} (hs : Bornology.IsBounded s)
    (ms : MeasurableSet s) (lam mu : ℝ) (ε : Tensor 3) (hm : mu ≠ 0)
    (hl : lam + 2 * mu ≠ 0) (j : Fin 3) {x : E} (hx : x ∈ interior s) :
    DifferentiableAt ℝ (fun z => kelvinVolumeDisplacement s lam mu
      (LinearElasticity.stress lam mu ε) z j) x := by
  let c : E ≃L[ℝ] Vector 3 := Sobolev.Domain.coordinates
  let e : Ellipsoid := ⟨c x, fun _ => 1, fun _ => zero_lt_one⟩
  let t := c ⁻¹' e.interior
  have ht : Bornology.IsBounded t := by
    unfold t
    rw [← ContinuousLinearEquiv.image_symm_eq_preimage]
    exact ((Metric.isCompact_of_isClosed_isBounded isClosed_closure
      e.isBounded_interior.closure).image c.symm.continuous).isBounded.subset
        (Set.image_mono subset_closure)
  have ho : IsOpen t := e.isOpen_interior.preimage c.continuous
  have hx' : c x ∈ e.interior := e.center_mem_interior
  have hn : t ∈ 𝓝 x := ho.mem_nhds hx'
  have he : s =ᶠ[𝓝 x] t := by
    filter_upwards [mem_interior_iff_mem_nhds.mp hx, hn] with y hy hz
    exact iff_of_true hy hz
  let τ := LinearElasticity.stress lam mu ε
  have hd := differentiableAt_kelvinVolume_sub hs ht ms ho.measurableSet he lam mu τ j
  have ha := ((contDiffOn_angularDisplacement e lam mu τ hm hl).contDiffAt
    (e.isOpen_interior.mem_nhds hx')).differentiableAt (by simp)
  have hb : DifferentiableAt ℝ (fun z => kelvinVolumeDisplacement t lam mu τ z j) x := by
    apply ((differentiableAt_apply j _).comp x (ha.comp x c.differentiableAt)).congr_of_eventuallyEq
    filter_upwards [hn] with z hz
    have hh := congrFun (kelvinRegionField_eqOn_angular e lam mu ε hm hl
      (show c z ∈ e.interior from hz)) j
    unfold kelvinRegionField at hh
    rw [show Sobolev.Domain.coordinates.symm (c z) = z from c.symm_apply_apply z] at hh
    exact hh
  simpa only [Pi.add_def, sub_add_cancel] using hd.add hb

/-- The continuous representative of the weak solution is differentiable
away from the interface, with no geometric regularity imposed on the region. -/
theorem differentiableAt_kelvinRegionField {s : Set (Vector 3)} (hs : Bornology.IsBounded s)
    (ms : MeasurableSet s) (lam mu : ℝ) (ε : Tensor 3) (hm : mu ≠ 0)
    (hl : lam + 2 * mu ≠ 0) {x : Vector 3} (hx : x ∉ frontier s) :
    DifferentiableAt ℝ (kelvinRegionField s lam mu ε) x := by
  let c : E ≃L[ℝ] Vector 3 := Sobolev.Domain.coordinates
  let t := c ⁻¹' s
  have ht : Bornology.IsBounded t := by
    unfold t
    rw [← ContinuousLinearEquiv.image_symm_eq_preimage]
    exact ((Metric.isCompact_of_isClosed_isBounded isClosed_closure hs.closure).image
      c.symm.continuous).isBounded.subset (Set.image_mono subset_closure)
  have hn : c.symm x ∉ frontier t := by
    change c.symm x ∉ frontier (c.toHomeomorph ⁻¹' s)
    rw [← c.toHomeomorph.preimage_frontier]
    change c (c.symm x) ∉ frontier s
    rwa [c.apply_symm_apply]
  apply differentiableAt_pi.mpr
  intro j
  have hd : DifferentiableAt ℝ (fun z => kelvinVolumeDisplacement t lam mu
      (LinearElasticity.stress lam mu ε) z j) (c.symm x) := by
    by_cases h : c.symm x ∈ closure t
    · exact differentiableAt_kelvinVolume_interior ht (ms.preimage c.continuous.measurable)
        lam mu ε hm hl j (Classical.byContradiction fun h' => hn ⟨h, h'⟩)
    exact (hasFDerivAt_kelvinVolume_exterior ht lam mu _ j h).differentiableAt
  exact hd.comp x c.symm.differentiableAt

/-- Locality of the one-sided derivative jump. A change to the distant
source shifts both derivatives by the same linear map. The two approach
sets may be chosen independently, for instance as the closed phases. -/
theorem kelvinVolume_jump_local {s t : Set E}
    (hs : Bornology.IsBounded s) (ht : Bornology.IsBounded t)
    (ms : MeasurableSet s) (mt : MeasurableSet t)
    {x : E} (he : s =ᶠ[𝓝 x] t) (lam mu : ℝ) (τ : Tensor 3) (j : Fin 3)
    {I O : Set E} {A B : E →L[ℝ] ℝ}
    (hi : HasFDerivWithinAt (fun z => kelvinVolumeDisplacement t lam mu τ z j) A I x)
    (ho : HasFDerivWithinAt (fun z => kelvinVolumeDisplacement t lam mu τ z j) B O x) :
    ∃ A' B' : E →L[ℝ] ℝ,
      HasFDerivWithinAt (fun z => kelvinVolumeDisplacement s lam mu τ z j) A' I x ∧
      HasFDerivWithinAt (fun z => kelvinVolumeDisplacement s lam mu τ z j) B' O x ∧
      B' - A' = B - A := by
  have hd := (differentiableAt_kelvinVolume_sub hs ht ms mt he lam mu τ j).hasFDerivAt
  have hI := (hd.hasFDerivWithinAt (s := I)).add hi
  have hO := (hd.hasFDerivWithinAt (s := O)).add ho
  simp only [Pi.add_def, sub_add_cancel] at hI hO
  exact ⟨_, _, hI, hO, add_sub_add_left_eq_sub _ _ _⟩

end LeanSolid.Elastostatics.Eshelby
