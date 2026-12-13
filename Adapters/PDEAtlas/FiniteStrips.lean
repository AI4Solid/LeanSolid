import Adapters.PDEAtlas.LipschitzTrace
import Adapters.PDEAtlas.StripGeometry

open MeasureTheory Set Metric Filter LeanSolid.Elastostatics.Sobolev.Domain
open scoped Topology
noncomputable section
namespace LeanSolid.PDEAtlas
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ} {Ω D : Set (EuclideanSpace ℝ (Fin n))}
local notation "X" => EuclideanSpace ℝ (Fin n)

/-- The boundary chart family may overlap. Compactness gives uniform
small radii and a single upper bound for all interface tube factors. -/
theorem supported_layer_bound (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (b : Bornology.IsBounded (coordinates '' Ω))
    {μ : Measure X} [IsFiniteMeasure μ]
    (hl : ∀ x ∈ frontier Ω, ∃ p : LeanSolid.Math.LipschitzPatch Ω, x ∈ p.region ∧
      μ.restrict p.region = (graphArea p).restrict p.region)
    (hd : IsClosed D) (hD : D ⊆ frontier Ω) (hne : D.Nonempty)
    (hq : QuadraticInterface Ω D) (R K : ℝ) :
    ∃ M : ℝ, ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ w : smoothFields n, ‖smoothGraph b w‖ ≤ R →
      ∀ i, (∀ x, |w.val i x| ≤ K) →
      (∫ x in D, (w.val i (coordinates x))^2 ∂μ) ≤ r →
      layerMass Ω D r (w.val i ∘ coordinates) ≤ M*r^2 := by
  classical
  have hcomp := hb.isCompact_closure.of_isClosed_subset hd (hD.trans frontier_subset_closure)
  choose p hp harea using fun z : D => hl z (hD z.property)
  choose U hU hz B hB hreg L hL A hA hcov using fun z : D =>
    local_strip_cover (p z) ho hd hD (hD z.property) (hp z)
  obtain ⟨s,hs⟩ := hcomp.elim_finite_subcover U hU (by
    intro d h
    exact mem_iUnion.mpr ⟨⟨d,h⟩,hz ⟨d,h⟩⟩)
  obtain ⟨C,hC⟩ := (finite_range (fun j : s => A j.val)).bddAbove
  let S := fun (j : s) (r : ℝ) => patchStrip (p j.val) (B j.val) (L j.val*r)
  have cover : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ x ∈ Ω, infDist x D ≤ 4*r →
      x ∈ mixedTube Ω D (max 1 C*r) ∨ ∃ j, x ∈ S j r := by
    filter_upwards [eventually_all.mpr (fun j : s => hcov j.val), self_mem_nhdsWithin]
      with r hr hr'
    change 0 < r at hr'
    intro x hx hdist
    have ht : x ∈ thickening (5*r) D := (mem_thickening_iff_infDist_lt hne).mpr (by linarith)
    obtain ⟨d,hd',hdx⟩ := mem_thickening_iff.mp ht
    obtain ⟨j,hj,hu⟩ := mem_iUnion₂.mp (hs hd')
    let k : s := ⟨j,hj⟩
    rcases hr k d ⟨hd',hu⟩ x hx hdx with ht' | hstrip
    · have le : A j*r ≤ max 1 C*r := mul_le_mul_of_nonneg_right
        ((hC (mem_range_self k)).trans (le_max_right _ _)) hr'.le
      exact Or.inl ⟨⟨hx,thickening_mono le _ ht'.1.2⟩,thickening_mono le _ ht'.2⟩
    exact Or.inr ⟨k,hstrip⟩
  let P := fun (r : ℝ) (f : X → ℝ) => ∃ w : smoothFields n, ∃ i,
    f = w.val i ∘ coordinates ∧ ‖smoothGraph b w‖ ≤ R ∧ (∫ x in D, f x ^ 2 ∂μ) ≤ r
  have localBound (j : s) : ∃ a : ℝ, ∀ᶠ r : ℝ in 𝓝[>] 0,
      MeasurableSet (S j r) ∧ S j r ⊆ Ω ∧
      ∀ f, P r f → (∫ x in S j r, f x ^ 2) ≤ a*r^2 := by
    let q := p j.val
    have hin : stripFoot q '' B j.val ⊆ q.region :=
      (hreg j.val).trans inter_subset_left
    obtain ⟨a,ha⟩ := patchStrip_bound q (harea j.val) (hB j.val) hin hb b R (hL j.val).le
    refine ⟨a,?_⟩
    filter_upwards [strip_inside q (hB j.val) hin (L j.val),self_mem_nhdsWithin] with r hr hr'
    refine ⟨?_,hr,?_⟩
    · exact (stripChart q.coord q.height q.lip.continuous).toMeasurableEquiv.measurableEmbedding.measurableSet_image' ((hB j.val).measurableSet.prod measurableSet_Ioc)
    rintro _ ⟨w,i,rfl,hw,ht⟩
    apply ha r hr' hr w hw i
    have hc := ((w.property i).continuous.comp coordinates.continuous).pow 2
    exact (setIntegral_mono_set (hc.continuousOn.integrableOn_compact hcomp)
      (Eventually.of_forall fun _ => sq_nonneg _)
      (Eventually.of_forall ((hreg j.val).trans inter_subset_right))).trans ht
  obtain ⟨M,hM⟩ := quadratic_layer_of_cover ho hb hq
    (lt_of_lt_of_le zero_lt_one (le_max_left 1 C)) K S cover P localBound
  refine ⟨M,?_⟩
  filter_upwards [hM] with r hr
  intro w hw i hk ht
  exact hr _ ((w.property i).continuous.comp coordinates.continuous)
    (fun x => hk _) ⟨w,i,rfl,hw,ht⟩

theorem supported_surface_integral (hD : D ⊆ frontier Ω)
    (μ : Measure X) (f : (Fin n → ℝ) → ℝ) :
    (∫ x in coordinates '' D, f x ∂(cartesianSurface μ).restrict
      (frontier (coordinates '' Ω))) = ∫ x in D, f (coordinates x) ∂μ := by
  have emb : MeasurableEmbedding (coordinates : X → (Fin n → ℝ)) :=
    coordinates.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  have h := (coordinates_surface_preserving Ω μ).restrict_image_emb emb D
  rw [Measure.restrict_restrict_of_subset hD] at h
  exact (h.integral_comp emb f).symm

/-- Actual trace kernel density on a bounded Lipschitz domain with
closed displacement part and quadratic mixed-interface tube growth. -/
theorem lipschitz_mixed_density (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : LeanSolid.Math.HasLipschitzGraphBoundary Ω)
    (hd : IsClosed D) (hD : D ⊆ frontier Ω) (hq : QuadraticInterface Ω D) :
    Dense {w : supportKernel (lipschitz_boundary ho hb hg).trace (coordinates '' D)ᶜ |
      SmoothTest (coordinates '' D)ᶜ (cartesianSurface (lipschitz_boundary ho hb hg).surface) w} := by
  let data := lipschitz_boundary ho hb hg
  let b := coordinates_image_isBounded hb
  have hm : MeasurableSet (coordinates '' D)ᶜ :=
    (coordinates.toHomeomorph.isClosedMap D hd).measurableSet.compl
  by_cases hne : D.Nonempty
  · let := data.finite
    apply dense_supported_of_strip_control b data.trace (coordinates '' D)ᶜ
      (D := D) ho hb hm
    · apply Eventually.of_forall
      intro x hx
      obtain ⟨y,hy,rfl⟩ := not_not.mp hx
      simpa using hy
    intro R K _
    obtain ⟨M,hM⟩ := supported_layer_bound ho hb b data.localArea hd hD hne hq R K
    refine ⟨M,?_⟩
    filter_upwards [hM] with r hr
    intro w hw i hk ht
    rw [compl_compl, supported_surface_integral hD] at ht
    exact hr w hw i hk ht
  apply dense_supported_of_bounded_bulk b data.trace (coordinates '' D)ᶜ ho hm
  intro u
  obtain ⟨R,hR⟩ := bounded_bulk_family b ho hb u.val
  refine ⟨R,fun ε he => ?_⟩
  obtain ⟨_,_,h⟩ := hR ε he
  obtain ⟨_,w,_,hw,he',_⟩ := h (fun _ => True) (Eventually.of_forall fun _ => trivial)
  refine ⟨w,?_,hw,he'⟩
  simp [not_nonempty_iff_eq_empty.mp hne]

end LeanSolid.PDEAtlas
