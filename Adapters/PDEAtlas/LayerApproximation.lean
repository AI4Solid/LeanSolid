import Adapters.PDEAtlas.CutoffEnergy

open MeasureTheory Set Metric Filter LeanSolid.Elastostatics.Sobolev.Domain
open scoped Topology
noncomputable section
namespace LeanSolid.PDEAtlas
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 250000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {Ω D : Set (EuclideanSpace ℝ (Fin n))}
  (b : Bornology.IsBounded (coordinates '' Ω))
  {s : Measure (Fin n → ℝ)} (τ : BoundaryTrace b s) (Γ : Set (Fin n → ℝ))

/-- A quadratic layer estimate for smooth approximants suffices. Its
constant can depend on the target bulk accuracy, but not on the radius. -/
theorem dense_supported_of_layer (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hm : MeasurableSet Γ)
    (hs : ∀ᵐ x ∂s.restrict (frontier (coordinates '' Ω)), x ∉ Γ → coordinates.symm x ∈ D)
    (ha : ∀ u : supportKernel τ Γ, ∃ R : ℝ, ∀ ε : ℝ, 0 < ε →
      ∃ M : ℝ, ∀ᶠ r : ℝ in 𝓝[>] 0, ∃ w : smoothFields n,
        ‖smoothGraph b w‖ ≤ R ∧
        dist (bulkValue b u.val) (smoothGraph b w).fst < ε ∧
        ∀ i, layerMass Ω D r (w.val i ∘ coordinates) ≤ M*r^2) :
    Dense {w : supportKernel τ Γ | SmoothTest Γ s w} := by
  apply dense_supported_of_paired_bulk b τ Γ ho hm
  intro u
  obtain ⟨R,hR⟩ := ha u
  refine ⟨R, fun ε he => ?_⟩
  obtain ⟨M,hM⟩ := hR ε he
  refine ⟨Real.sqrt (2*R^2 + n * (n * (2*M))), fun δ hδ => ?_⟩
  have small : ∀ᶠ r : ℝ in 𝓝[>] 0, (n : ℝ) * (M*r^2) < δ^2 := by
    have h : Continuous (fun r : ℝ => (n : ℝ) * (M*r^2)) := by fun_prop
    exact (h.continuousWithinAt (x := 0) (s := Ioi 0)).eventually
      (gt_mem_nhds (by simpa using pow_pos hδ 2))
  obtain ⟨r,hr,hl,w,hw,he',hmass⟩ :=
    ((eventually_mem_set.mpr self_mem_nhdsWithin).and (small.and hM)).exists
  change 0 < r at hr
  obtain ⟨χ,hχ,hc,hzero,hout,hd⟩ := LeanSolid.Math.smooth_distance_cutoff volume D hr
  obtain ⟨hv,hg⟩ := masked_estimates b hb hχ hr hc hout hd w M hmass
  refine ⟨w,masked χ hχ w,?_,hw,?_,he',?_⟩
  · intro i
    filter_upwards [hs] with x hx
    intro h
    change χ (coordinates.symm x) * w.val i x = 0
    rw [hzero _ (by rw [infDist_zero_of_mem (hx h)]; exact hr.le),zero_mul]
  · change ‖smoothGraph b (masked χ hχ w)‖ ≤ _
    apply Real.le_sqrt_of_sq_le
    exact hg.trans (by gcongr)
  · change dist (smoothGraph b w).fst (smoothGraph b (masked χ hχ w)).fst < δ
    rw [dist_comm]
    exact lt_of_pow_lt_pow_left₀ 2 hδ.le (hv.trans_lt hl)

end LeanSolid.PDEAtlas
