import Adapters.PDEAtlas.BoundedFamily
import Mathlib.Topology.MetricSpace.Thickening

open MeasureTheory Set Metric Filter LeanSolid.Elastostatics.Sobolev.Domain
open scoped Topology
noncomputable section
namespace LeanSolid.PDEAtlas
set_option maxHeartbeats 1200000
variable {n : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin n)

/-- Points inside the body close to both boundary portions. Open
thickenings also handle empty portions without a distance convention. -/
def mixedTube (Ω D : Set X) (t : ℝ) : Set X :=
  Ω ∩ thickening t D ∩ thickening t (frontier Ω \ D)

/-- Quadratic volume growth at the interface, expressed without a
parametrization or an assumed estimate for Sobolev functions. -/
def QuadraticInterface (Ω D : Set X) : Prop :=
  ∃ C : ℝ, ∀ᶠ t : ℝ in 𝓝[>] 0, volume.real (mixedTube Ω D t) ≤ C*t^2

variable {Ω D : Set (EuclideanSpace ℝ (Fin n))}

theorem mixedTube_mass (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (h : QuadraticInterface Ω D) {L : ℝ} (hl : 0 < L) (K : ℝ) :
    ∃ M : ℝ, ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ f : X → ℝ, Continuous f →
      (∀ x, |f x| ≤ K) →
      (∫ x in mixedTube Ω D (L*r), f x ^ 2) ≤ M*r^2 := by
  obtain ⟨C,hC⟩ := h
  have ht : Tendsto (fun r : ℝ => L*r) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using (tendsto_const_nhds (x := L)).mul (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0))
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact mul_pos hl hr
  refine ⟨C*L^2*K^2,?_⟩
  filter_upwards [ht.eventually hC] with r hr
  intro f hf hk
  let T := mixedTube Ω D (L*r)
  have hT : MeasurableSet T := ((ho.inter isOpen_thickening).inter isOpen_thickening).measurableSet
  have hi {g : X → ℝ} (hg : Continuous g) : IntegrableOn g T :=
    (hg.continuousOn.integrableOn_compact hb.isCompact_closure).mono_set
      (fun x (hx : x ∈ T) => subset_closure hx.1.1)
  refine (setIntegral_mono_on (hi (hf.pow 2)) (hi (continuous_const (y := K^2))) hT
    (fun x _ => by simpa only [sq_abs, Pi.pow_apply] using pow_le_pow_left₀ (abs_nonneg _) (hk x) 2)).trans ?_
  rw [setIntegral_const, smul_eq_mul]
  exact (mul_le_mul_of_nonneg_right hr (sq_nonneg K)).trans_eq (by ring)

/-- Overlaps in a finite strip cover only increase the majorant. -/
theorem layerMass_cover {ι : Type*} [Fintype ι] (ho : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) {r : ℝ} {T : Set X} {S : ι → Set X}
    (ht : MeasurableSet T) (ht' : T ⊆ Ω)
    (hs : ∀ i, MeasurableSet (S i)) (hs' : ∀ i, S i ⊆ Ω)
    (cover : ∀ x ∈ Ω, infDist x D ≤ 4*r → x ∈ T ∨ ∃ i, x ∈ S i)
    {f : X → ℝ} (hf : Continuous f) :
    layerMass Ω D r f ≤ (∫ x in T, f x ^ 2) + ∑ i, ∫ x in S i, f x ^ 2 := by
  let g := fun x => f x ^ 2
  have hi : IntegrableOn g Ω :=
    ((hf.pow 2).continuousOn.integrableOn_compact hb.isCompact_closure).mono_set subset_closure
  have eq (A : Set X) (ha : MeasurableSet A) (ha' : A ⊆ Ω) :
      (∫ x in Ω, A.indicator g x) = ∫ x in A, g x := by
    rw [integral_indicator ha, Measure.restrict_restrict ha, inter_eq_left.mpr ha']
  have hsum : IntegrableOn (fun x => ∑ i, (S i).indicator g x) Ω :=
    integrable_finsetSum _ fun i _ => hi.indicator (hs i)
  have h : layerMass Ω D r f ≤
      ∫ x in Ω, T.indicator g x + ∑ i, (S i).indicator g x := by
    refine integral_mono_of_nonneg ?_ ((hi.indicator ht).add hsum) ?_
    · exact Eventually.of_forall fun x => indicator_nonneg (fun y _ => sq_nonneg (f y)) x
    filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
    have hn (A : Set X) : 0 ≤ A.indicator g x :=
      indicator_nonneg (fun y _ => sq_nonneg (f y)) x
    have hp := Finset.sum_nonneg (s := Finset.univ) (fun i _ => hn (S i))
    change _ ≤ T.indicator g x + ∑ i, (S i).indicator g x
    by_cases hy : infDist x D ≤ 4*r
    · rw [indicator_of_mem (show x ∈ {y | infDist y D ≤ 4*r} from hy)]
      rcases cover x hx hy with hxt | ⟨i,hxi⟩
      · rw [indicator_of_mem hxt]
        exact le_add_of_nonneg_right hp
      · refine le_add_of_nonneg_of_le (hn T) ?_
        have hh := Finset.single_le_sum (f := fun j => (S j).indicator g x)
          (fun j _ => hn (S j)) (Finset.mem_univ i)
        rwa [indicator_of_mem hxi] at hh
    rw [indicator_of_notMem (show x ∉ {y | infDist y D ≤ 4*r} from hy)]
    exact add_nonneg (hn T) hp
  rw [integral_add (hi.indicator ht) hsum, integral_finsetSum _ (fun i _ => hi.indicator (hs i)),
    eq T ht ht'] at h
  exact h.trans_eq (congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => eq _ (hs i) (hs' i)))

/-- Combine a fixed finite family of shrinking strips and the interface tube.
No disjointness of the chart domains is needed. -/
theorem quadratic_layer_of_cover {ι : Type*} [Fintype ι] (ho : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (h : QuadraticInterface Ω D)
    {L : ℝ} (hl : 0 < L) (K : ℝ) (S : ι → ℝ → Set X)
    (cover : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ x ∈ Ω, infDist x D ≤ 4*r →
      x ∈ mixedTube Ω D (L*r) ∨ ∃ i, x ∈ S i r)
    (P : ℝ → (X → ℝ) → Prop)
    (localBound : ∀ i, ∃ A : ℝ, ∀ᶠ r : ℝ in 𝓝[>] 0,
      MeasurableSet (S i r) ∧ S i r ⊆ Ω ∧
      ∀ f, P r f → (∫ x in S i r, f x ^ 2) ≤ A*r^2) :
    ∃ M : ℝ, ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ f : X → ℝ, Continuous f →
      (∀ x, |f x| ≤ K) → P r f → layerMass Ω D r f ≤ M*r^2 := by
  choose A hA using localBound
  obtain ⟨B,hB⟩ := mixedTube_mass ho hb h hl K
  refine ⟨B + ∑ i, A i,?_⟩
  filter_upwards [cover,hB,eventually_all.mpr hA] with r hr ht hs
  intro f hf hk hp
  refine (layerMass_cover (T := mixedTube Ω D (L*r)) (S := fun i => S i r) ho hb
    ((ho.inter isOpen_thickening).inter isOpen_thickening).measurableSet
    (fun _ hx => hx.1.1) (fun i => (hs i).1) (fun i => (hs i).2.1) hr hf).trans ?_
  rw [add_mul, Finset.sum_mul]
  exact add_le_add (ht f hf hk) (Finset.sum_le_sum fun i _ => (hs i).2.2 f hp)

end LeanSolid.PDEAtlas
