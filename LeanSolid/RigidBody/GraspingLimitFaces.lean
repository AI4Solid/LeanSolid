module

public import LeanSolid.RigidBody.GraspingPatch
public import LeanSolid.RigidBody.GraspingInvariance
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Passing from incident face normals to contacts on regular patches.
Only the separating inequality is extended to the boundary. -/
@[expose] public section
noncomputable section
namespace LeanSolid.RigidBody.Grasping

open LeanSolid.Math Filter Set Module Submodule
open scoped Topology

local notation "V" => Vector 3
local notation "W" => SpatialWrench
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "e" => EuclideanSpace.equiv (Fin 3) ℝ

def patchLoads (G : Set (V × V)) : Set W :=
  (fun z => spatialFinger 0 z.1 z.2) '' G

structure RegularFaces (K : Set E) (G : Set (V × V)) : Prop where
  legal : G ⊆ regularInwardContactGraph ((e).symm ⁻¹' K)
  patches : ∀ z ∈ G, ContactPatch (patchLoads G) z.1 z.2
  incident : HasInnerContactFaces K (fun z : closure G => z.val.1)
    (fun z : closure G => z.val.2)

variable {K : Set E} {G : Set (V × V)}

theorem RegularFaces.regular (h : RegularFaces K G) : RegularContacts (patchLoads G) := by
  rintro _ ⟨z,hz,rfl⟩
  exact ⟨z.1,z.2,by simp [spatialFinger,torque],h.patches z hz⟩

theorem RegularFaces.positive (h : RegularFaces K G) (hc : IsCompact K) (hne : K.Nonempty)
    (ha : ∀ center axis : V, axis ≠ 0 →
      ¬ ∀ x t, (e).symm (rotationOrbit center axis x t) ∈ K ↔ (e).symm x ∈ K) :
    IsPositiveSpanning (fun w : patchLoads G => w.val) := by
  by_contra hn
  obtain ⟨f,hf,hs⟩ := (not_positiveSpanning_iff_separator _).mp hn
  let F := fun z : V × V => f (spatialFinger 0 z.1 z.2)
  have hF : Continuous F := by
    change Continuous (fun z : V × V => f (z.2,continuousCrossProduct (z.1-0) z.2))
    fun_prop
  have hl : closure G ⊆ {z | F z ≤ 0} := by
    apply closure_minimal _ (isClosed_le hF continuous_const)
    intro z hz
    exact hs ⟨_,z,hz,rfl⟩
  obtain ⟨c,a,ha',he⟩ := exists_rotation_symmetry_of_inner_faces_not_positiveSpanning
    K hc hne 0 _ _ h.incident ((not_positiveSpanning_iff_separator _).mpr
      ⟨f,hf,fun z => hl z.property⟩)
  exact ha c a ha' he

theorem RegularFaces.seven (h : RegularFaces K G) (hc : IsCompact K) (hne : K.Nonempty)
    (ha : ∀ center axis : V, axis ≠ 0 →
      ¬ ∀ x t, (e).symm (rotationOrbit center axis x t) ∈ K ↔ (e).symm x ∈ K)
    (hd : AvoidsPair (fun w : patchLoads G => w.val)) :
    ∃ z : Fin 7 → V × V, (∀ i, z i ∈ G) ∧
      IsFormClosure (fun i => spatialFinger 0 (z i).1 (z i).2) := by
  obtain ⟨w,hw,hclose⟩ := h.regular.seven hd (h.positive hc hne ha)
  change ∀ i, ∃ z ∈ G, spatialFinger 0 z.1 z.2 = w i at hw
  choose z hz he using hw
  exact ⟨z,hz,by simpa only [he] using hclose⟩

/-- A local parametrization of the regular contacts, with full tangent
image. The normal field need only be continuous at the base point. -/
def ContactChartAt (G : Set (V × V)) (z : V × V) : Prop :=
  z.2 ≠ 0 ∧ ∃ (a b : Vector 2 → V) (D : Vector 2 →L[ℝ] V),
    a 0 = z.1 ∧ b 0 = z.2 ∧ HasFDerivAt a D 0 ∧ ContinuousAt b 0 ∧
    (∀ v : V, z.2 ⬝ᵥ v = 0 → ∃ u, D u = v) ∧
    ∀ᶠ u in 𝓝 0, (a u,b u) ∈ G

theorem ContactChartAt.patch {z : V × V} (h : ContactChartAt G z) :
    ContactPatch (patchLoads G) z.1 z.2 := by
  obtain ⟨hn,a,b,D,ha,hb,hd,hb',hr,hg⟩ := h
  refine ⟨hn,?_⟩
  intro v hv
  obtain ⟨u,rfl⟩ := hr v hv
  let c := fun t : ℝ => t • u
  have hc : HasDerivAt c u 0 := by
    simpa [c] using (hasDerivAt_id' (0 : ℝ)).smul_const u
  have hz : c 0 = 0 := zero_smul _ _
  have ht : Tendsto c (𝓝 0) (𝓝 0) := hz ▸ hc.continuousAt.tendsto
  refine ⟨a ∘ c,b ∘ c,by simp [hz,ha],?_,?_,?_⟩
  · exact (show HasFDerivAt a D (c 0) from hz.symm ▸ hd).comp_hasDerivAt 0 hc
  · rw [← hb]
    exact hb'.tendsto.comp ht
  filter_upwards [ht.eventually hg] with t hmem
  exact ⟨_,hmem,by simp [spatialFinger,torque]⟩

theorem seven_of_incident_charts
    (hc : IsCompact K) (hne : K.Nonempty)
    (ha : ∀ center axis : V, axis ≠ 0 →
      ¬ ∀ x t, (e).symm (rotationOrbit center axis x t) ∈ K ↔ (e).symm x ∈ K)
    (legal : G ⊆ regularInwardContactGraph ((e).symm ⁻¹' K))
    (chart : ∀ z ∈ G, ContactChartAt G z)
    (incident : HasInnerContactFaces K (fun z : closure G => z.val.1)
      (fun z : closure G => z.val.2))
    (hd : AvoidsPair (fun w : patchLoads G => w.val)) :
    ∃ z : Fin 7 → V × V, (∀ i, z i ∈ G ∩ regularInwardContactGraph ((e).symm ⁻¹' K)) ∧
      IsFormClosure (fun i => spatialFinger 0 (z i).1 (z i).2) := by
  have h : RegularFaces K G := ⟨legal,fun z hz => (chart z hz).patch,incident⟩
  obtain ⟨z,hz,he⟩ := h.seven hc hne ha hd
  exact ⟨z,fun i => ⟨hz i,legal (hz i)⟩,he⟩

end LeanSolid.RigidBody.Grasping
