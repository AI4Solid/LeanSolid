module

public import LeanSolid.RigidBody.GraspingSheet
public import LeanSolid.RigidBody.GraspingEdgeEnd

/-! Regular surface patches and one-sided limits at convex singularities. -/
@[expose] public section
noncomputable section
namespace LeanSolid.RigidBody.Grasping

open LeanSolid.Math Filter Set Module Submodule
open scoped Topology RealInnerProductSpace

local notation "V" => Vector 3
local notation "W" => SpatialWrench

variable {S : Set W} {p n u d : V}


local notation "U" => Vector 2


def FaceData (S : Set W) (p n : U → V) (z : U) : Prop :=
  ContDiffAt ℝ 2 p z ∧ DifferentiableAt ℝ n z ∧ n z ≠ 0 ∧
  (∀ v : V, n z ⬝ᵥ v = 0 → ∃ u, fderiv ℝ p z u = v) ∧
  (∀ u : U, n z ⬝ᵥ fderiv ℝ p z u = 0) ∧ spatialFinger 0 (p z) (n z) ∈ S

def FaceInterior (S : Set W) : Set W :=
  {x | ∃ (p n : U → V) (z : U), (∀ᶠ y in 𝓝 z, FaceData S p n y) ∧
    x = spatialFinger 0 (p z) (n z)}

theorem faceInterior_subset (S : Set W) : FaceInterior S ⊆ S := by
  rintro _ ⟨p,n,z,h,rfl⟩
  exact h.self_of_nhds.2.2.2.2.2

theorem faceInterior_rates {R : Set W} (sub : FaceInterior S ⊆ R) {x : W}
    (hx : x ∈ FaceInterior S) : SymmetricRay R x := by
  obtain ⟨p,n,z,near,rfl⟩ := hx
  obtain ⟨hp,hn,nz,sur,_,_⟩ := near.self_of_nhds
  let T := fun y : U => y + z
  have zero : T 0 = z := zero_add _
  have smooth : ContDiff ℝ 2 T := by unfold T; fun_prop
  have dt (y : U) : HasFDerivAt T (ContinuousLinearMap.id ℝ U) y :=
    (hasFDerivAt_id y).add_const z
  have dp (y : U) (hy : ContDiffAt ℝ 2 p (T y)) :
      fderiv ℝ (p ∘ T) y = fderiv ℝ p (T y) :=
    ((hy.differentiableAt (by norm_num)).hasFDerivAt.comp y (dt y)).fderiv
  have ct : Tendsto T (𝓝 0) (𝓝 z) := zero ▸ smooth.continuous.continuousAt.tendsto
  apply SurfaceRay.symmetric
  refine ⟨p ∘ T,n ∘ T,?_,?_,?_,?_,?_,?_⟩
  · exact (show ContDiffAt ℝ 2 p (T 0) by rwa [zero]).comp _ smooth.contDiffAt
  · exact (show DifferentiableAt ℝ n (T 0) by rwa [zero]).comp _ (dt _).differentiableAt
  · simpa [zero]
  · simp [zero,spatialFinger,torque]
  · rw [dp _ (by rwa [zero])]
    simpa [zero]
  filter_upwards [ct.eventually (eventually_eventually_nhds.mpr near)] with y hy
  refine ⟨sub ⟨p,n,T y,hy,by simp [spatialFinger,torque]⟩,?_⟩
  rw [dp _ hy.self_of_nhds.1]
  exact hy.self_of_nhds.2.2.2.2.1

/-- A patch whose parameter domain can end at the contact. -/
def FaceLimit (S : Set W) (x : W) : Prop :=
  ∃ (p n : U → V) (O : Set U) (z : U), IsOpen O ∧ z ∈ closure O ∧
    ContinuousWithinAt p O z ∧ ContinuousWithinAt n O z ∧
    (∀ y ∈ O, FaceData S p n y) ∧ x = spatialFinger 0 (p z) (n z)

theorem FaceLimit.approx {x : W} (h : FaceLimit S x) : x ∈ closure (FaceInterior S) := by
  obtain ⟨p,n,O,z,op,mem,hp,hn,data,rfl⟩ := h
  have := mem_closure_iff_nhdsWithin_neBot.mp mem
  have ct : ContinuousWithinAt (fun y => spatialFinger 0 (p y) (n y)) O z := by
    change ContinuousWithinAt (fun y => (n y,continuousCrossProduct (p y - 0) (n y))) O z
    have hF : Continuous (fun z : V × V => (z.2,continuousCrossProduct (z.1 - 0) z.2)) := by
      fun_prop
    exact (hF.tendsto (p z,n z)).comp (hp.tendsto.prodMk_nhds hn.tendsto)
  apply isClosed_closure.mem_of_tendsto ct.tendsto
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact subset_closure ⟨p,n,y,(eventually_mem_set.mpr (op.mem_nhds hy)).mono data,rfl⟩

def regularLoads (S : Set W) := FaceInterior S ∪ EdgeInterior S

theorem regularLoads_subset (S : Set W) : regularLoads S ⊆ S :=
  union_subset (faceInterior_subset S) (edgeInterior_subset S)

theorem regularLoads_rates (S : Set W) (x) (hx : x ∈ regularLoads S) :
    SymmetricRay (regularLoads S) x :=
  hx.elim (fun h => faceInterior_rates subset_union_left h)
    (fun h => edgeInterior_rates subset_union_right h)

local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "e" => EuclideanSpace.equiv (Fin 3) ℝ

variable {K : Set E} {b c : E}

/-- Two distinct inward supporting face normals at the same point. -/
def ConvexJunction (K : Set E) (b : E) : Prop :=
  ∃ f g : GraspFace b, f.unit ≠ g.unit ∧ IsLocalMinOn f.level K b ∧ IsLocalMinOn g.level K b

theorem ConvexJunction.excludes (j : ConvexJunction K b) (hb : IsolatedTouch K c b) : False := by
  obtain ⟨f,g,ne,hf,hg⟩ := j
  have rate (d : GraspFace b) : HasFDerivAt d.level (‖d.gradient‖ • innerSL ℝ d.unit) b := by
    rw [GraspFace.unit,map_smul,smul_inv_smul₀ (norm_ne_zero_iff.mpr d.nonzero)]
    exact d.differential
  exact not_two_distinct_face_normals_of_local_face_minima c b f.unit g.unit
    (dist c b) _ _ hb.2.1 (norm_pos_iff.mpr f.nonzero) (norm_pos_iff.mpr g.nonzero)
    (dist_eq_norm _ _).symm f.length g.length ne f.level g.level
    (hf.mono hb.2.2.1) (hg.mono hb.2.2.1) (rate f) (rate g)

/-- Each allowed direction has a regular surface patch, comes from a closed
interval of dihedral normals, or is an incident face limit at a convex junction.
The conditions are imposed on positions and normals, independently of the ball. -/
def PiecewiseContacts (K : Set E) (A : E → E → Prop) : Prop :=
  ∀ p ∈ frontier K, ∀ n : E, (∃ a : ℝ, 0 < a ∧ A p (a • n)) →
    let S := contactRays K A
    let x := spatialFinger 0 (e p) (e n)
    x ∈ FaceInterior S ∨ ClosedEdgeRay S x ∨ (ConvexJunction K p ∧ FaceLimit S x)

variable {A : E → E → Prop}

theorem PiecewiseContacts.dense (h : PiecewiseContacts K A) :
    contactRays K A ⊆ closure (regularLoads (contactRays K A)) := by
  rintro _ ⟨p,n,hp,hn,rfl⟩
  rcases h p hp n hn with face|edge|⟨_,lim⟩
  · exact subset_closure (Or.inl face)
  · exact closure_mono subset_union_right edge.approx
  exact closure_mono subset_union_left lim.approx

theorem PiecewiseContacts.rates (h : PiecewiseContacts K A) : DenseRates (contactRays K A) :=
  ⟨_,regularLoads_subset _,h.dense,regularLoads_rates _⟩

theorem PiecewiseContacts.changes (h : PiecewiseContacts K A)
    (model : ∀ x ∈ frontier K, HasLocalContactModel K A x) (hb : IsolatedTouch K c b) :
    ChangesRay (contactRays K A) (ballRay c b) := by
  have leg := exists_admissible_radial_ray_of_ball_local_models K A c b (dist c b)
    hb.2.1 (dist_eq_norm _ _).symm hb.2.2.1 (model b hb.1)
  rcases h b hb.1 (c-b) leg with face|edge|⟨conv,_⟩
  · exact hb.changes_of_symmetric (faceInterior_rates (faceInterior_subset _) face)
  · exact edge.changes
  exact (conv.excludes hb).elim

theorem seven_of_piecewise_contacts (D : GraspAtlas K) (hc : IsCompact K)
    (noaxis : ¬ ∃ center axis : V, axis ≠ 0 ∧
      ∀ x t, (e).symm (rotationOrbit center axis x t) ∈ K ↔ (e).symm x ∈ K)
    (pieces : PiecewiseContacts K (atlasFinger D))
    (b : Fin 4 → E) (inj : Function.Injective b)
    (hi : ∀ i, IsolatedTouch K c (b i)) (same : ∀ i j, dist c (b i) = dist c (b j))
    (weak : ¬ ∃ d : E, ∀ i, ⟪d,b i - c⟫ < 0) :
    ∃ q n : Fin 7 → E, (∀ j, q j ∈ frontier K ∧ atlasFinger D (q j) (n j)) ∧
      IsFormClosure (fun j => spatialFinger 0 (e (q j)) (e (n j))) := by
  have ne : K.Nonempty := ⟨b 0,hc.isClosed.frontier_subset (hi 0).1⟩
  have model := fun x hx => (atlas_incident D x hx).piece.contact
  exact seven_of_four_moving hc.isClosed model pieces.rates (atlas_rays_span D hc ne noaxis)
    b inj hi same (fun i => pieces.changes model (hi i)) weak

end LeanSolid.RigidBody.Grasping
