module

public import LeanSolid.RigidBody.GraspingRegularLoads

/-! Geometric chart formulation of the seven-finger theorem. -/
@[expose] public section
noncomputable section
namespace LeanSolid.RigidBody.Grasping

open LeanSolid.Math Filter Set Module Submodule
open scoped Topology RealInnerProductSpace

local notation "V" => Vector 3
local notation "W" => SpatialWrench


local notation "U" => Vector 2


local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "e" => EuclideanSpace.equiv (Fin 3) ℝ

variable {K : Set E} {A : E → E → Prop} {c : E}

def RegularSurface (K : Set E) (A : E → E → Prop) (p n : U → V) (z : U) : Prop :=
  ContDiffAt ℝ 2 p z ∧ DifferentiableAt ℝ n z ∧ n z ≠ 0 ∧
  (∀ v : V, n z ⬝ᵥ v = 0 → ∃ u, fderiv ℝ p z u = v) ∧
  (∀ u : U, n z ⬝ᵥ fderiv ℝ p z u = 0) ∧
  (e).symm (p z) ∈ frontier K ∧ A ((e).symm (p z)) ((e).symm (n z))

theorem RegularSurface.scaled {p n : U → V} {z : U}
    (h : RegularSurface K A p n z) {a : ℝ} (ha : 0 < a) :
    FaceData (contactRays K A) p (fun y => a⁻¹ • n y) z := by
  obtain ⟨hp,hn,nz,sur,orth,mem,leg⟩ := h
  refine ⟨hp,hn.const_smul a⁻¹,smul_ne_zero (inv_ne_zero ha.ne') nz,?_,?_,?_⟩
  · intro v hv
    apply sur
    simpa [smul_dotProduct,ha.ne'] using hv
  · intro u
    simp [smul_dotProduct,orth]
  exact ⟨(e).symm (p z),a⁻¹ • (e).symm (n z),mem,
    ⟨a,ha,by rwa [smul_inv_smul₀ ha.ne']⟩,by rw [map_smul]; rfl⟩

def RegularDihedral (K : Set E) (A : E → E → Prop) (q f g : ℝ → V) (t : ℝ) : Prop :=
  ∃ u v w : V, HasDerivAt q u t ∧ HasDerivAt f v t ∧ HasDerivAt g w t ∧
    u ≠ 0 ∧ u ⬝ᵥ f t = 0 ∧ u ⬝ᵥ g t = 0 ∧ f t ≠ 0 ∧ g t ∉ ℝ ∙ f t ∧
    (e).symm (q t) ∈ frontier K ∧
    ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a+b = 1 →
      A ((e).symm (q t)) ((e).symm (a • f t + b • g t))

theorem RegularDihedral.edge {q f g : ℝ → V} {t : ℝ}
    (h : RegularDihedral K A q f g t) : EdgeData (contactRays K A) q f g t := by
  obtain ⟨u,v,w,dq,df,dg,ne,hf,hg,nz,ind,mem,leg⟩ := h
  refine ⟨u,v,w,dq,df,dg,ne,hf,hg,nz,ind,?_⟩
  intro a b ha hb ab
  refine ⟨(e).symm (q t),(e).symm (a • f t + b • g t),mem,
    ⟨(a+b)⁻¹,inv_pos.mpr ab,?_⟩,rfl⟩
  rw [← map_smul,smul_add,smul_smul,smul_smul]
  exact leg _ _ (by positivity) (by positivity) (by rw [← mul_add,inv_mul_cancel₀ ab.ne'])

/-- Charts describe actual positions and permitted normals. At a convex
junction each permitted normal extends from an incident open face. -/
def PiecewiseSmoothBoundary (K : Set E) (A : E → E → Prop) : Prop :=
  ∀ x ∈ frontier K, ∀ m, A x m →
    (∃ (p n : U → V) (z : U), (∀ᶠ y in 𝓝 z, RegularSurface K A p n y) ∧
      p z = e x ∧ n z = e m) ∨
    (∃ (q f g : ℝ → V) (a b : ℝ), (∀ᶠ t in 𝓝 0, RegularDihedral K A q f g t) ∧
      q 0 = e x ∧ 0 ≤ a ∧ 0 ≤ b ∧ a+b = 1 ∧ a • f 0 + b • g 0 = e m) ∨
    (ConvexJunction K x ∧ ∃ (p n : U → V) (O : Set U) (z : U), IsOpen O ∧ z ∈ closure O ∧
      ContinuousWithinAt p O z ∧ ContinuousWithinAt n O z ∧
      (∀ y ∈ O, RegularSurface K A p n y) ∧ p z = e x ∧ n z = e m)

theorem PiecewiseSmoothBoundary.contacts (h : PiecewiseSmoothBoundary K A) :
    PiecewiseContacts K A := by
  rintro x hx m ⟨r,hr,leg⟩
  rcases h x hx _ leg with ⟨p,n,z,near,hp,hn⟩|⟨q,f,g,a,b,near,hq,ha,hb,sum,mix⟩|
    ⟨j,p,n,O,z,op,mem,cp,cn,data,hp,hn⟩
  · exact Or.inl ⟨p,fun y => r⁻¹ • n y,z,near.mono (fun _ d => d.scaled hr),
      by simp [hp,hn,inv_smul_smul₀ hr.ne']⟩
  · refine Or.inr (Or.inl ⟨q,f,g,r⁻¹*a,r⁻¹*b,near.mono (fun _ d => d.edge),
      by positivity,by positivity,by rw [← mul_add,sum,mul_one]; positivity,?_⟩)
    rw [← smul_smul,← smul_smul,← smul_add,mix,map_smul,inv_smul_smul₀ hr.ne',hq]
  exact Or.inr (Or.inr ⟨j,p,fun y => r⁻¹ • n y,O,z,op,mem,cp,cn.const_smul r⁻¹,
    fun y hy => (data y hy).scaled hr,by simp [hp,hn,inv_smul_smul₀ hr.ne']⟩)

theorem seven_of_piecewise_smooth (D : GraspAtlas K) (hc : IsCompact K)
    (noaxis : ¬ ∃ center axis : V, axis ≠ 0 ∧
      ∀ x t, (e).symm (rotationOrbit center axis x t) ∈ K ↔ (e).symm x ∈ K)
    (pieces : PiecewiseSmoothBoundary K (atlasFinger D))
    (b : Fin 4 → E) (inj : Function.Injective b)
    (hi : ∀ i, IsolatedTouch K c (b i)) (same : ∀ i j, dist c (b i) = dist c (b j))
    (weak : ¬ ∃ d : E, ∀ i, ⟪d,b i - c⟫ < 0) :
    ∃ q n : Fin 7 → E, (∀ j, q j ∈ frontier K ∧ atlasFinger D (q j) (n j)) ∧
      IsFormClosure (fun j => spatialFinger 0 (e (q j)) (e (n j))) :=
  seven_of_piecewise_contacts D hc noaxis pieces.contacts b inj hi same weak

end LeanSolid.RigidBody.Grasping
