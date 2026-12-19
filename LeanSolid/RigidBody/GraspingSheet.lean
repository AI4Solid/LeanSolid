module

public import LeanSolid.RigidBody.GraspingEdgeSheet
public import LeanSolid.RigidBody.GraspingAtlasSpan
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! Normal rates from ordinary surface charts. -/
@[expose] public section
noncomputable section
namespace LeanSolid.RigidBody.Grasping

open LeanSolid.Math Filter Set Module Submodule
open scoped Topology RealInnerProductSpace

local notation "V" => Vector 3
local notation "W" => SpatialWrench

variable {S : Set W} {p n u d : V}


local notation "U" => Vector 2

private def dotForm : V →L[ℝ] V →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap.comp
    (show V →ₗ[ℝ] V →ₗ[ℝ] ℝ from {
      toFun := faceDot
      map_add' := by intro x y; apply LinearMap.ext; intro z; exact add_dotProduct x y z
      map_smul' := by intro r x; apply LinearMap.ext; intro z; exact smul_dotProduct r x z }))

/-- Differentiate normality along a patch and use symmetry of the second derivative
of the position map. Normalization of the normal field is unnecessary. -/
theorem chart_symmetric (a b : U → V) (ha : ContDiffAt ℝ 2 a 0)
    (hb : DifferentiableAt ℝ b 0)
    (orth : ∀ᶠ z in 𝓝 (0 : U), ∀ v : U, b z ⬝ᵥ fderiv ℝ a z v = 0)
    (u v : U) :
    fderiv ℝ b 0 u ⬝ᵥ fderiv ℝ a 0 v = fderiv ℝ b 0 v ⬝ᵥ fderiv ℝ a 0 u := by
  have da := (ha.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt one_ne_zero
  have eq (s t : U) :
      b 0 ⬝ᵥ fderiv ℝ (fderiv ℝ a) 0 s t + fderiv ℝ b 0 s ⬝ᵥ fderiv ℝ a 0 t = 0 := by
    have d := da.hasFDerivAt.clm_apply (hasFDerivAt_const t (0 : U))
    have hh := dotForm.hasFDerivAt_of_bilinear hb.hasFDerivAt d
    have he := hh.congr_of_eventuallyEq
      (show (fun _ : U => (0 : ℝ)) =ᶠ[𝓝 0] _ from orth.mono fun z hz => (hz t).symm)
    have hz := he.unique (hasFDerivAt_const (0 : ℝ) (0 : U))
    simpa [dotForm,faceDot] using DFunLike.congr_fun hz s
  have sym := ha.isSymmSndFDerivAt (by norm_num) u v
  have h := eq u v
  rw [sym] at h
  exact add_left_cancel (h.trans (eq v u).symm)

def SurfaceRay (S : Set W) (x : W) : Prop :=
  ∃ a b : U → V, ContDiffAt ℝ 2 a 0 ∧ DifferentiableAt ℝ b 0 ∧ b 0 ≠ 0 ∧
    x = (b 0,crossProduct (a 0) (b 0)) ∧
    (∀ v : V, b 0 ⬝ᵥ v = 0 → ∃ u, fderiv ℝ a 0 u = v) ∧
    ∀ᶠ z in 𝓝 (0 : U), (b z,crossProduct (a z) (b z)) ∈ S ∧
      ∀ v : U, b z ⬝ᵥ fderiv ℝ a z v = 0

theorem SurfaceRay.symmetric {x : W} (h : SurfaceRay S x) : SymmetricRay S x := by
  classical
  obtain ⟨a,b,ha,hb,nz,rfl,sur,near⟩ := h
  have pre (v : V) : ∃ u, b 0 ⬝ᵥ v = 0 → fderiv ℝ a 0 u = v := by
    by_cases hv : b 0 ⬝ᵥ v = 0
    · obtain ⟨u,hu⟩ := sur v hv
      exact ⟨u,fun _ => hu⟩
    exact ⟨0,fun eq => (hv eq).elim⟩
  choose lift hl using pre
  refine ⟨a 0,b 0,nz,rfl,fun v => fderiv ℝ b 0 (lift v),?_,?_⟩
  · intro v w hv hw
    have eq := chart_symmetric a b ha hb (near.mono fun _ hz => hz.2) (lift v) (lift w)
    rwa [hl v hv,hl w hw] at eq
  intro v hv
  let c := fun t : ℝ => t • lift v
  have dc : HasDerivAt c (lift v) 0 := by
    simpa [c] using (hasDerivAt_id' (0 : ℝ)).smul_const (lift v)
  have z : c 0 = 0 := zero_smul _ _
  have ct : Tendsto c (𝓝 0) (𝓝 0) := z ▸ dc.continuousAt.tendsto
  have da := (ha.differentiableAt (by norm_num)).hasFDerivAt
  refine ⟨a ∘ c,b ∘ c,by simp [z],by simp [z],?_,?_,?_⟩
  · have dd := (show HasFDerivAt a (fderiv ℝ a 0) (c 0) by rwa [z]).comp_hasDerivAt 0 dc
    rwa [hl v hv] at dd
  · exact (show HasFDerivAt b (fderiv ℝ b 0) (c 0) by rw [z]; exact hb.hasFDerivAt).comp_hasDerivAt 0 dc
  exact (ct.eventually near).mono fun _ hz => hz.1

def EdgeRay (S : Set W) (x : W) : Prop :=
  ∃ (q f g : ℝ → V) (u v w : V) (a b : ℝ),
    HasDerivAt q u 0 ∧ HasDerivAt f v 0 ∧ HasDerivAt g w 0 ∧ u ≠ 0 ∧
    u ⬝ᵥ f 0 = 0 ∧ u ⬝ᵥ g 0 = 0 ∧ f 0 ≠ 0 ∧ g 0 ∉ ℝ ∙ f 0 ∧
    (∀ᶠ t in 𝓝 (0 : ℝ), ∀ r s : ℝ, 0 < r → 0 < s →
      (r • f t + s • g t,crossProduct (q t) (r • f t + s • g t)) ∈ S) ∧
    0 < a ∧ 0 < b ∧ x = (a • f 0 + b • g 0,crossProduct (q 0) (a • f 0 + b • g 0))

theorem EdgeRay.symmetric {x : W} (h : EdgeRay S x) : SymmetricRay S x := by
  obtain ⟨q,f,g,u,v,w,a,b,dq,df,dg,hu,hf,hg,nf,ng,legal,ha,hb,rfl⟩ := h
  exact concave_edge_ray dq df dg hu hf hg nf ng legal ha hb

local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "e" => EuclideanSpace.equiv (Fin 3) ℝ

/-- The four distinguished rays can be carried by ordinary faces or by strict
mixtures along regular concave edges. Other contacts may be limits. -/
theorem seven_of_four_charts {K : Set E} (D : GraspAtlas K) (hc : IsCompact K)
    (noaxis : ¬ ∃ center axis : V, axis ≠ 0 ∧
      ∀ x t, (e).symm (rotationOrbit center axis x t) ∈ K ↔ (e).symm x ∈ K)
    (R : Set W) (sub : R ⊆ contactRays K (atlasFinger D))
    (dense : contactRays K (atlasFinger D) ⊆ closure R)
    (charts : ∀ x ∈ R, SurfaceRay R x ∨ EdgeRay R x)
    {c : E} (b : Fin 4 → E) (inj : Function.Injective b)
    (hi : ∀ i, IsolatedTouch K c (b i)) (same : ∀ i j, dist c (b i) = dist c (b j))
    (atBall : ∀ i, ballRay c (b i) ∈ R)
    (weak : ¬ ∃ d : E, ∀ i, ⟪d,b i - c⟫ < 0) :
    ∃ q n : Fin 7 → E, (∀ j, q j ∈ frontier K ∧ atlasFinger D (q j) (n j)) ∧
      IsFormClosure (fun j => spatialFinger 0 (e (q j)) (e (n j))) := by
  have rates (x) (hx : x ∈ R) : SymmetricRay R x :=
    (charts x hx).elim SurfaceRay.symmetric EdgeRay.symmetric
  apply seven_of_four_dense_rates D hc noaxis ⟨R,sub,dense,rates⟩ b inj hi same _ weak
  intro i
  obtain ⟨p,n,hn,eq,L,sym,move⟩ := rates _ (atBall i)
  refine ⟨p,n,hn,eq,L,sym,?_⟩
  intro v hv
  obtain ⟨a,f,ha,hf,da,df,near⟩ := move v hv
  exact ⟨a,f,ha,hf,da,df,near.mono fun _ h => sub h⟩

end LeanSolid.RigidBody.Grasping
