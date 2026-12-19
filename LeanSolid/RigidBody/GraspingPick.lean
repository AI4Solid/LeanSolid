module

public import LeanSolid.RigidBody.GraspingSphereSeven
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Tactic.FinCases

/-! Four moving contacts and three stationary contacts. The stationary
forces need not come from isolated contacts of the sphere. -/
@[expose] public section
noncomputable section
namespace LeanSolid.RigidBody.Grasping

open LeanSolid.Math Filter Set Metric Module Submodule
open scoped Topology

local notation "F" => Vector 3

/-- Choose a point inside an open force cone avoiding all lower-rank
cones of a finite positive spanning family. -/
theorem opposite_three {ι : Type*} {g : ι → F} (hg : IsPositiveSpanning g)
    (f : Fin 3 → F) (hf : Function.Surjective (Fintype.linearCombination ℝ f)) :
    ∃ (j : Fin 3 → ι) (a b : Fin 3 → ℝ), (∀ i, 0 < a i) ∧ (∀ i, 0 < b i) ∧
      Function.Surjective (Fintype.linearCombination ℝ (g ∘ j)) ∧
      Fintype.linearCombination ℝ (g ∘ j) b = - Fintype.linearCombination ℝ f a := by
  classical
  obtain ⟨s,hs⟩ := exists_finite_formClosure g hg
  let w := fun i : s => g i
  let I := {t : Finset s // wrenchFlat w t ≠ ⊤}
  let U := fun t : I => (wrenchFlat w t.val : Set F)ᶜ
  have ho (t : I) : IsOpen (U t) := (wrenchFlat w t.val).isClosed_of_finiteDimensional.isOpen_compl
  have hd (t : I) : Dense (U t) := by
    rw [← interior_eq_empty_iff_dense_compl]
    exact Set.not_nonempty_iff_eq_empty.mp fun h => t.property
      ((wrenchFlat w t.val).eq_top_of_nonempty_interior' h)
  let L := (Fintype.linearCombination ℝ f).toContinuousLinearMap
  have ht := L.isOpenMap hf
  let A := {a : F | ∀ i, 0 < a i}
  have ha : IsOpen A := by
    unfold A
    rw [ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)
  obtain ⟨x,hx,⟨a,hpos,rfl⟩⟩ := (dense_iInter_of_isOpen ho hd).inter_nhds_nonempty
    ((ht _ ha).mem_nhds (mem_image_of_mem L (show (fun _ => 1) ∈ A from fun _ => one_pos)))
  obtain ⟨c,hc,he⟩ := hs (L a)
  rw [Fintype.linearCombination_apply] at he
  obtain ⟨t,_,hl,b,hb,he'⟩ := exists_independent_positive_combination w _ _ c
    (fun i _ => (hc i).le) he
  have htop : wrenchFlat w t = ⊤ := by
    by_contra hn
    apply mem_iInter.mp hx ⟨t,hn⟩
    change L a ∈ wrenchFlat w t
    apply neg_mem_iff.mp
    rw [← he']
    exact Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (in_wrenchFlat w hi)
  have hr := wrenchFlat_rank hl
  rw [htop,finrank_top,show finrank ℝ F = 3 by simp [LeanSolid.Math.Vector]] at hr
  let r := (Fintype.equivFinOfCardEq (show Fintype.card t = 3 by simpa using hr.symm)).symm
  refine ⟨fun i => (r i).val.val,fun i => a i,fun i => b (r i).val,hpos,
    fun i => hb _ (r i).property,?_,?_⟩
  · rw [← LinearMap.range_eq_top,Fintype.range_linearCombination]
    rw [wrenchFlat_range] at htop
    apply top_unique
    rw [← htop]
    apply span_mono
    rintro _ ⟨i,rfl⟩
    exact ⟨r.symm i,by simp [w]⟩
  · rw [Fintype.linearCombination_apply]
    rw [← Finset.sum_coe_sort t (fun i => b i • w i)] at he'
    exact (r.sum_comp (fun i => b i.val • w i.val)).trans he'

def splitIndex : Fin 4 → Fin 3 := ![0,1,2,0]

/-- The moving fingers carry a tetrahedral set of moments, with
the first force used twice. -/
theorem four_transverse (f : Fin 3 → F) (hf : Function.Surjective (Fintype.linearCombination ℝ f)) :
    ∃ M : Fin 4 → F, (∀ j, f (splitIndex j) ⬝ᵥ M j = 0) ∧
      (∑ j, M j = 0) ∧ Function.Surjective (Fintype.linearCombination ℝ M) := by
  let L : F →ₗ[ℝ] F := Matrix.mulVecLin (Matrix.of f)
  have hin : Function.Injective L := by
    apply (injective_iff_map_eq_zero L).mpr
    intro x hx
    have hz (i : Fin 3) : f i ⬝ᵥ x = 0 := congrFun hx i
    obtain ⟨a,ha⟩ := hf x
    have hh : Fintype.linearCombination ℝ f a ⬝ᵥ x = 0 := by
      rw [Fintype.linearCombination_apply,sum_dotProduct]
      simp [smul_dotProduct,hz]
    rw [ha] at hh
    exact dotProduct_self_eq_zero.mp hh
  let m : Fin 4 → F := ![![0,1,0],![1,0,1],![-1,0,0],![0,-1,-1]]
  choose M hM using fun j => (LinearMap.injective_iff_surjective.mp hin) (m j)
  refine ⟨M,?_,?_,?_⟩
  · intro j
    change L (M j) (splitIndex j) = 0
    rw [hM]
    fin_cases j <;> simp [m,splitIndex]
  · apply hin
    rw [map_sum,map_zero]
    simp_rw [hM]
    funext i
    fin_cases i <;> norm_num [m,Fin.sum_univ_succ]
  · intro y
    refine ⟨![L y 1,L y 2,L y 2 - L y 0,0],hin ?_⟩
    rw [Fintype.linearCombination_apply,map_sum]
    simp_rw [map_smul,hM]
    funext i
    fin_cases i <;> simp [m,Fin.sum_univ_succ]

/-- A stationary force basis solves the residual force equation once
the moving block has supplied the desired moment. -/
theorem mixed_closure (u : Fin 4 → F) (m : Fin 4 → F) (g : Fin 3 → F)
    (a : Fin 4 → ℝ) (b : Fin 3 → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (hg : Function.Surjective (Fintype.linearCombination ℝ g))
    (hm : Function.Surjective (Fintype.linearCombination ℝ m))
    (he : Fintype.linearCombination ℝ g b = - Fintype.linearCombination ℝ u a)
    (hz : Fintype.linearCombination ℝ m a = 0) :
    IsFormClosure (Sum.elim (fun i => (u i,m i)) (fun i => (g i,0))) := by
  let W : Fin 4 ⊕ Fin 3 → SpatialWrench := Sum.elim (fun i => (u i,m i)) (fun i => (g i,0))
  have hh (x : Fin 4 → ℝ) (y : Fin 3 → ℝ) :
      Fintype.linearCombination ℝ W (Sum.elim x y) =
        (Fintype.linearCombination ℝ u x + Fintype.linearCombination ℝ g y,
          Fintype.linearCombination ℝ m x) := by
    apply Prod.ext <;> simp [Fintype.linearCombination_apply,Fintype.sum_sum_type,W,
      Prod.fst_sum,Prod.snd_sum]
  apply (isFormClosure_iff W).mpr
  constructor
  · rintro ⟨v,z⟩
    obtain ⟨x,hx⟩ := hm z
    obtain ⟨y,hy⟩ := hg (v - Fintype.linearCombination ℝ u x)
    exact ⟨Sum.elim x y,by rw [hh,hx,hy,add_sub_cancel]⟩
  · refine ⟨Sum.elim a b,?_,by rw [hh,hz,he,add_neg_cancel]; rfl⟩
    rintro (i|i)
    · exact ha i
    · exact hb i

theorem moving_four_fixed_three {ι : Type*} {g : ι → F} (hg : IsPositiveSpanning g)
    (f : Fin 3 → F) (hf : Function.Surjective (Fintype.linearCombination ℝ f)) :
    ∃ (j : Fin 3 → ι) (m : Fin 4 → F), (∀ i, f (splitIndex i) ⬝ᵥ m i = 0) ∧
      IsFormClosure (Sum.elim (fun i => (f (splitIndex i),m i)) (fun i => (g (j i),0))) := by
  obtain ⟨j,a,b,ha,hb,hj,he⟩ := opposite_three hg f hf
  obtain ⟨M,hm,hz,hm'⟩ := four_transverse f hf
  let d := ![a 0/2,a 1,a 2,a 0/2]
  have hd (i) : 0 < d i := by
    fin_cases i <;> simp [d,ha]
  let m := fun i => (d i)⁻¹ • M i
  refine ⟨j,m,fun i => by simp [m,dotProduct_smul,hm],?_⟩
  apply mixed_closure (f ∘ splitIndex) m (g ∘ j) d b hd hb hj
  · intro x
    obtain ⟨r,hr⟩ := hm' x
    refine ⟨fun i => r i * d i,?_⟩
    rw [Fintype.linearCombination_apply] at hr ⊢
    rw [← hr]
    apply Finset.sum_congr rfl
    intro i _
    rw [show m i = (d i)⁻¹ • M i from rfl,smul_smul,mul_assoc,mul_inv_cancel₀ (hd i).ne',mul_one]
  · rw [he]
    congr 1
    simp [Fintype.linearCombination_apply,Fin.sum_univ_succ,splitIndex,d]
    module
  · rw [Fintype.linearCombination_apply,← hz]
    exact Finset.sum_congr rfl fun i _ => smul_inv_smul₀ (hd i).ne' _

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "e" => EuclideanSpace.equiv (Fin 3) ℝ

/-- Only three linearly independent initial forces need isolated contacts.
All the compensating radial contacts may belong to curves or areas. -/
theorem mixed_sphere_seven {K : Set V} {c : V} {r : ℝ}
    (D : GraspAtlas K) (hc : IsClosed K) (hr : 0 < r) (hs : closedBall c r ⊆ K)
    (hp : IsPositiveSpanning (fun q : BallBoundaryContact K c r => e (c-q.val)))
    (b : Fin 3 → V) (hb : ∀ i, IsolatedTouch K c (b i))
    (hf : Function.Surjective (Fintype.linearCombination ℝ (fun i => e (c-b i)))) :
    ∃ p n : Fin 4 ⊕ Fin 3 → V, (∀ i, p i ∈ frontier K ∧ atlasFinger D (p i) (n i)) ∧
      IsFormClosure (fun i => spatialFinger (e c) (e (p i)) (e (n i))) := by
  obtain ⟨j,m,hm,hg⟩ := moving_four_fixed_three hp _ hf
  let B := Sum.elim (b ∘ splitIndex) (fun i => (j i).val)
  let M := Sum.elim m (fun _ : Fin 3 => (0 : F))
  have h (x) (hx : x ∈ frontier K) := (atlas_incident D x hx).piece.contact
  apply realize_mixed_tilts hc h B M
  · rintro (i|i)
    · exact Or.inl (hb _)
    · have hd : ‖c - (j i).val‖ = r := by rw [← dist_eq_norm]; exact (j i).property.2
      exact Or.inr ⟨rfl,(j i).property.1,exists_admissible_radial_ray_of_ball_local_models
        K (atlasFinger D) c _ r hr hd hs (h _ (j i).property.1)⟩
  · rintro (i|i)
    · change e (b (splitIndex i)-c) ⬝ᵥ m i = 0
      rw [← neg_sub c,map_neg,neg_dotProduct,hm,neg_zero]
    · exact dotProduct_zero _
  · convert hg using 1
    funext k
    rcases k with i|i <;> rfl

end LeanSolid.RigidBody.Grasping
