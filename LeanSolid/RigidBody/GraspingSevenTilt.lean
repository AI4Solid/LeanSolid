module

public import LeanSolid.RigidBody.GraspingMomentTilt
import Mathlib.Tactic.FinCases

/-! Seven actual contacts obtained by tilting the ball centers. -/
@[expose] public section
noncomputable section
namespace LeanSolid.RigidBody.Grasping

open LeanSolid.Math Filter Set Metric
open scoped Topology

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "e" => EuclideanSpace.equiv (Fin 3) ℝ
local notation "I" => Fin 3 ⊕ Unit

theorem tangent_basis (f : I → Vector 3) (hf : IsFormClosure f) :
    ∃ m : Fin 3 → Vector 3, (∀ i, f (.inl i) ⬝ᵥ m i = 0) ∧
      Function.Surjective (Fintype.linearCombination ℝ m) := by
  classical
  let L : Vector 3 →ₗ[ℝ] Vector 3 := Matrix.mulVecLin
    (Matrix.of (fun i : Fin 3 => f (.inl i)))
  have he (x : Vector 3) (i : Fin 3) : L x i = f (.inl i) ⬝ᵥ x := rfl
  have hin : Function.Injective L := by
    apply (injective_iff_map_eq_zero L).mpr
    intro x hx
    have hz (i : Fin 3) : f (.inl i) ⬝ᵥ x = 0 := congrFun hx i
    have hh (a : I → ℝ) :
        Fintype.linearCombination ℝ f a ⬝ᵥ x = a (.inr ()) * (f (.inr ()) ⬝ᵥ x) := by
      rw [Fintype.linearCombination_apply,sum_dotProduct,Fintype.sum_sum_type]
      simp [smul_dotProduct,hz]
    obtain ⟨hs,a,ha,ha'⟩ := (isFormClosure_iff f).mp hf
    have h0 := hh a
    rw [ha',zero_dotProduct] at h0
    have hz' := (mul_eq_zero.mp h0.symm).resolve_left (ha _).ne'
    obtain ⟨d,hd⟩ := hs x
    exact dotProduct_self_eq_zero.mp (by simpa [hd,hz'] using hh d)
  have hs := (LinearMap.injective_iff_surjective (f := L)).mp hin
  choose m hm using fun i : Fin 3 => hs (Pi.single (i+1) 1)
  refine ⟨m,fun i => ?_,?_⟩
  · rw [← he,hm]
    fin_cases i <;> simp
  intro y
  refine ⟨fun i => L y (i+1),hin ?_⟩
  rw [Fintype.linearCombination_apply,map_sum]
  simp_rw [map_smul,hm]
  ext i
  fin_cases i <;> simp [Fin.sum_univ_succ,Pi.single_apply,Fin.reduceFinMk]

variable {K : Set V} {A : V → V → Prop} {c : V}

/-- Lift any closing configuration with prescribed transverse moments
at isolated contacts and fixed radial rays to an actual closing grasp. -/
theorem realize_mixed_tilts {J : Type} [Fintype J] (hc : IsClosed K)
    (h : ∀ x ∈ frontier K, HasLocalContactModel K A x)
    (b : J → V) (m : J → Vector 3)
    (hb : ∀ j, IsolatedTouch K c (b j) ∨
      (m j = 0 ∧ b j ∈ frontier K ∧ ∃ a : ℝ, 0 < a ∧ A (b j) (a • (c - b j))))
    (hm : ∀ j, e (b j - c) ⬝ᵥ m j = 0)
    (hf : IsFormClosure (fun j => (e (c - b j),m j))) :
    ∃ p n : J → V, (∀ j, p j ∈ frontier K ∧ A (p j) (n j)) ∧
      IsFormClosure (fun j => spatialFinger (e c) (e (p j)) (e (n j))) := by
  have H (j) : ∃ q n : ℝ → V, ∃ M : ℝ → Vector 3,
      Tendsto q (𝓝 0) (𝓝 (b j)) ∧ Tendsto n (𝓝 0) (𝓝 (c - b j)) ∧
      Tendsto M (𝓝 0) (𝓝 (m j)) ∧
      (∀ t, torque (e c) (e (q t)) (e (n t)) = t • M t) ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), q t ∈ frontier K ∧
        ∃ a : ℝ, 0 < a ∧ A (q t) (a • n t) := by
    rcases hb j with hi|⟨hz,hp⟩
    · exact hi.moment hc h (m j) (hm j)
    refine ⟨fun _ => b j,fun _ => c-b j,fun _ => m j,tendsto_const_nhds,
      tendsto_const_nhds,tendsto_const_nhds,?_,Eventually.of_forall fun _ => hp⟩
    intro t
    change torque (e c) (e (b j)) (e (c - b j)) = t • m j
    rw [hz,smul_zero,torque,map_sub e,← neg_sub (e (b j)),map_neg,cross_self,neg_zero]
  choose q r M hq hr hM he ha using H
  have ht : Tendsto (fun t j => (e (r j t), M j t)) (𝓝 0)
      (𝓝 (fun j => (e (c - b j),m j))) :=
    tendsto_pi_nhds.mpr fun j => (((e).continuous.tendsto _).comp (hr j)).prodMk_nhds (hM j)
  have ho : ∀ᶠ t in 𝓝 (0 : ℝ), IsFormClosure (fun j => (e (r j t), M j t)) :=
    ht.eventually (isOpen_setOf_formClosure.mem_nhds hf)
  obtain ⟨t,⟨ht',hp⟩,hne⟩ := ((ho.and (eventually_all.mpr ha)).filter_mono
    (nhdsWithin_le_nhds (s := {0}ᶜ)) |>.and self_mem_nhdsWithin).exists
  have hactual : IsFormClosure (fun j => spatialFinger (e c) (e (q j t)) (e (r j t))) := by
    have hu := (formClosure_iff_scale_moments _ t (show t ≠ 0 from hne)).mpr ht'
    simpa only [spatialFinger,he] using hu
  choose a hpos ha' using fun j => (hp j).2
  refine ⟨fun j => q j t,fun j => a j • r j t,fun j => ⟨(hp j).1,ha' j⟩,?_⟩
  intro w
  obtain ⟨u,hu,heq⟩ := hactual w
  refine ⟨fun j => u j / a j,fun j => div_pos (hu j) (hpos j),?_⟩
  rw [Fintype.linearCombination_apply] at heq ⊢
  rw [← heq]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul,show spatialFinger (e c) (e (q j t)) (a j • e (r j t)) =
    a j • spatialFinger (e c) (e (q j t)) (e (r j t)) by
      simp [spatialFinger,torque,map_smul],smul_smul,div_mul_cancel₀ _ (hpos j).ne']

/-- Lift any closing configuration with prescribed transverse moments
at isolated contacts to an actual closing grasp. -/
theorem realize_tilts {J : Type} [Fintype J] (hc : IsClosed K)
    (h : ∀ x ∈ frontier K, HasLocalContactModel K A x)
    (b : J → V) (hb : ∀ j, IsolatedTouch K c (b j))
    (m : J → Vector 3) (hm : ∀ j, e (b j - c) ⬝ᵥ m j = 0)
    (hf : IsFormClosure (fun j => (e (c - b j),m j))) :
    ∃ p n : J → V, (∀ j, p j ∈ frontier K ∧ A (p j) (n j)) ∧
      IsFormClosure (fun j => spatialFinger (e c) (e (p j)) (e (n j))) := by
  exact realize_mixed_tilts hc h b m (fun j => Or.inl (hb j)) hm hf

/-- The tetrahedral case of Theorem 3. No assumption on the variation
of the normals, even at flat or higher-order sphere contacts. -/
theorem seven_of_isolated_tetrahedron (D : GraspAtlas K) (hc : IsClosed K)
    (b : I → V) (hb : ∀ i, IsolatedTouch K c (b i))
    (hf : IsFormClosure (fun i => e (c - b i))) :
    ∃ p n : PairedContactIndex → V, (∀ j, p j ∈ frontier K ∧ atlasFinger D (p j) (n j)) ∧
      IsFormClosure (fun j => spatialFinger (e c) (e (p j)) (e (n j))) := by
  obtain ⟨m,hm,hs⟩ := tangent_basis _ hf
  let k : PairedContactIndex → I := Sum.elim Sum.inl id
  let M : PairedContactIndex → Vector 3 := Sum.elim m (Sum.elim (fun i => -m i) (fun _ => 0))
  have hz (i : Fin 3) : e (b (.inl i) - c) ⬝ᵥ m i = 0 := by
    rw [← neg_sub c,map_neg,neg_dotProduct,hm,neg_zero]
  refine realize_tilts hc (fun x hx => (atlas_incident D x hx).piece.contact)
    (b ∘ k) (fun j => hb (k j)) M ?_ ?_
  · rintro (i|i|i)
    · exact hz i
    · exact (dotProduct_neg _ _).trans ((congrArg Neg.neg (hz i)).trans neg_zero)
    · exact dotProduct_zero _
  · convert pairedContactWrench_formClosure _ _ hf hs using 1
    funext j
    rcases j with i | i | i <;> rfl


end LeanSolid.RigidBody.Grasping
