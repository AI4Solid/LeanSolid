module

public import LeanSolid.RigidBody.GraspingDouble

/-! The smallest linear space containing the germ of a contact set. -/
@[expose] public section
noncomputable section
namespace LeanSolid.RigidBody.Grasping

open Filter Set Module Submodule
open scoped Topology

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [FiniteDimensional ℝ W] (S : Set W) (x : W)

def contactGerm : Submodule ℝ W :=
  sInf {P : Submodule ℝ W | ∀ᶠ y in 𝓝 x, y ∈ S → y ∈ P}

omit [FiniteDimensional ℝ W] in
theorem contactGerm_le {P : Submodule ℝ W}
    (h : ∀ᶠ y in 𝓝 x, y ∈ S → y ∈ P) : contactGerm S x ≤ P :=
  sInf_le (show P ∈ {Q : Submodule ℝ W | ∀ᶠ y in 𝓝 x, y ∈ S → y ∈ Q} from h)

theorem eventually_contactGerm : ∀ᶠ y in 𝓝 x, y ∈ S → y ∈ contactGerm S x := by
  classical
  let A := {P : Submodule ℝ W | ∀ᶠ y in 𝓝 x, y ∈ S → y ∈ P}
  have ha : ∃ n : ℕ, ∃ P ∈ A, finrank ℝ P = n :=
    ⟨_,⊤,Eventually.of_forall (fun _ _ => trivial),rfl⟩
  obtain ⟨P,hp,he⟩ := Nat.find_spec ha
  have hl : P ≤ contactGerm S x := by
    apply le_sInf
    intro Q hq
    have hi : P ⊓ Q ∈ A := by
      change ∀ᶠ y in 𝓝 x, y ∈ S → y ∈ P ⊓ Q
      filter_upwards [show ∀ᶠ y in 𝓝 x, y ∈ S → y ∈ P from hp,
        show ∀ᶠ y in 𝓝 x, y ∈ S → y ∈ Q from hq] with y hy hz hs
      exact ⟨hy hs,hz hs⟩
    have hh : P ⊓ Q = P := Submodule.eq_of_le_of_finrank_le inf_le_left
      (he ▸ Nat.find_min' ha ⟨_,hi,rfl⟩)
    exact hh ▸ (inf_le_right : P ⊓ Q ≤ Q)
  exact Eventually.mono hp fun _ h hs => hl (h hs)

theorem mem_contactGerm (hx : x ∈ S) : x ∈ contactGerm S x :=
  (eventually_contactGerm S x).self_of_nhds hx

theorem eventually_contactGerm_le :
    ∀ᶠ y in 𝓝 x, contactGerm S y ≤ contactGerm S x :=
  (eventually_eventually_nhds.mpr (eventually_contactGerm S x)).mono
    fun y h => contactGerm_le S y h

/-- If the germ lies in two closed flats and escapes the first one, the
second contains the entire germ of some nearby contact. -/
theorem contactGerm_split {P Q : Submodule ℝ W}
    (h : ∀ y ∈ S, y ∈ contactGerm S x → y ∈ P ∨ y ∈ Q)
    (hp : ¬ contactGerm S x ≤ P) :
    ∃ y ∈ S, y ∉ P ∧ contactGerm S y ≤ Q ∧ contactGerm S y ≤ contactGerm S x := by
  by_contra hn
  apply hp
  apply contactGerm_le
  filter_upwards [eventually_contactGerm_le S x] with y hy hs
  by_contra he
  apply hn
  refine ⟨y,hs,he,contactGerm_le S y ?_,hy⟩
  filter_upwards [eventually_contactGerm S y,
    P.isClosed_of_finiteDimensional.isOpen_compl.mem_nhds he] with z hz hz' hzs
  exact (h z hzs (hy (hz hzs))).resolve_left hz'

theorem null_germ_split (B : W →ₗ[ℝ] W →ₗ[ℝ] ℝ)
    (hs : ∀ a b, B a b = B b a) (hn : ∀ y ∈ S, B y y = 0)
    {P : Submodule ℝ W} (hp : P < contactGerm S x)
    (hr : finrank ℝ (contactGerm S x) = finrank ℝ P + 1)
    (hi : ∀ y ∈ P, B y y = 0) :
    ∃ u ∈ S, u ∉ P ∧ u ∈ contactGerm S x ∧
      ∃ y ∈ S, y ∉ P ∧ contactGerm S y ≤ LinearMap.ker (B u) ∧
        contactGerm S y ≤ contactGerm S x := by
  classical
  have hu : ∃ u ∈ S, u ∉ P ∧ u ∈ contactGerm S x := by
    by_contra hh
    apply hp.not_ge
    apply contactGerm_le
    filter_upwards [eventually_contactGerm S x] with u h hu'
    exact by_contra fun he => hh ⟨u,hu',he,h hu'⟩
  obtain ⟨u,hu,he,hm⟩ := hu
  have eq : P ⊔ ℝ ∙ u = contactGerm S x := by
    apply Submodule.eq_of_le_of_finrank_le (sup_le hp.le (span_le.mpr (by simpa using hm)))
    rw [hr]
    exact Submodule.finrank_lt_finrank_of_lt (lt_of_le_not_ge le_sup_left
      (fun hh => he (hh (mem_sup_right (mem_span_singleton_self u)))))
  refine ⟨u,hu,he,hm,contactGerm_split S x ?_ hp.not_ge⟩
  intro y hy hym
  rw [← eq] at hym
  obtain ⟨v,hv,w,hw,rfl⟩ := Submodule.mem_sup.mp hym
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hw
  by_cases hc : c = 0
  · left
    simpa [hc] using hv
  right
  have hz := hn _ hy
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul, hi v hv, hn u hu, hs v u] at hz
  have hvu : B u v = 0 := (mul_eq_zero.mp (show c * B u v = 0 by linarith)).resolve_left hc
  simp [LinearMap.mem_ker,hvu,hn u hu]

/-- Only the minimal-dimensional contacts need to be classified. -/
theorem localSpans_of_null (B : W →ₗ[ℝ] W →ₗ[ℝ] ℝ)
    (hs : ∀ a b, B a b = B b a) (hn : ∀ y ∈ S, B y y = 0)
    (hr : ∀ y ∈ S, 3 ≤ finrank ℝ (contactGerm S y))
    (hi : ∀ y ∈ S, finrank ℝ (contactGerm S y) = 3 →
      ∀ v ∈ contactGerm S y, B v v = 0)
    (hm : ∀ y ∈ S, finrank ℝ (contactGerm S y) = 3 →
      ∀ u, (∀ v ∈ contactGerm S y, B u v = 0) → u ∈ contactGerm S y)
    (hj : ∀ y ∈ S, ∀ z ∈ S, finrank ℝ (contactGerm S y) = 3 →
      finrank ℝ (contactGerm S z) = 3 → contactGerm S y ≠ contactGerm S z →
      finrank ℝ (contactGerm S y ⊔ contactGerm S z : Submodule ℝ W) = 5) :
    LocalSpans S (contactGerm S) := by
  have gap : ∀ y ∈ S, ∀ z ∈ S, finrank ℝ (contactGerm S y) = 3 →
      finrank ℝ (contactGerm S z) = 4 → ¬ contactGerm S y ≤ contactGerm S z := by
    intro y hy z hz ry rz hl
    have lt : contactGerm S y < contactGerm S z :=
      lt_of_le_of_ne hl (by intro he; rw [he,rz] at ry; contradiction)
    obtain ⟨u,_,hu,_,a,ha,hna,hk,hl'⟩ :=
      null_germ_split S z B hs hn lt (by omega) (hi y hy ry)
    have hlt : contactGerm S a < contactGerm S z := by
      apply lt_of_le_not_ge hl'
      intro he
      exact hu (hm y hy ry u fun v hv => hk (he (hl hv)))
    have ra := hr a ha
    have rb := Submodule.finrank_lt_finrank_of_lt hlt
    have nd : contactGerm S y ≠ contactGerm S a := by
      intro he
      rw [he] at hna
      exact hna (mem_contactGerm S a ha)
    have hj' := hj y hy a ha ry (by omega) nd
    have hh := Submodule.finrank_mono (sup_le hl hl')
    omega
  refine ⟨hr,?_,?_,mem_contactGerm S,fun y _ _ => contactGerm_le S y⟩
  · intro y hy z hz ne
    have ry := hr y hy
    have rz := hr z hz
    let T := (contactGerm S y ⊔ contactGerm S z : Submodule ℝ W)
    have ly : contactGerm S y ≤ T := le_sup_left
    have lz : contactGerm S z ≤ T := le_sup_right
    change 5 ≤ finrank ℝ T
    by_contra! he
    by_cases ey : finrank ℝ (contactGerm S y) = 3
    · by_cases ez : finrank ℝ (contactGerm S z) = 3
      · exact he.not_ge (hj y hy z hz ey ez ne).ge
      have eq := Submodule.eq_of_le_of_finrank_le lz (by omega)
      exact gap y hy z hz ey (by have := congrArg (fun P : Submodule ℝ W => finrank ℝ P) eq; omega) (eq.symm ▸ ly)
    have eq := Submodule.eq_of_le_of_finrank_le ly (by omega)
    by_cases ez : finrank ℝ (contactGerm S z) = 3
    · exact gap z hz y hy ez (by have := congrArg (fun P : Submodule ℝ W => finrank ℝ P) eq; omega) (eq.symm ▸ lz)
    exact ne (eq.trans (Submodule.eq_of_le_of_finrank_le lz (by omega)).symm)
  · intro y hy z hz ry rz
    by_cases he : contactGerm S y = contactGerm S z
    · rw [he,sup_idem,rz]; decide
    exact (hj y hy z hz ry rz he).le

end LeanSolid.RigidBody.Grasping
