module

public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! Bounded approximation in a weaker norm for linear trial spaces. -/
public section
open Set
open scoped RealInnerProductSpace
namespace LeanSolid.Math

/-- A uniformly bounded family in a linear trial space need only approximate
the image under a continuous injection. The conclusion is strong closure
of the space, not strong convergence of the particular family. -/
theorem mem_closure_of_bounded_image {H V : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (J : H →L[ℝ] V) (hj : Function.Injective J) (S : Submodule ℝ H) (u : H)
    (R : ℝ) (ha : J u ∈ closure (J '' {w : H | w ∈ S ∧ ‖w‖ ≤ R})) :
    u ∈ S.topologicalClosure := by
  rw [← Submodule.orthogonal_orthogonal_eq_closure]
  intro z hz
  have hk : J.ker = ⊥ := LinearMap.ker_eq_bot.mpr hj
  have hd : z ∈ (ContinuousLinearMap.adjoint J).range.topologicalClosure := by
    rw [← J.orthogonal_ker, hk]
    simp
  have main : ∀ y : V, |⟪y, J u⟫| ≤ ‖ContinuousLinearMap.adjoint J y - z‖ * R := by
    intro y
    have hcl : IsClosed {v : V | |⟪y, v⟫| ≤ ‖ContinuousLinearMap.adjoint J y - z‖ * R} :=
      isClosed_le (continuous_const.inner continuous_id).abs continuous_const
    refine closure_minimal ?_ hcl ha
    rintro _ ⟨w,⟨hw,hr⟩,rfl⟩
    have hzw : ⟪z,w⟫ = 0 := (S.mem_orthogonal' z).mp hz w hw
    have h := (abs_real_inner_le_norm (ContinuousLinearMap.adjoint J y - z) w).trans
      (mul_le_mul_of_nonneg_left hr (norm_nonneg _))
    change |⟪y,J w⟫| ≤ _
    simpa only [inner_sub_left, hzw, sub_zero, J.adjoint_inner_left] using h
  have hcl : IsClosed {v : H | |⟪v,u⟫| ≤ ‖v - z‖ * R} :=
    isClosed_le (continuous_id.inner continuous_const).abs
      ((continuous_id.sub continuous_const).norm.mul continuous_const)
  have hz' : |⟪z,u⟫| ≤ ‖z - z‖ * R := by
    refine closure_minimal (s := ((ContinuousLinearMap.adjoint J).range : Set H)) ?_ hcl hd
    rintro _ ⟨y,rfl⟩
    change |⟪ContinuousLinearMap.adjoint J y,u⟫| ≤ ‖ContinuousLinearMap.adjoint J y - z‖ * R
    rw [J.adjoint_inner_left]
    exact main y
  simpa using hz'

/-- Outer accuracy fixes the amplitude. The energy bound for the supported
field may depend on this choice, but not on the inner accuracy. -/
theorem mem_closure_of_paired_image {H V : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (J : H →L[ℝ] V) (hj : Function.Injective J) (S : Submodule ℝ H) (u : H)
    (R : ℝ) (ha : ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ δ : ℝ, 0 < δ →
      ∃ a b : H, b ∈ S ∧ ‖a‖ ≤ R ∧ ‖b‖ ≤ B ∧
        dist (J u) (J a) < ε ∧ dist (J a) (J b) < δ) :
    u ∈ S.topologicalClosure := by
  rw [← Submodule.orthogonal_orthogonal_eq_closure]
  intro z hz
  have hk : J.ker = ⊥ := LinearMap.ker_eq_bot.mpr hj
  let A := ContinuousLinearMap.adjoint J
  have hd : z ∈ A.range.topologicalClosure := by
    unfold A
    rw [← J.orthogonal_ker, hk]
    simp
  have limit (f : ℝ → ℝ) (hf : Continuous f) (c : ℝ)
      (h : ∀ d : ℝ, 0 < d → c ≤ f d) : c ≤ f 0 :=
    closure_minimal (s := Ioi (0 : ℝ)) (t := {d | c ≤ f d})
      (fun d hd' => h d hd') (isClosed_le continuous_const hf) (by simp)
  have extend (f : H → ℝ) (hf : Continuous f) (c : ℝ)
      (h : ∀ y, c ≤ f (A y)) : c ≤ f z := by
    refine closure_minimal (s := (A.range : Set H)) (t := {w | c ≤ f w})
      ?_ (isClosed_le continuous_const hf) hd
    rintro _ ⟨y,rfl⟩
    exact h y
  have main (y : V) (ε : ℝ) (he : 0 < ε) :
      |⟪y,J u⟫| ≤ ‖y‖ * ε + ‖A y - z‖ * R := by
    obtain ⟨B,hB⟩ := ha ε he
    have aux (v : V) (δ : ℝ) (hd' : 0 < δ) :
        |⟪y,J u⟫| ≤ ‖y‖ * ε + ‖A y - z‖ * R + ‖z - A v‖ * (R+B) + ‖v‖ * δ := by
      obtain ⟨a,b,hb,hr,hb',h₁,h₂⟩ := hB δ hd'
      rw [dist_eq_norm] at h₁ h₂
      have est (p q : V) (r : ℝ) (h : ‖q‖ < r) :=
        (abs_real_inner_le_norm p q).trans (mul_le_mul_of_nonneg_left h.le (norm_nonneg _))
      have h := add_le_add (add_le_add (add_le_add (est y _ _ h₁)
        ((abs_real_inner_le_norm (A y - z) a).trans
          (mul_le_mul_of_nonneg_left hr (norm_nonneg _))))
        ((abs_real_inner_le_norm (z - A v) (a-b)).trans
          (mul_le_mul_of_nonneg_left ((norm_sub_le a b).trans (add_le_add hr hb'))
            (norm_nonneg _)))) (est v _ _ h₂)
      refine le_trans ?_ h
      have hzb := (S.mem_orthogonal' z).mp hz b hb
      have eq : ⟪y,J u⟫ = ⟪y,J u - J a⟫ + ⟪A y - z,a⟫ +
          ⟪z - A v,a-b⟫ + ⟪v,J a - J b⟫ := by
        simp only [A, inner_sub_right, inner_sub_left, J.adjoint_inner_left, hzb]
        abel
      rw [eq]
      exact (abs_add_le _ _).trans (add_le_add_left
        ((abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)) _)
    have h := extend (fun w => ‖y‖ * ε + ‖A y - z‖ * R + ‖z - w‖ * (R+B))
      (by fun_prop) |⟪y,J u⟫| (fun v => by
        simpa using limit (fun d => ‖y‖ * ε + ‖A y - z‖ * R +
          ‖z - A v‖ * (R+B) + ‖v‖ * d) (by fun_prop) _ (aux v))
    simpa using h
  have hc : IsClosed {w : H | |⟪w,u⟫| ≤ ‖w - z‖ * R} :=
    isClosed_le (continuous_id.inner continuous_const).abs (by fun_prop)
  have h : z ∈ {w : H | |⟪w,u⟫| ≤ ‖w - z‖ * R} := by
    refine closure_minimal (s := (A.range : Set H)) ?_ hc hd
    rintro _ ⟨y,rfl⟩
    change |⟪A y,u⟫| ≤ ‖A y - z‖ * R
    simpa only [mul_zero, zero_add, A, J.adjoint_inner_left] using
      limit (fun e => ‖y‖ * e + ‖A y - z‖ * R) (by fun_prop) _ (main y)
  simpa using h

end LeanSolid.Math
