module

public import LeanSolid.RigidBody.GraspingMomentTilt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Tilting at a curve contact. A radial bias keeps minimizers off the
rim of a small cap. Its effect on the moment can be made arbitrarily small. -/
@[expose] public section
noncomputable section
namespace LeanSolid.RigidBody.Grasping

open LeanSolid.Math Filter Set Metric
open scoped RealInnerProductSpace Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {K : Set E} {A : E → E → Prop} {b c p : E}

omit [FiniteDimensional ℝ E] in
theorem tilt_score (v : E) {t : ℝ} (ht : 0 < t) (hp : dist c b ≤ dist c p)
    (hm : dist (c + t • v) p ≤ dist (c + t • v) b) : 0 ≤ ⟪v,p-b⟫ := by
  have he (x : E) : dist (c + t • v) x ^ 2 =
      dist c x ^ 2 + 2*t*⟪v,c-x⟫ + ‖t • v‖^2 := by
    rw [dist_eq_norm,add_sub_right_comm,norm_add_sq_real,real_inner_smul_right,
      real_inner_comm v,dist_eq_norm]
    ring
  have hh := pow_le_pow_left₀ dist_nonneg hm 2
  rw [he,he,inner_sub_right,inner_sub_right] at hh
  rw [inner_sub_right]
  apply nonneg_of_mul_nonneg_left _ ht
  nlinarith [pow_le_pow_left₀ dist_nonneg hp 2]

omit [FiniteDimensional ℝ E] in
theorem sphere_chord {x : E} (h : dist c x = dist c b) :
    2 * ⟪b-c,x-b⟫ = -dist x b ^ 2 := by
  have he : ‖(b-c)+(x-b)‖^2 = ‖b-c‖^2 := by
    rw [show b-c+(x-b) = x-c by abel,← dist_eq_norm,← dist_eq_norm,
      dist_comm x,dist_comm b,h]
  rw [norm_add_sq_real] at he
  rw [dist_eq_norm]
  linarith

theorem tilt_inside (hb : b ∈ frontier K)
    (hs : closedBall c (dist c b) ⊆ K) {δ : ℝ} (hd : 0 < δ) (w : E)
    (hr : ∀ x ∈ frontier K, dist x b = δ → dist c x = dist c b → ⟪w,x-b⟫ < 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ p ∈ ball b δ, p ∈ exteriorCap K b δ ∧
      ∀ x ∈ exteriorCap K b δ, dist (c+t • w) p ≤ dist (c+t • w) x := by
  let S := exteriorCap K b δ
  have hk : IsCompact S := (isCompact_closedBall b δ).inter_right isOpen_interior.isClosed_compl
  let T := S ∩ (ball b δ)ᶜ ∩ {x | 0 ≤ ⟪w,x-b⟫}
  have hT : IsCompact T := (hk.inter_right isOpen_ball.isClosed_compl).inter_right
    (isClosed_le continuous_const (continuous_const.inner (continuous_id.sub continuous_const)))
  have hu (x) (hx : x ∈ S) : dist c b ≤ dist c x := by
    by_contra! he
    exact hx.2 (interior_maximal (ball_subset_closedBall.trans hs)
      isOpen_ball (mem_ball'.mpr he))
  have hgap : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x ∈ T, dist (c+t • w) b < dist (c+t • w) x := by
    by_cases hne : T.Nonempty
    · obtain ⟨x,hx,hm⟩ := hT.exists_isMinOn hne (f := dist c)
        (continuous_const.dist continuous_id).continuousOn
      have hl : dist c b < dist c x := by
        apply lt_of_le_of_ne (hu x hx.1.1)
        intro he
        have hf : x ∈ frontier K := ⟨subset_closure (hs (mem_closedBall'.mpr he.ge)),hx.1.1.2⟩
        exact (hr x hf (le_antisymm hx.1.1.1 (not_lt.mp hx.1.2)) he.symm).not_ge hx.2
      have ht : Tendsto (fun t : ℝ => c+t • w) (𝓝 0) (𝓝 c) :=
        (show Continuous (fun t : ℝ => c+t • w) by fun_prop).tendsto' _ _ (by simp)
      filter_upwards [Metric.tendsto_nhds.mp ht ((dist c x - dist c b)/2)
        (by linarith)] with t ht'
      intro y hy
      have hh : dist c x ≤ dist c y := hm hy
      linarith [dist_triangle (c+t • w) c b,dist_triangle c (c+t • w) y,dist_comm c (c+t • w)]
    · exact Eventually.of_forall fun _ x hx => (hne ⟨x,hx⟩).elim
  have hm : b ∈ S := ⟨mem_closedBall_self hd.le,hb.2⟩
  filter_upwards [hgap.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht ht'
  obtain ⟨p,hp,hmin⟩ := hk.exists_isMinOn ⟨b,hm⟩ (f := dist (c+t • w))
    (continuous_const.dist continuous_id).continuousOn
  refine ⟨p,?_,hp,fun _ h => hmin h⟩
  by_contra hn
  exact (ht p ⟨⟨hp,hn⟩,tilt_score w ht' (hu p hp) (hmin hm)⟩).not_ge (hmin hm)

/-- Secant formulation of tangency of the sphere-contact locus.
All transverse projections of the chords are little-o of chord length.
This refers to the entire local locus, excluding a crossing of branches. -/
def ContactTangent (K : Set E) (c b d : E) : Prop :=
  ∀ v : E, ⟪v,d⟫ = 0 → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ x in 𝓝 b, x ∈ frontier K → dist c x = dist c b → ⟪v,x-b⟫ ≤ ε * dist x b

theorem ContactTangent.approx {d : E} (ht : ContactTangent K c b d)
    (hc : IsClosed K) (hb : b ∈ frontier K) (hr : 0 < dist c b)
    (hs : closedBall c (dist c b) ⊆ K)
    (h : ∀ x ∈ frontier K, HasLocalContactModel K A x)
    (v : E) (hv : ⟪v,d⟫ = 0) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ p n u : E, dist p b < ε ∧ dist n (c-b) < ε ∧
      dist u v < ε ∧ p ∈ frontier K ∧ (∃ a : ℝ, 0 < a ∧ A p (a • n)) ∧
      ∃ k : ℝ, n = k • (p-c) + t • u := by
  obtain ⟨r,hr',hδ⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (ht v hv (ε/8) (by positivity))
  let δ := min r (ε/2)
  have hd : 0 < δ := lt_min hr' (half_pos he)
  let bias := ε / (2*δ)
  let w := v + bias • (b-c)
  have hrim (x) (hx : x ∈ frontier K) (heq : dist x b = δ)
      (hx' : dist c x = dist c b) : ⟪w,x-b⟫ < 0 := by
    have hh : ⟪v,x-b⟫ ≤ ε/8 * dist x b :=
      hδ (mem_closedBall.mpr (heq.le.trans (min_le_left _ _))) hx hx'
    have hch := sphere_chord hx'
    rw [heq] at hh hch
    have hch' : ⟪b-c,x-b⟫ = -(δ^2)/2 := by linarith
    unfold w
    rw [inner_add_left,real_inner_smul_left,hch']
    have hmul : bias * (-(δ^2)/2) = -(ε*δ)/4 := by unfold bias; field_simp; ring
    rw [hmul]
    nlinarith
  have hz : Tendsto (fun t : ℝ => c+t • w) (𝓝 0) (𝓝 c) :=
    (show Continuous (fun t : ℝ => c+t • w) by fun_prop).tendsto' _ _ (by simp)
  filter_upwards [tilt_inside hb hs hd w hrim,
    (hz.eventually (ball_mem_nhds c (lt_min hr (half_pos he)))).filter_mono
      nhdsWithin_le_nhds] with t ht' hz'
  obtain ⟨p,hp,hp',hm⟩ := ht'
  have hz'' : dist (c+t • w) c < min (dist c b) (ε/2) := hz'
  obtain ⟨hf,ha⟩ := cap_normal hc h (interior_maximal (ball_subset_closedBall.trans hs)
    isOpen_ball (mem_ball.mpr (lt_min_iff.mp hz'').1)) hp' hp hm
  have hp'' : dist p b < ε/2 := (show dist p b < δ from hp).trans_le (min_le_right _ _)
  refine ⟨p,c+t • w-p,v + bias • (b-p),by linarith,?_,?_,hf,ha,-1+t*bias,?_⟩
  · apply (dist_triangle _ (c-p) _).trans_lt
    rw [dist_sub_right,dist_sub_left]
    linarith [(lt_min_iff.mp hz'').2]
  · rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg
      (show 0 ≤ bias by unfold bias; positivity),← dist_eq_norm,dist_comm]
    have he' : bias * δ = ε/2 := by unfold bias; field_simp
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (show dist p b ≤ δ from
      (mem_ball.mp hp).le) (by unfold bias; positivity)) (by linarith)
  · unfold w
    module

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "e" => EuclideanSpace.equiv (Fin 3) ℝ

/-- Lemma 8 for a contact locus tangent to a line. For every sufficiently
small positive parameter the normalized moment can be taken arbitrarily
close to the requested signed multiple of the tangent. -/
theorem ContactTangent.moment {K : Set V} {A : V → V → Prop} {b c d : V}
    (ht : ContactTangent K c b d) (hc : IsClosed K) (hb : b ∈ frontier K)
    (hr : 0 < dist c b) (hs : closedBall c (dist c b) ⊆ K)
    (h : ∀ x ∈ frontier K, HasLocalContactModel K A x)
    (hd : e (b-c) ⬝ᵥ e d = 0) (s : ℝ) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ p n : V, ∃ M : Vector 3,
      dist p b < ε ∧ dist n (c-b) < ε ∧ dist M (s • e d) < ε ∧
      p ∈ frontier K ∧ (∃ a : ℝ, 0 < a ∧ A p (a • n)) ∧
      torque (e c) (e p) (e n) = t • M := by
  have hn : e (b-c) ≠ 0 := by
    rw [map_ne_zero_iff _ (e).injective,sub_ne_zero]
    exact (dist_pos.mp hr).symm
  obtain ⟨v,hv⟩ := tilt_offset hn hd
  have ho : ⟪s • v,d⟫ = 0 := by
    have hz : e v ⬝ᵥ e d = 0 := by rw [← hv,dot_cross_self]
    rw [real_inner_smul_left]
    have hv' : ⟪v,d⟫ = 0 := by simpa [PiLp.inner_apply,dotProduct,mul_comm] using hz
    rw [hv',mul_zero]
  let F := fun z : V × V => continuousCrossProduct (e (z.1-c)) (e z.2)
  have hF : Continuous F := by unfold F; fun_prop
  have heq : F (b,s • v) = s • e d := by
    change crossProduct (e (b-c)) (e (s • v)) = _
    rw [map_smul,map_smul,hv]
  obtain ⟨δ,hδ,hf⟩ := Metric.continuousAt_iff.mp (hF.continuousAt (x := (b,s • v))) ε he
  filter_upwards [ht.approx hc hb hr hs h (s • v) ho (min δ ε) (lt_min hδ he)] with t hu
  obtain ⟨p,n,u,hp,hn',hu',hb',ha,k,hk⟩ := hu
  refine ⟨p,n,F (p,u),(lt_min_iff.mp hp).2,(lt_min_iff.mp hn').2,?_,hb',ha,?_⟩
  · rw [← heq]
    exact hf (show dist (p,u) (b,s • v) < δ from
      max_lt (lt_min_iff.mp hp).1 (lt_min_iff.mp hu').1)
  · change torque _ _ _ = t • crossProduct (e (p-c)) (e u)
    simp [hk,torque,map_add,map_sub,map_smul,cross_self]

end LeanSolid.RigidBody.Grasping
