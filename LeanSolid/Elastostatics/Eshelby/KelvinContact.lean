module

public import LeanSolid.Elastostatics.Eshelby.KelvinThinLayer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Fourth-order volume growth at a point of contact -/

@[expose] public section
namespace LeanSolid.Elastostatics.Eshelby
open LeanSolid.Math MeasureTheory Filter Metric
open scoped Topology
local notation "E" => EuclideanSpace ℝ (Fin 3)

private theorem cube_bound_away {s : Set E} {x : E} {r : ℝ} (hr : 0 < r)
    (h : ∀ y ∈ s, y = x ∨ r ≤ ‖x - y‖) (y : E) (hy : y ∈ s) :
    ‖1 / ‖x - y‖ ^ 3‖ ≤ 1 / r ^ 3 := by
  rw [Real.norm_of_nonneg (by positivity)]
  rcases h y hy with rfl | ha
  · simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, div_zero]
    positivity
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hr.le ha 3)

private theorem cube_integrable_away {s : Set E} {x : E} {r : ℝ} (hr : 0 < r)
    (hs : MeasurableSet s) (hf : volume s ≠ ⊤) (h : ∀ y ∈ s, y = x ∨ r ≤ ‖x - y‖) :
    IntegrableOn (fun y => 1 / ‖x - y‖ ^ 3) s := by
  apply (integrableOn_const (C := 1 / r ^ 3) hf).mono'
  · apply Measurable.aestronglyMeasurable
    fun_prop
  filter_upwards [ae_restrict_mem hs] with y hy
  exact cube_bound_away hr h y hy

/-- A region whose local volume grows at most like the fourth power of
radius has integrable inverse cube. Each dyadic shell costs O(radius). -/
theorem integrableOn_inverseCube_of_quartic {s : Set E} {x : E}
    (hs : MeasurableSet s) (hf : volume s ≠ ⊤) {R C : ℝ} (hR : 0 < R)
    (hv : ∀ r : ℝ, 0 < r → r ≤ R → volume.real (closedBall x r ∩ s) ≤ C * r ^ 4) :
    IntegrableOn (fun y => 1 / ‖x - y‖ ^ 3) s := by
  let f := fun y : E => 1 / ‖x - y‖ ^ 3
  let r := fun n : ℕ => R * (1 / 2 : ℝ) ^ n
  have hr (n : ℕ) : 0 < r n := by unfold r; positivity
  let S := fun n => (closedBall x (r n) ∩ s) \ ball x (r n / 2)
  have hsub (n : ℕ) : S n ⊆ closedBall x (r n) ∩ s := Set.sdiff_subset
  have hfin (n : ℕ) : volume (closedBall x (r n) ∩ s) ≠ ⊤ :=
    ((measure_mono Set.inter_subset_right).trans_lt (lt_top_iff_ne_top.mpr hf)).ne
  have hm (n : ℕ) : MeasurableSet (S n) :=
    (measurableSet_closedBall.inter hs).diff measurableSet_ball
  have ha (n : ℕ) : ∀ y ∈ S n, y = x ∨ r n / 2 ≤ ‖x - y‖ := by
    intro y hy
    right
    rw [norm_sub_rev, ← dist_eq_norm]
    exact not_lt.mp (mt mem_ball.mpr hy.2)
  have hi (n : ℕ) : IntegrableOn f (S n) := cube_integrable_away (half_pos (hr n))
    (hm n) (ne_top_of_le_ne_top (hfin n) (measure_mono (hsub n))) (ha n)
  have hb (n : ℕ) : (∫ y in S n, ‖f y‖) ≤ 8 * C * R * (1 / 2 : ℝ) ^ n := by
    have hp := hr n
    calc
      _ ≤ ∫ _ in S n, 1 / (r n / 2) ^ 3 := by
        apply setIntegral_mono_on (hi n).norm
          (integrableOn_const (ne_top_of_le_ne_top (hfin n) (measure_mono (hsub n)))) (hm n)
        exact cube_bound_away (half_pos hp) (ha n)
      _ = volume.real (S n) * (1 / (r n / 2) ^ 3) := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ C * r n ^ 4 * (1 / (r n / 2) ^ 3) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact (measureReal_mono (hsub n) (hfin n)).trans (hv _ hp
          (mul_le_of_le_one_right hR.le (pow_le_one₀ (by norm_num) (by norm_num))))
      _ = 8 * C * r n := by field_simp; ring
      _ = _ := by unfold r; ring
  have hsum := ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)).mul_left (8 * C * R)).of_nonneg_of_le
      (fun n => integral_nonneg fun _ => norm_nonneg _) hb
  have hu := integrableOn_iUnion_of_summable_integral_norm hi hsum
  have he : IntegrableOn f (s \ (ball x R \ {x})) := by
    apply cube_integrable_away hR (hs.diff (measurableSet_ball.diff (measurableSet_singleton _)))
      (ne_top_of_le_ne_top hf (measure_mono Set.sdiff_subset))
    intro y hy
    by_cases hyx : y = x
    · exact Or.inl hyx
    right
    rw [norm_sub_rev, ← dist_eq_norm]
    exact not_lt.mp fun h => hy.2 ⟨mem_ball.mpr h, hyx⟩
  apply (he.union hu).mono_set
  intro y hy
  by_cases h : y ∈ ball x R \ {x}
  · right
    have hp : 0 < dist y x := dist_pos.mpr h.2
    obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near_of_lt_one (div_pos hp hR)
      ((div_le_one hR).mpr (mem_ball.mp h.1).le) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    rw [pow_succ, lt_div_iff₀ hR] at hn
    rw [div_le_iff₀ hR, mul_comm] at hn'
    apply Set.mem_iUnion.mpr
    refine ⟨n, ⟨mem_closedBall.mpr hn', hy⟩, ?_⟩
    rw [mem_ball, not_lt]
    unfold r
    linarith
  exact Or.inl ⟨hy, h⟩

/-- A quadratic bound on normal height in an arbitrary orthonormal frame
gives the required fourth-order volume bound. -/
theorem contact_volume_le {s : Set E} {x : E} (T : E ≃ₗᵢ[ℝ] E)
    {K r : ℝ} (hk : 0 ≤ K) (hr : 0 < r)
    (h : ∀ y ∈ closedBall x r ∩ s, |T (y - x) 0| ≤ K * ‖y - x‖ ^ 2) :
    volume.real (closedBall x r ∩ s) ≤ 8 * K * r ^ 4 := by
  let w : Fin 3 → ℝ := fun i => if i = 0 then K * r ^ 2 else r
  let a : Fin 3 → ℝ := fun i => T x i - w i
  let b : Fin 3 → ℝ := fun i => T x i + w i
  have hab : a ≤ b := by
    intro i
    have hi : 0 ≤ w i := by unfold w; split <;> positivity
    exact (sub_le_self _ hi).trans (le_add_of_nonneg_right hi)
  let P := fun y : E => (T y).ofLp
  have hp : MeasurePreserving P volume volume :=
    (PiLp.volume_preserving_ofLp (Fin 3)).comp T.measurePreserving
  have hsub : closedBall x r ∩ s ⊆ P ⁻¹' Set.Icc a b := by
    intro y hy
    have hn : ‖y - x‖ ≤ r := by rw [← dist_eq_norm]; exact mem_closedBall.mp hy.1
    have he (i : Fin 3) : |T y i - T x i| ≤ w i := by
      change |(T y - T x) i| ≤ w i
      rw [← map_sub]
      unfold w
      split
      · subst i
        exact (h y hy).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) hn 2) hk)
      · rw [← Real.norm_eq_abs]
        exact (PiLp.norm_apply_le _ _).trans ((T.norm_map _).le.trans hn)
    exact ⟨fun i => sub_le_comm.mp (by
      change T x i - T y i ≤ w i
      exact (le_abs_self _).trans (by rw [abs_sub_comm]; exact he i)),
      fun i => sub_le_iff_le_add'.mp (abs_le.mp (he i)).2⟩
  have hm := hp.measure_preimage (measurableSet_Icc (a := a) (b := b)).nullMeasurableSet
  refine (measureReal_mono hsub (hm.trans_lt isCompact_Icc.measure_lt_top).ne).trans_eq ?_
  rw [Measure.real, hm, Real.volume_Icc_pi_toReal hab, Fin.prod_univ_three]
  simp [a, b, w]
  ring

theorem integrableOn_inverseCube_of_contact {s : Set E} {x : E}
    (hs : MeasurableSet s) (hf : volume s ≠ ⊤) (T : E ≃ₗᵢ[ℝ] E)
    {K : ℝ} (hk : 0 ≤ K)
    (h : ∀ᶠ y in 𝓝 x, y ∈ s → |T (y - x) 0| ≤ K * ‖y - x‖ ^ 2) :
    IntegrableOn (fun y => 1 / ‖x - y‖ ^ 3) s := by
  obtain ⟨R, hR, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp h
  apply integrableOn_inverseCube_of_quartic hs hf hR (C := 8 * K)
  intro r hr hrR
  apply contact_volume_le T hk hr
  exact fun _ hy => hsub (closedBall_subset_closedBall hrR hy.1) hy.2

/-- Quadratic contact permits changing the source while keeping the jump
on the reference approach sets. No integral assumption is needed. -/
theorem kelvinVolume_jump_contact {s t : Set E}
    (hs : Bornology.IsBounded s) (ht : Bornology.IsBounded t)
    (ms : MeasurableSet s) (mt : MeasurableSet t)
    {x : E} (T : E ≃ₗᵢ[ℝ] E) {K : ℝ} (hk : 0 ≤ K)
    (h : ∀ᶠ y in 𝓝 x, y ∈ (s \ t) ∪ (t \ s) → |T (y - x) 0| ≤ K * ‖y - x‖ ^ 2)
    (lam mu : ℝ) (τ : Tensor 3) (j : Fin 3)
    {I O : Set E} {A B : E →L[ℝ] ℝ}
    (hi : HasFDerivWithinAt (fun z => kelvinVolumeDisplacement t lam mu τ z j) A I x)
    (ho : HasFDerivWithinAt (fun z => kelvinVolumeDisplacement t lam mu τ z j) B O x) :
    ∃ A' B' : E →L[ℝ] ℝ,
      HasFDerivWithinAt (fun z => kelvinVolumeDisplacement s lam mu τ z j) A' I x ∧
      HasFDerivWithinAt (fun z => kelvinVolumeDisplacement s lam mu τ z j) B' O x ∧
      B' - A' = B - A := by
  have hb : Bornology.IsBounded ((s \ t) ∪ (t \ s)) :=
    (hs.subset Set.sdiff_subset).union (ht.subset Set.sdiff_subset)
  have hf := (measure_mono (μ := volume) (subset_closure (s := (s \ t) ∪ (t \ s)))).trans_lt
    (Metric.isCompact_of_isClosed_isBounded isClosed_closure hb.closure).measure_lt_top
  exact kelvinVolume_jump_thin hs ht ms mt
    (integrableOn_inverseCube_of_contact ((ms.diff mt).union (mt.diff ms)) hf.ne T hk h)
    lam mu τ j hi ho

private theorem transfer_phase {s t : Set E} {x : E} {f : E → ℝ}
    {A B : E →L[ℝ] ℝ} (ha : HasFDerivWithinAt f A (closure t) x)
    (hb : HasFDerivWithinAt f B (closure tᶜ) x)
    {M : ℝ} (h : ∀ᶠ y in 𝓝 x, y ∈ s \ t → ‖(B - A) (y - x)‖ ≤ M * ‖y - x‖ ^ 2) :
    HasFDerivWithinAt f A (closure s) x := by
  have hsub : closure s ⊆ closure t ∪ closure (s \ t) := by
    rw [← closure_union]
    exact closure_mono (fun y hy => or_iff_not_imp_left.mpr fun ht => ⟨hy, ht⟩)
  refine (ha.union ?_).mono hsub
  have hd := hb.mono (closure_mono (show s \ t ⊆ tᶜ from fun _ hy => hy.2))
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff] at hd ⊢
  intro ε he
  obtain ⟨U, hU, hu, hx⟩ := _root_.mem_nhds_iff.mp h
  have hc : closure (U ∩ (s \ t)) ⊆ {y | ‖(B - A) (y - x)‖ ≤ M * ‖y - x‖ ^ 2} :=
    closure_minimal (fun _ hy => hU hy.1 hy.2) (isClosed_le (by fun_prop) (by fun_prop))
  have hn : ∀ᶠ y in 𝓝 x, M * ‖y - x‖ < ε / 2 :=
    (isOpen_lt (by fun_prop : Continuous (fun y => M * ‖y - x‖)) continuous_const).mem_nhds
      (by simpa using half_pos he)
  filter_upwards [hd (half_pos he), self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (hu.mem_nhds hx), mem_nhdsWithin_of_mem_nhds hn] with y hy hyt hyU hyn
  have hq : ‖(B - A) (y - x)‖ ≤ M * ‖y - x‖ ^ 2 := hc (hu.inter_closure ⟨hyU, hyt⟩)
  change M * ‖y - x‖ < ε / 2 at hyn
  rw [sub_apply] at hq
  calc
    _ = ‖f y - f x - B (y - x) + (B (y - x) - A (y - x))‖ := by congr 1; abel
    _ ≤ _ := (norm_add_le _ _).trans ((add_le_add hy hq).trans (by
      linarith [mul_le_mul_of_nonneg_right hyn.le (norm_nonneg (y - x))]))

/-- Transfer a normal derivative jump to the actual closed phases of
another inclusion in quadratic contact with the reference inclusion. -/
theorem kelvinVolume_jump_of_quadratic_contact {s t : Set E}
    (hs : Bornology.IsBounded s) (ht : Bornology.IsBounded t)
    (ms : MeasurableSet s) (mt : MeasurableSet t)
    {x : E} (T : E ≃ₗᵢ[ℝ] E) {K : ℝ} (hk : 0 ≤ K)
    (h : ∀ᶠ y in 𝓝 x, y ∈ (s \ t) ∪ (t \ s) → |T (y - x) 0| ≤ K * ‖y - x‖ ^ 2)
    (lam mu : ℝ) (τ : Tensor 3) (j : Fin 3)
    {A B : E →L[ℝ] ℝ}
    (hi : HasFDerivWithinAt (fun z => kelvinVolumeDisplacement t lam mu τ z j) A (closure t) x)
    (ho : HasFDerivWithinAt (fun z => kelvinVolumeDisplacement t lam mu τ z j) B (closure tᶜ) x)
    (c : ℝ) (hn : ∀ v : E, (B - A) v = c * T v 0) :
    ∃ A' B' : E →L[ℝ] ℝ,
      HasFDerivWithinAt (fun z => kelvinVolumeDisplacement s lam mu τ z j) A' (closure s) x ∧
      HasFDerivWithinAt (fun z => kelvinVolumeDisplacement s lam mu τ z j) B' (closure sᶜ) x ∧
      B' - A' = B - A := by
  obtain ⟨A', B', ha, hb, he⟩ := kelvinVolume_jump_contact hs ht ms mt T hk h lam mu τ j hi ho
  have hq : ∀ᶠ y in 𝓝 x, y ∈ (s \ t) ∪ (t \ s) →
      ‖(B' - A') (y - x)‖ ≤ (|c| * K) * ‖y - x‖ ^ 2 := by
    filter_upwards [h] with y hy
    intro hm
    rw [he, hn, Real.norm_eq_abs, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hy hm) (abs_nonneg _)
  refine ⟨A', B', transfer_phase ha hb (M := |c| * K) ?_, ?_, he⟩
  · exact hq.mono fun _ hy hm => hy (Or.inl hm)
  apply transfer_phase hb (by simpa only [compl_compl] using ha) (M := |c| * K)
  filter_upwards [hq] with y hy
  intro hm
  rw [← neg_sub, neg_apply, norm_neg]
  exact hy (Or.inr ⟨not_not.mp hm.2, hm.1⟩)

end LeanSolid.Elastostatics.Eshelby
