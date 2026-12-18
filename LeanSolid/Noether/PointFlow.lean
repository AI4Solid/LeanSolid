module

public import LeanSolid.Noether.LocalGroup
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Local integration of autonomous point generators on Cartesian space. -/

public section
open Set Metric
open scoped ContDiff
namespace LeanSolid.Noether

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
theorem local_trajectory_unique {X : E → E} (hx : ContDiff ℝ 1 X)
    {f g : ℝ → E} {a b : ℝ} (hz : (0:ℝ) ∈ Ioo a b)
    (hf : ∀ t ∈ Icc a b, HasDerivAt f (X (f t)) t)
    (hg : ∀ t ∈ Icc a b, HasDerivAt g (X (g t)) t)
    (he : f 0 = g 0) : EqOn f g (Ioo a b) := by
  have hc : IsCompact (f '' Icc a b ∪ g '' Icc a b) :=
    (isCompact_Icc.image_of_continuousOn (fun t ht =>
      (hf t ht).continuousAt.continuousWithinAt)).union
    (isCompact_Icc.image_of_continuousOn (fun t ht =>
      (hg t ht).continuousAt.continuousWithinAt))
  obtain ⟨K,hK⟩ := hx.locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact hc
  exact ODE_solution_unique_of_mem_Ioo (v := fun _ => X)
    (s := fun _ => f '' Icc a b ∪ g '' Icc a b) (fun _ _ => hK) hz
    (fun t ht => ⟨hf t (Ioo_subset_Icc_self ht),
      Or.inl ⟨t,Ioo_subset_Icc_self ht,rfl⟩⟩)
    (fun t ht => ⟨hg t (Ioo_subset_Icc_self ht),
      Or.inr ⟨t,Ioo_subset_Icc_self ht,rfl⟩⟩) he

/-- A common time interval for nearby initial points. The law holds when
the intermediate initial point lies in the chart and both times are small. -/
theorem exists_point_flow {X : E → E} (hx : ContDiff ℝ 1 X) (z : E) :
    ∃ (F : E → ℝ → E) (r ε : ℝ), 0 < r ∧ 0 < ε ∧
      ∀ y ∈ closedBall z r, F y 0 = y ∧
        (∀ t ∈ Ioo (-ε) ε, HasDerivAt (F y) (X (F y t)) t) ∧
        ∀ t ∈ Ioo (-ε) ε, F y t ∈ closedBall z r →
          F (F y t) (-t) = y ∧ ∀ s ∈ Ioo (-ε) ε, F (F y t) s = F y (t+s) := by
  obtain ⟨r,hr,δ,hδ,h⟩ :=
    (hx.contDiffAt (x := z)).exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt 0
  simp only [zero_sub,zero_add] at h
  choose! F hF hd using h
  refine ⟨F,r,δ/3,hr,by linarith,?_⟩
  intro y hy
  refine ⟨hF y hy,fun t ht => hd y hy t ⟨by linarith [ht.1],by linarith [ht.2]⟩,?_⟩
  intro t ht ht'
  have hu := local_trajectory_unique hx (f := F (F y t)) (g := fun q => F y (t+q))
    (a := -(δ/3)) (b := δ/3) ⟨by linarith,by linarith⟩
    (fun q hq => hd _ ht' q ⟨by linarith [hq.1],by linarith [hq.2]⟩)
    (fun q hq => by
      have ha := hd y hy (t+q) ⟨by linarith [ht.1,hq.1],by linarith [ht.2,hq.2]⟩
      exact (ha.scomp q (h := fun u => t+u)
        ((hasDerivAt_id q).const_add t)).congr_deriv (one_smul ℝ _))
    (by simp [hF _ ht'])
  refine ⟨?_,fun _ hs => hu hs⟩
  have hi : -t ∈ Ioo (-(δ/3)) (δ/3) := ⟨by linarith [ht.2],by linarith [ht.1]⟩
  simpa only [add_neg_cancel,hF y hy] using hu hi

omit [CompleteSpace E] in
/-- Infinitesimal symmetries of a smooth functional are closed under
the vector field bracket. The second variation cancels by symmetry. -/
theorem bracket_preserves {A : E → ℝ} {X Y : E → E}
    (ha : ContDiff ℝ 2 A) (hx : Differentiable ℝ X) (hy : Differentiable ℝ Y)
    (hX : ∀ z, fderiv ℝ A z (X z) = 0)
    (hY : ∀ z, fderiv ℝ A z (Y z) = 0) (z : E) :
    fderiv ℝ A z (fderiv ℝ Y z (X z) - fderiv ℝ X z (Y z)) = 0 := by
  have hd : DifferentiableAt ℝ (fderiv ℝ A) z :=
    (ha.fderiv_right (m := 1) (by norm_num)).differentiable (by simp) z
  have h (Z : E → E) (hz : Differentiable ℝ Z) (he : ∀ y, fderiv ℝ A y (Z y) = 0)
      (w : E) : fderiv ℝ A z (fderiv ℝ Z z w) +
        fderiv ℝ (fderiv ℝ A) z w (Z z) = 0 := by
    have h0 : fderiv ℝ (fun y => fderiv ℝ A y (Z y)) z w = 0 := by
      rw [funext he]
      simp
    rw [fderiv_clm_apply hd (hz z)] at h0
    exact h0
  rw [map_sub]
  have hs := (ha.contDiffAt (x := z)).isSymmSndFDerivAt (by simp)
  have h1 := h X hx hX (Y z)
  have h2 := h Y hy hY (X z)
  rw [hs (Y z) (X z)] at h1
  linarith

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]

/-- Parameter trajectories of a general moving frame B, with a common
existence interval near the zero parameter and zero direction. -/
theorem frame_paths {B : P × P → P} (hb : ContDiff ℝ 1 B) :
    ∃ r ε : ℝ, 0 < r ∧ 0 < ε ∧ ∀ a b : P, ‖a‖ < r → ‖b‖ < r →
      ∃ c : ℝ → P, c 0 = b ∧
        ∀ t ∈ Ioo (-ε) ε, HasDerivAt c (B (a,c t)) t := by
  let Y : P × P → P × P := fun z => (0,B z)
  have hy : ContDiff ℝ 1 Y := contDiff_const.prodMk hb
  obtain ⟨F,r,ε,hr,he,h⟩ := exists_point_flow hy 0
  refine ⟨r,ε,hr,he,?_⟩
  intro a b ha hb'
  have hm : (a,b) ∈ closedBall (0 : P × P) r := by
    rw [mem_closedBall,dist_zero_right,Prod.norm_def]
    exact max_le ha.le hb'.le
  obtain ⟨hz,hd,_⟩ := h (a,b) hm
  let g := fun t => (F (a,b) t).1
  have hg (t : ℝ) (ht : t ∈ Ioo (-ε) ε) : HasDerivAt g 0 t :=
    (ContinuousLinearMap.fst ℝ P P).hasFDerivAt.comp_hasDerivAt t (hd t ht)
  have hc (t : ℝ) (ht : t ∈ Ioo (-ε) ε) : g t = a := by
    have h0 : (0:ℝ) ∈ Ioo (-ε) ε := ⟨neg_lt_zero.mpr he,he⟩
    have hh : g t = g 0 := isOpen_Ioo.is_const_of_fderiv_eq_zero isPreconnected_Ioo
      (fun s hs => (hg s hs).differentiableAt.differentiableWithinAt)
      (fun s hs => by simp [← toSpanSingleton_deriv,(hg s hs).deriv]) ht h0
    simpa [g,hz] using hh
  refine ⟨fun t => (F (a,b) t).2,by simp [hz],?_⟩
  intro t ht
  have hh := (ContinuousLinearMap.snd ℝ P P).hasFDerivAt.comp_hasDerivAt t (hd t ht)
  change HasDerivAt (fun s => (F (a,b) s).2) (B (g t,(F (a,b) t).2)) t at hh
  rw [hc t ht] at hh
  exact hh

variable {X : P → E → E} {F : P → E → E} {B : P × P → P}

omit [CompleteSpace E] [CompleteSpace P] in
/-- In an exponential chart the radial paths have the given generators.
No composition rule for the chart is assumed. -/
theorem radial_trajectory (hd : ∀ z, Differentiable ℝ (fun p => F p z))
    (hl : ∀ a b z, fderiv ℝ (fun p => F p z) b (B (a,b)) = X a (F b z))
    (hr : ∀ a (t : ℝ), B (a,t • a) = a)
    (a : P) (z : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => F (s • a) z) (X a (F (t • a) z)) t := by
  have hs : HasDerivAt (fun s : ℝ => s • a) a t := by
    simpa using (hasDerivAt_id' t).smul_const a
  have hh := (hd z _).hasFDerivAt.comp_hasDerivAt t hs
  exact hh.congr_deriv (by simpa only [hr] using hl a (t • a) z)

omit [CompleteSpace E] [CompleteSpace P] in
theorem radial_inverse (hx : ∀ a, ContDiff ℝ 1 (X a))
    (hz : ∀ z, F 0 z = z) (hd : ∀ z, Differentiable ℝ (fun p => F p z))
    (hl : ∀ a b z, fderiv ℝ (fun p => F p z) b (B (a,b)) = X a (F b z))
    (hr : ∀ a (t : ℝ), B (a,t • a) = a) (a : P) (z : E) :
    F (-a) (F a z) = z := by
  let f := fun t : ℝ => F (t • a) (F a z)
  let g := fun t : ℝ => F ((1+t) • a) z
  have he : f 0 = g 0 := by simp [f,g,hz]
  have hh := local_trajectory_unique (hx a) (f := f) (g := g)
    (a := -2) (b := 2) (by constructor <;> norm_num)
    (fun t _ => radial_trajectory hd hl hr a (F a z) t)
    (fun t _ => (radial_trajectory hd hl hr a z (1+t)).comp_const_add 1 t) he
  simpa [f,g,hz] using hh (show (-1:ℝ) ∈ Ioo (-2:ℝ) 2 by constructor <;> norm_num)

omit [CompleteSpace E] in
/-- Local composition from the infinitesimal frame equation. Integrate
a parameter ODE starting at b and compare both state trajectories by
uniqueness. The parameter of the product is common to all states. -/
theorem frame_composition (hx : ∀ a, ContDiff ℝ 1 (X a))
    (hz : ∀ z, F 0 z = z) (hd : ∀ z, Differentiable ℝ (fun p => F p z))
    (hl : ∀ a b z, fderiv ℝ (fun p => F p z) b (B (a,b)) = X a (F b z))
    (hr : ∀ a (t : ℝ), B (a,t • a) = a) (hb : ContDiff ℝ 1 B) :
    ∃ r ε : ℝ, 0 < r ∧ 0 < ε ∧ ∀ a b : P, ‖a‖ < r → ‖b‖ < r →
      ∃ c : ℝ → P, c 0 = b ∧ ∀ t ∈ Ioo (-ε) ε, ∀ z, F (t • a) (F b z) = F (c t) z := by
  obtain ⟨r,δ,hr',hδ,hh⟩ := frame_paths hb
  refine ⟨r,δ/2,hr',by linarith,?_⟩
  intro a b ha hb'
  obtain ⟨c,hc,hc'⟩ := hh a b ha hb'
  refine ⟨c,hc,?_⟩
  intro t ht z
  have hg (s : ℝ) (hs : s ∈ Icc (-(δ/2)) (δ/2)) :
      HasDerivAt (fun q => F (c q) z) (X a (F (c s) z)) s := by
    have h := hc' s ⟨by linarith [hs.1],by linarith [hs.2]⟩
    exact ((hd z _).hasFDerivAt.comp_hasDerivAt s h).congr_deriv (hl a (c s) z)
  exact local_trajectory_unique (hx a) (a := -(δ/2)) (b := δ/2)
    ⟨by linarith,by linarith⟩
    (fun s _ => radial_trajectory hd hl hr a (F b z) s) hg (by simp [hc,hz]) ht
end LeanSolid.Noether
