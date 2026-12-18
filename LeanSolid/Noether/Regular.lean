module

public import LeanSolid.Noether.PointFlow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Tactic.FunProp

/-! Reconstruction in a split regular ambient transformation chart.
The constraint codomain records independent residuals. -/

@[expose] public section
noncomputable section
open Filter Set
open scoped ContDiff Topology
namespace LeanSolid.Noether

variable {E P V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Local parametrization of the exact zero residual in a transformation
chart centred at the identity. L reads infinitesimal parameters. The split
linearization is checked only at the identity, before integration. -/
theorem regular_parameter_chart {A : E → V} (ha : ContDiffAt ℝ ∞ A 0)
    (hz : A 0 = 0) (L : E →L[ℝ] P) (e : E ≃L[ℝ] P × V)
    (he : ∀ v, e v = (L v,fderiv ℝ A 0 v)) :
    ∃ F : P → E, F 0 = 0 ∧ ContDiffAt ℝ ∞ F 0 ∧
      (∀ a, fderiv ℝ F 0 a = e.symm (a,0)) ∧
      (∀ᶠ a in 𝓝 (0:P), L (F a) = a ∧ A (F a) = 0) ∧
      ∀ᶠ w in 𝓝 (0:E), A w = 0 → F (L w) = w := by
  let G := fun w => (L w,A w)
  have hg : ContDiffAt ℝ ∞ G 0 := L.contDiff.contDiffAt.prodMk ha
  have hb : G 0 = 0 := by simp [G,hz]
  have hd : HasFDerivAt G (e : E →L[ℝ] P × V) 0 := by
    have hh : L.prod (fderiv ℝ A 0) = (e : E →L[ℝ] P × V) :=
      ContinuousLinearMap.ext fun v => (he v).symm
    rw [← hh]
    exact L.hasFDerivAt.prodMk (ha.differentiableAt (by simp)).hasFDerivAt
  let H := hg.localInverse hd (by simp)
  have hs : ContDiffAt ℝ ∞ H 0 := by
    have h := hg.to_localInverse hd (by simp)
    rwa [hb] at h
  have h0 : H 0 = 0 := by
    have h := hg.localInverse_apply_image hd (by simp)
    rwa [hb] at h
  have hl : ∀ᶠ w in 𝓝 (0:E), H (G w) = w :=
    (hg.hasStrictFDerivAt hd (by simp)).eventually_left_inverse
  have hr : ∀ᶠ y in 𝓝 (0:P × V), G (H y) = y := by
    rw [← hb]
    exact (hg.hasStrictFDerivAt hd (by simp)).eventually_right_inverse
  let i := ContinuousLinearMap.inl ℝ P V
  have hi : Tendsto i (𝓝 0) (𝓝 0) := by simpa using (i.continuous.tendsto 0)
  refine ⟨H ∘ i,by simp [h0],hs.comp (f := i) 0 i.contDiff.contDiffAt,?_,?_,?_⟩
  · intro a
    have hh : HasFDerivAt (H ∘ i) ((fderiv ℝ H 0).comp i) 0 :=
      (hs.differentiableAt (by simp)).hasFDerivAt.comp (f := ⇑i) 0 i.hasFDerivAt
    have hd0 : HasFDerivAt G (e : E →L[ℝ] P × V) ((H ∘ i) 0) := by
      simpa only [Function.comp_apply,map_zero,h0] using hd
    have hc := hd0.comp 0 hh
    have hd' : HasFDerivAt (G ∘ (H ∘ i)) i 0 :=
      i.hasFDerivAt.congr_of_eventuallyEq (hi.eventually hr)
    have heq := congrArg (fun T : P →L[ℝ] P × V => T a) (hc.unique hd')
    rw [hh.fderiv]
    exact e.injective (heq.trans (e.apply_symm_apply (a,0)).symm)
  · filter_upwards [hi.eventually hr] with a hh
    exact ⟨congrArg Prod.fst hh,congrArg Prod.snd hh⟩
  · filter_upwards [hl] with w hw h
    change H (L w,0) = w
    simpa only [G,h] using hw


variable {M N : Type*}

/-- Ambient coordinates for reversible transformations, before imposing
the invariant. Coordinates, multiplication and inversion are required
only as germs at the identity. -/
structure AmbientChart (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  act : E → Equiv.Perm M
  mul : E × E → E
  rev : E → E
  base : act 0 = 1
  mul_zero : mul (0,0) = 0
  rev_zero : rev 0 = 0
  smooth_mul : ContDiffAt ℝ ∞ mul (0,0)
  smooth_rev : ContDiffAt ℝ ∞ rev 0
  faithful : ∀ᶠ w in 𝓝 ((0:E),(0:E)), act w.1 = act w.2 → w.1 = w.2
  composition : ∀ᶠ w in 𝓝 ((0:E),(0:E)), act (mul w) = act w.1 * act w.2
  inversion : ∀ᶠ w in 𝓝 (0:E), act (rev w) = (act w)⁻¹

/-- Exact chart of local symmetries. Composition is written in the
order of permutation multiplication. The last clause is local exhaustion. -/
structure SymmetryChart (C : AmbientChart E M) (A : E → V) (L : E →L[ℝ] P)
    (F : P → E) : Prop where
  base : F 0 = 0
  smooth : ContDiffAt ℝ ∞ F 0
  exactness : ∀ᶠ p in 𝓝 (0:P), L (F p) = p ∧ A (F p) = 0
  covers : ∀ᶠ w in 𝓝 (0:E), A w = 0 → F (L w) = w
  composition : ∀ᶠ p in 𝓝 ((0:P),(0:P)),
    C.act (F (L (C.mul (F p.1,F p.2)))) = C.act (F p.1) * C.act (F p.2)
  inverse : ∀ᶠ p in 𝓝 (0:P), C.act (F (L (C.rev (F p)))) = (C.act (F p))⁻¹

omit [CompleteSpace E] [NormedSpace ℝ V] in
theorem chart_of_exactness {C : AmbientChart E M} {A : E → V} {L : E →L[ℝ] P}
    {F : P → E} (Q : M → N)
    (ha : ∀ᶠ w in 𝓝 (0:E), A w = 0 ↔ ∀ x, Q (C.act w x) = Q x)
    (hz : F 0 = 0) (hs : ContDiffAt ℝ ∞ F 0)
    (he : ∀ᶠ p in 𝓝 (0:P), L (F p) = p ∧ A (F p) = 0)
    (hc : ∀ᶠ w in 𝓝 (0:E), A w = 0 → F (L w) = w) :
    SymmetryChart C A L F := by
  have hf : Tendsto F (𝓝 0) (𝓝 0) := by simpa only [hz] using hs.continuousAt.tendsto
  have hm : Tendsto C.mul (𝓝 (0,0)) (𝓝 0) := by
    simpa only [C.mul_zero] using C.smooth_mul.continuousAt.tendsto
  have hr : Tendsto C.rev (𝓝 0) (𝓝 0) := by
    simpa only [C.rev_zero] using C.smooth_rev.continuousAt.tendsto
  have hi : ∀ᶠ p in 𝓝 (0:P), ∀ x, Q (C.act (F p) x) = Q x := by
    filter_upwards [hf.eventually ha,he] with p hp hp'
    exact hp.mp hp'.2
  refine ⟨hz,hs,he,hc,?_,?_⟩
  · have h1 : Tendsto Prod.fst (𝓝 ((0:P),(0:P))) (𝓝 0) := continuous_fst.continuousAt
    have h2 : Tendsto Prod.snd (𝓝 ((0:P),(0:P))) (𝓝 0) := continuous_snd.continuousAt
    have hh := (hf.comp h1).prodMk_nhds (hf.comp h2)
    filter_upwards [h1.eventually hi,h2.eventually hi,hh.eventually C.composition,
      (hm.comp hh).eventually ha,(hm.comp hh).eventually hc] with p hp hq hij har hcr
    have hzero : A (C.mul (F p.1,F p.2)) = 0 := by
      apply har.mpr
      intro x
      change C.act (C.mul (F p.1,F p.2)) = C.act (F p.1) * C.act (F p.2) at hij
      change Q (C.act (C.mul (F p.1,F p.2)) x) = _
      rw [hij,Equiv.Perm.mul_apply,hp,hq]
    rw [show F (L (C.mul (F p.1,F p.2))) = _ from hcr hzero]
    exact hij
  · filter_upwards [hi,hf.eventually C.inversion,(hr.comp hf).eventually ha,
      (hr.comp hf).eventually hc] with p hp hinv har hcr
    have hzero : A (C.rev (F p)) = 0 := by
      apply har.mpr
      intro x
      change Q (C.act (C.rev (F p)) x) = _
      rw [hinv]
      simpa using (hp ((C.act (F p))⁻¹ x)).symm
    rw [show F (L (C.rev (F p))) = _ from hcr hzero]
    exact hinv

/-- Reconstruction from a complete independent family of generators.
The regularity assumption is a right inverse of the independent
residual differential. X must span precisely its kernel. This theorem
does not require a group law on P or a finite symmetry parametrization. -/
theorem reconstruct_symmetry_chart (C : AmbientChart E M) (Q : M → N)
    {A : E → V} (ha : ContDiffAt ℝ ∞ A 0)
    (hq : ∀ᶠ w in 𝓝 (0:E), A w = 0 ↔ ∀ x, Q (C.act w x) = Q x)
    (X : P →L[ℝ] E) (L : E →L[ℝ] P) (R : V →L[ℝ] E)
    (hx : ∀ a, fderiv ℝ A 0 (X a) = 0)
    (hl : ∀ a, L (X a) = a)
    (hs : ∀ v, fderiv ℝ A 0 v = 0 → ∃ a, X a = v)
    (hr : ∀ b, fderiv ℝ A 0 (R b) = b) :
    ∃ F : P → E, SymmetryChart C A L F ∧ fderiv ℝ F 0 = X := by
  let D := fderiv ℝ A 0
  let B := fun b => R b - X (L (R b))
  have hB (b) : L (B b) = 0 := by simp [B,hl]
  have hD (b) : D (B b) = b := by simp [B,D,hx,hr]
  let e : E ≃L[ℝ] P × V := {
    toLinearEquiv := {
      toLinearMap := L.prod D
      invFun := fun p => X p.1 + B p.2
      left_inv := by
        intro v
        change X (L v) + B (D v) = v
        obtain ⟨a,he⟩ := hs (v - B (D v)) (by change D _ = _; rw [map_sub,hD,sub_self])
        have he' := congrArg L he
        rw [hl,map_sub,hB,sub_zero] at he'
        rw [← he',he,sub_add_cancel]
      right_inv := by
        intro p
        change (L (X p.1 + B p.2),D (X p.1 + B p.2)) = p
        rw [map_add,map_add,hl,hB,hD,show D (X p.1) = 0 from hx _,zero_add,add_zero] }
    continuous_toFun := (L.prod D).continuous
    continuous_invFun := by
      change Continuous (fun p : P × V => X p.1 + B p.2)
      unfold B
      fun_prop }
  have hz : A 0 = 0 := hq.self_of_nhds.mpr fun x => by rw [C.base]; rfl
  obtain ⟨F,h0,hf,hd,he,hc⟩ := regular_parameter_chart ha hz L e (fun _ => rfl)
  refine ⟨F,chart_of_exactness Q hq h0 hf he hc,ContinuousLinearMap.ext fun a => ?_⟩
  rw [hd]
  exact e.injective (by rw [e.apply_symm_apply]; change (a,0) = (L (X a),D (X a))
                        rw [hl,show D (X a) = 0 from hx _])

omit [CompleteSpace E] [NormedSpace ℝ V] in
theorem SymmetryChart.faithful {C : AmbientChart E M} {A : E → V} {L : E →L[ℝ] P}
    {F : P → E} (h : SymmetryChart C A L F) :
    ∀ᶠ p in 𝓝 ((0:P),(0:P)), C.act (F p.1) = C.act (F p.2) → p.1 = p.2 := by
  have hf : Tendsto F (𝓝 0) (𝓝 0) := by simpa only [h.base] using h.smooth.continuousAt.tendsto
  have h1 : Tendsto Prod.fst (𝓝 ((0:P),(0:P))) (𝓝 0) := continuous_fst.continuousAt
  have h2 : Tendsto Prod.snd (𝓝 ((0:P),(0:P))) (𝓝 0) := continuous_snd.continuousAt
  filter_upwards [h1.eventually h.exactness,h2.eventually h.exactness,
    ((hf.comp h1).prodMk_nhds (hf.comp h2)).eventually C.faithful] with p hp hq hh
  intro he
  exact hp.1.symm.trans ((congrArg L (hh he)).trans hq.1)

omit [CompleteSpace E] [NormedSpace ℝ V] in
/-- Associativity in the reconstructed parameter coordinates. -/
theorem SymmetryChart.assoc {C : AmbientChart E M} {A : E → V} {L : E →L[ℝ] P}
    {F : P → E} (h : SymmetryChart C A L F) :
    let μ := fun a b => L (C.mul (F a,F b))
    ∀ᶠ q : P × P × P in 𝓝 0, μ (μ q.1 q.2.1) q.2.2 = μ q.1 (μ q.2.1 q.2.2) := by
  intro μ
  have hf : Tendsto F (𝓝 0) (𝓝 0) := by simpa only [h.base] using h.smooth.continuousAt.tendsto
  have hm : Tendsto C.mul (𝓝 (0,0)) (𝓝 0) := by
    simpa only [C.mul_zero] using C.smooth_mul.continuousAt.tendsto
  have hl : Tendsto L (𝓝 0) (𝓝 0) := by simpa using L.continuous.tendsto 0
  have mul {u v : P × P × P → P} (hu : Tendsto u (𝓝 0) (𝓝 0))
      (hv : Tendsto v (𝓝 0) (𝓝 0)) : Tendsto (fun q => μ (u q) (v q)) (𝓝 0) (𝓝 0) :=
    hl.comp (hm.comp ((hf.comp hu).prodMk_nhds (hf.comp hv)))
  have a : Tendsto (fun q : P × P × P => q.1) (𝓝 0) (𝓝 0) := continuous_fst.continuousAt
  have b : Tendsto (fun q : P × P × P => q.2.1) (𝓝 0) (𝓝 0) :=
    (continuous_fst.comp continuous_snd).continuousAt
  have c : Tendsto (fun q : P × P × P => q.2.2) (𝓝 0) (𝓝 0) :=
    (continuous_snd.comp continuous_snd).continuousAt
  filter_upwards [(a.prodMk_nhds b).eventually h.composition,
    (b.prodMk_nhds c).eventually h.composition,
    ((mul a b).prodMk_nhds c).eventually h.composition,
    (a.prodMk_nhds (mul b c)).eventually h.composition,
    ((mul (mul a b) c).prodMk_nhds (mul a (mul b c))).eventually h.faithful]
    with q hab hbc hl' hr' hin
  apply hin
  exact hl'.trans ((congrArg (· * C.act (F q.2.2)) hab).trans
    ((mul_assoc _ _ _).trans ((congrArg (C.act (F q.1) * ·) hbc.symm).trans hr'.symm)))
end LeanSolid.Noether
