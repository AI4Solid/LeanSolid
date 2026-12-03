module

public import LeanSolid.Noether.ActionInvariance
public import LeanSolid.Math.ParametricField
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FunProp

/-! # Local fields induced by finite coordinate transformations

The inverse function theorem is applied to the joint coordinate map
`(ε, x) ↦ (ε, χ (ε, x))`. This retains smooth dependence on the
transformation parameter when expressing a field in the new coordinates.
-/

@[expose] public section

open Filter Set LeanSolid.Math
open scoped ContDiff Topology

namespace LeanSolid.Noether

variable {n m : ℕ}

private theorem exists_jointCoordinateInverse {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    (χ : P × Vector n → Vector n) (x₀ : Vector n)
    (hχ₀ : ∀ x, χ (0, x) = x) (hχ : ContDiffAt ℝ ∞ χ (0, x₀)) :
    let G := fun p : P × Vector n => (p.1, χ p)
    ∃ H : P × Vector n → P × Vector n, ContDiffAt ℝ ∞ H (0, x₀) ∧
      H (0, x₀) = (0, x₀) ∧
      (∀ᶠ p in 𝓝 (0, x₀), H (G p) = p) ∧
      (∀ᶠ q in 𝓝 (0, x₀), G (H q) = q) := by
  let p₀ : P × Vector n := (0, x₀)
  let G (p : P × Vector n) := (p.1, χ p)
  let T := fderiv ℝ χ p₀
  let B : P →L[ℝ] Vector n :=
    T.comp (ContinuousLinearMap.inl ℝ P (Vector n))
  let e : (P × Vector n) ≃L[ℝ] (P × Vector n) :=
    (ContinuousLinearEquiv.refl ℝ P).skewProd
      (ContinuousLinearEquiv.refl ℝ (Vector n)) B
  have hχd : HasFDerivAt χ T p₀ := (hχ.differentiableAt (by simp)).hasFDerivAt
  have hslice : HasFDerivAt (fun y : Vector n => χ (0, y))
      (T.comp (ContinuousLinearMap.inr ℝ P (Vector n))) x₀ :=
    hχd.comp x₀ ((hasFDerivAt_const (𝕜 := ℝ) (0 : P) x₀).prodMk
      (hasFDerivAt_id x₀))
  have hid : T.comp (ContinuousLinearMap.inr ℝ P (Vector n)) =
      ContinuousLinearMap.id ℝ (Vector n) := by
    have heq : (fun y : Vector n => χ (0, y)) = id := funext hχ₀
    rw [heq] at hslice
    exact hslice.unique (hasFDerivAt_id x₀)
  have hT (p : P × Vector n) : T p = p.2 + B p.1 := by
    have he : p = (0, p.2) + (p.1, 0) := by simp
    conv_lhs => rw [he, map_add]
    have hright := congrArg (fun f : Vector n →L[ℝ] Vector n => f p.2) hid
    change T (0, p.2) = p.2 at hright
    rw [hright]
    rfl
  have hd : HasFDerivAt G (e : (P × Vector n) →L[ℝ] (P × Vector n)) p₀ := by
    have heq : (ContinuousLinearMap.fst ℝ P (Vector n)).prod T =
        (e : (P × Vector n) →L[ℝ] (P × Vector n)) := by
      apply ContinuousLinearMap.ext
      intro p
      change (p.1, T p) = e p
      rw [hT]
      rfl
    rw [← heq]
    exact ((ContinuousLinearMap.fst ℝ P (Vector n)).hasFDerivAt).prodMk hχd
  have hG : ContDiffAt ℝ ∞ G p₀ := contDiffAt_fst.prodMk hχ
  have hbase : G p₀ = p₀ := by simp [G, p₀, hχ₀]
  let H := hG.localInverse hd (by simp)
  have hH : ContDiffAt ℝ ∞ H p₀ := by
    have hh := hG.to_localInverse hd (by simp)
    rwa [hbase] at hh
  have hH₀ : H p₀ = p₀ := by
    have hh := hG.localInverse_apply_image hd (by simp)
    rw [hbase] at hh
    exact hh
  have hleft : ∀ᶠ p in 𝓝 p₀, H (G p) = p :=
    (hG.hasStrictFDerivAt hd (by simp)).eventually_left_inverse
  have hright := (hG.hasStrictFDerivAt hd (by simp)).eventually_right_inverse
  change ∀ᶠ q in 𝓝 (G p₀), G (H q) = q at hright
  rw [hbase] at hright
  exact ⟨H, hH, hH₀, hleft, hright⟩

/-- A smooth coordinate family equal to the identity at parameter zero,
together with a field specified along that family, induces a field in the
transformed coordinates locally near each base point. The conclusion is a
germ at `(0, x₀)`. -/
theorem exists_transformedField {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    (χ : P × Vector n → Vector n) (V : P × Vector n → Vector m) (x₀ : Vector n)
    (hχ₀ : ∀ x, χ (0, x) = x)
    (hχ : ContDiffAt ℝ ∞ χ (0, x₀))
    (hV : ContDiffAt ℝ ∞ V (0, x₀)) :
    ∃ U : P × Vector n → Vector m, ContDiffAt ℝ ∞ U (0, x₀) ∧
      ∀ᶠ p : P × Vector n in 𝓝 (0, x₀), U (p.1, χ p) = V p := by
  obtain ⟨H, hH, hH₀, hleft, _⟩ := exists_jointCoordinateInverse χ x₀ hχ₀ hχ
  have hv : ContDiffAt ℝ ∞ V (H (0, x₀)) := by rwa [hH₀]
  exact ⟨V ∘ H, hv.comp (0, x₀) hH, hleft.mono fun p hp => congrArg V hp⟩

/-- The finite transformation determines the germ of the transformed field. -/
theorem transformedField_eventuallyEq
    (χ : ℝ × Vector n → Vector n) (V U₁ U₂ : ℝ × Vector n → Vector m)
    (x : Vector n) (hχ₀ : ∀ y, χ (0, y) = y) (hχ : ContDiffAt ℝ ∞ χ (0, x))
    (h₁ : ∀ᶠ p : ℝ × Vector n in 𝓝 (0, x), U₁ (p.1, χ p) = V p)
    (h₂ : ∀ᶠ p : ℝ × Vector n in 𝓝 (0, x), U₂ (p.1, χ p) = V p) :
    U₁ =ᶠ[𝓝 (0, x)] U₂ := by
  obtain ⟨H, hH, hH₀, _, hr⟩ := exists_jointCoordinateInverse χ x hχ₀ hχ
  have hc : Tendsto H (𝓝 (0, x)) (𝓝 (0, x)) := by
    have hh := hH.continuousAt
    change Tendsto H (𝓝 (0, x)) (𝓝 (H (0, x))) at hh
    rwa [hH₀] at hh
  filter_upwards [hc h₁, hc h₂, hr] with q hq₁ hq₂ hq
  change ((H q).1, χ (H q)) = q at hq
  change U₁ ((H q).1, χ (H q)) = V (H q) at hq₁
  change U₂ ((H q).1, χ (H q)) = V (H q) at hq₂
  rw [hq] at hq₁ hq₂
  exact hq₁.trans hq₂.symm

/-- The base field and its fixed-coordinate rate are independent of the
representative. These are the field inputs to the Noether current. -/
theorem baseField_and_rate_eq_of_field_germs
    (U₁ U₂ : ℝ × Vector n → Vector m)
    (hU : ∀ x : Vector n, U₁ =ᶠ[𝓝 (0, x)] U₂) :
    (fun x => U₁ (0, x)) = (fun x => U₂ (0, x)) ∧
      (fun x a => deriv (fun t : ℝ => U₁ (t, x) a) 0) =
        (fun x a => deriv (fun t : ℝ => U₂ (t, x) a) 0) := by
  constructor
  · funext x
    exact (hU x).eq_of_nhds
  · funext x a
    have hc : ContinuousAt (fun t : ℝ => (t, x)) 0 :=
      (continuous_id.prodMk continuous_const).continuousAt
    have he : (fun t : ℝ => U₁ (t, x)) =ᶠ[𝓝 0] (fun t : ℝ => U₂ (t, x)) :=
      hc (hU x)
    have ha : (fun t : ℝ => U₁ (t, x) a) =ᶠ[𝓝 0] fun t : ℝ => U₂ (t, x) a :=
      he.mono fun t ht => congrFun ht a
    exact ha.deriv_eq

/-- When the finite transformation preserves the graph of the base field
near the zero-parameter slice, the transformed field has zero rate at fixed
coordinates. The original coordinates may still move. -/
theorem fieldRate_eq_zero_of_preserves_graph
    (χ : ℝ × Vector n → Vector n) (V U : ℝ × Vector n → Vector m)
    (u : Vector n → Vector m)
    (hχ₀ : ∀ x, χ (0, x) = x) (hχ : ContDiff ℝ ∞ χ)
    (hU : ∀ x, ∀ᶠ p : ℝ × Vector n in 𝓝 (0, x), U (p.1, χ p) = V p)
    (hgraph : ∀ x, ∀ᶠ p : ℝ × Vector n in 𝓝 (0, x), V p = u (χ p)) :
    ∀ x a, deriv (fun t : ℝ => U (t, x) a) 0 = 0 := by
  have he (x : Vector n) : U =ᶠ[𝓝 (0, x)] fun p => u p.2 :=
    transformedField_eventuallyEq χ V U (fun p => u p.2) x hχ₀ hχ.contDiffAt
      (hU x) ((hgraph x).mono fun _ hp => hp.symm)
  have hr := (baseField_and_rate_eq_of_field_germs U (fun p => u p.2) he).2
  intro x a
  simpa only [deriv_const] using congrFun (congrFun hr x) a

/-- Local graph preservation from a one-parameter action law near each time. -/
theorem transformedField_eq_base_of_zero_rate_localAction
    (A : ℝ → (Vector n × Vector m) → (Vector n × Vector m))
    (χ : ℝ × Vector n → Vector n) (U : ℝ × Vector n → Vector m)
    (I : Set ℝ) (hI : IsOpen I) (hIc : IsPreconnected I) (h0 : 0 ∈ I)
    (hadd : ∀ r ∈ I, ∀ z, ∀ᶠ s : ℝ in 𝓝 0, A (r + s) z = A r (A s z))
    (hA : ∀ r ∈ I, Differentiable ℝ (A r))
    (hχ : ∀ t ∈ I, ∀ x, DifferentiableAt ℝ χ (t, x))
    (hU : ∀ t ∈ I, ∀ x, DifferentiableAt ℝ U (t, x))
    (hχ₀ : ∀ x, χ (0, x) = x)
    (hgraph : ∀ t ∈ I, ∀ x, A t (x, U (0, x)) = (χ (t, x), U (t, χ (t, x))))
    (hsurj : ∀ t ∈ I, Function.Surjective (fun x => χ (t, x)))
    (hz : ∀ x, fderiv ℝ U (0, x) (1, 0) = 0) :
    ∀ t ∈ I, ∀ y, U (t, y) = U (0, y) := by
  let g (x : Vector n) := (x, U (0, x))
  have hD (x : Vector n) (r : ℝ) (hrI : r ∈ I) :
      HasDerivAt (fun s : ℝ => χ (r + s, x))
        (fderiv ℝ χ (r, x) (1, 0)) 0 := by
    have hp : HasDerivAt (fun s : ℝ => (r + s, x)) (1, 0) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).const_add r).prodMk
        (hasDerivAt_const (0 : ℝ) x))
    exact (hχ r hrI x).hasFDerivAt.comp_hasDerivAt_of_eq 0 hp (by simp)
  have hr (r : ℝ) (hrI : r ∈ I) (x : Vector n) :
      fderiv ℝ U (r, χ (r, x)) (1, 0) = 0 := by
    let ξ := fderiv ℝ χ (0, x) (1, 0)
    let η := fderiv ℝ χ (r, x) (1, 0)
    have hc : HasDerivAt (fun s : ℝ => χ (s, x)) ξ 0 := by
      simpa only [zero_add] using hD x 0 h0
    have hsplit (a : Vector n) :
        fderiv ℝ U (0, x) (1, a) = fderiv ℝ U (0, x) (0, a) := by
      rw [show ((1 : ℝ), a) = (1, (0 : Vector n)) + (0, a) by simp,
        map_add, hz x, zero_add]
    have hp : HasDerivAt (fun s : ℝ => A s (g x))
        (ξ, fderiv ℝ U (0, x) (0, ξ)) 0 := by
      have hh : HasDerivAt (fun s : ℝ => U (s, χ (s, x)))
          (fderiv ℝ U (0, x) (1, ξ)) 0 :=
        (hU 0 h0 x).hasFDerivAt.comp_hasDerivAt_of_eq 0
          ((hasDerivAt_id 0).prodMk hc) (by rw [hχ₀])
      rw [hsplit] at hh
      apply (hc.prodMk hh).congr_of_eventuallyEq
      filter_upwards [hI.mem_nhds h0] with s hs
      exact hgraph s hs x
    have hq : HasDerivAt (fun s : ℝ => g (χ (s, x)))
        (ξ, fderiv ℝ U (0, x) (0, ξ)) 0 := by
      have hh : HasDerivAt (fun s : ℝ => U (0, χ (s, x)))
          (fderiv ℝ U (0, x) (0, ξ)) 0 :=
        (hU 0 h0 x).hasFDerivAt.comp_hasDerivAt_of_eq 0
          ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk hc) (by rw [hχ₀])
      exact hc.prodMk hh
    have h₁ : HasDerivAt (fun s => A r (A s (g x)))
        (fderiv ℝ (A r) (g x) (ξ, fderiv ℝ U (0, x) (0, ξ))) 0 :=
      (hA r hrI (g x)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hp (by simp [g, hgraph 0 h0, hχ₀])
    have h₂ : HasDerivAt (fun s => A r (g (χ (s, x))))
        (fderiv ℝ (A r) (g x) (ξ, fderiv ℝ U (0, x) (0, ξ))) 0 :=
      (hA r hrI (g x)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hq (by rw [hχ₀])
    have h₁' : HasDerivAt (fun s => (χ (r + s, x), U (r + s, χ (r + s, x))))
        (fderiv ℝ (A r) (g x) (ξ, fderiv ℝ U (0, x) (0, ξ))) 0 := by
      apply h₁.congr_of_eventuallyEq
      have hshift : ∀ᶠ s : ℝ in 𝓝 0, r + s ∈ I := by
        have hc : ContinuousAt (fun s : ℝ => r + s) 0 :=
          (continuous_const.add continuous_id).continuousAt
        apply hc
        simpa only [add_zero] using hI.mem_nhds hrI
      filter_upwards [hshift, hadd r hrI (g x)] with s hs ha
      exact (hgraph (r + s) hs x).symm.trans ha
    have h₂' : HasDerivAt (fun s => (χ (r, χ (s, x)), U (r, χ (r, χ (s, x)))))
        (fderiv ℝ (A r) (g x) (ξ, fderiv ℝ U (0, x) (0, ξ))) 0 := by
      simp_rw [g, hgraph r hrI] at h₂
      exact h₂
    let κ := (fderiv ℝ (A r) (g x) (ξ, fderiv ℝ U (0, x) (0, ξ))).1
    have h₂fst : HasDerivAt (fun s => χ (r, χ (s, x))) κ 0 :=
      (ContinuousLinearMap.fst ℝ (Vector n) (Vector m)).hasFDerivAt.comp_hasDerivAt 0 h₂'
    have heκ : κ = η := by
      have hh := (ContinuousLinearMap.fst ℝ (Vector n) (Vector m)).hasFDerivAt.comp_hasDerivAt 0 h₁'
      exact hh.unique (hD x r hrI)
    have hs₁ : HasDerivAt (fun s => U (r + s, χ (r + s, x)))
        (fderiv ℝ U (r, χ (r, x)) (1, η)) 0 :=
      (hU r hrI (χ (r, x))).hasFDerivAt.comp_hasDerivAt_of_eq 0
        (((hasDerivAt_id (0 : ℝ)).const_add r).prodMk (hD x r hrI)) (by simp)
    have hs₂ : HasDerivAt (fun s => U (r, χ (r, χ (s, x))))
        (fderiv ℝ U (r, χ (r, x)) (0, η)) 0 :=
      (hU r hrI (χ (r, x))).hasFDerivAt.comp_hasDerivAt_of_eq 0
        ((hasDerivAt_const (0 : ℝ) r).prodMk (h₂fst.congr_deriv heκ)) (by rw [hχ₀])
    have ht₁ := (ContinuousLinearMap.snd ℝ (Vector n) (Vector m)).hasFDerivAt.comp_hasDerivAt 0 h₁'
    have ht₂ := (ContinuousLinearMap.snd ℝ (Vector n) (Vector m)).hasFDerivAt.comp_hasDerivAt 0 h₂'
    have he := (hs₁.unique ht₁).trans (ht₂.unique hs₂)
    rw [show ((1 : ℝ), η) = (1, (0 : Vector n)) + (0, η) by simp, map_add] at he
    exact add_right_cancel (he.trans (zero_add _).symm)
  intro t ht y
  have hz' (r : ℝ) (hrI : r ∈ I) : fderiv ℝ U (r, y) (1, 0) = 0 := by
    obtain ⟨x, rfl⟩ := hsurj r hrI y
    exact hr r hrI x
  have hd (r : ℝ) (hrI : r ∈ I) : HasDerivAt (fun s => U (s, y)) 0 r := by
    rw [← hz' r hrI]
    exact (hU r hrI y).hasFDerivAt.comp_hasDerivAt r
      ((hasDerivAt_id r).prodMk (hasDerivAt_const r y))
  exact hI.is_const_of_deriv_eq_zero hIc (fun r h => (hd r h).differentiableAt.differentiableWithinAt)
    (fun r h => (hd r h).deriv) ht h0

/-- For a globally represented smooth additive action on coordinate-field
pairs, zero fixed-coordinate rate at the identity implies that the fields on
the whole orbit are equal. The coordinate slices must cover the target space. -/
theorem transformedField_eq_base_of_zero_rate_additiveAction
    (A : ℝ → (Vector n × Vector m) → (Vector n × Vector m))
    (χ : ℝ × Vector n → Vector n) (U : ℝ × Vector n → Vector m)
    (hadd : ∀ r s z, A (r + s) z = A r (A s z))
    (hA : ∀ r, Differentiable ℝ (A r))
    (hχ : Differentiable ℝ χ) (hU : Differentiable ℝ U)
    (hχ₀ : ∀ x, χ (0, x) = x)
    (hgraph : ∀ t x, A t (x, U (0, x)) = (χ (t, x), U (t, χ (t, x))))
    (hsurj : ∀ t, Function.Surjective (fun x => χ (t, x)))
    (hz : ∀ x, fderiv ℝ U (0, x) (1, 0) = 0) :
    ∀ t y, U (t, y) = U (0, y) := by
  intro t y
  exact transformedField_eq_base_of_zero_rate_localAction A χ U univ isOpen_univ
    isPreconnected_univ (mem_univ _) (fun r _ z => Eventually.of_forall fun s => hadd r s z)
    (fun r _ => hA r) (fun r _ x => hχ (r, x)) (fun r _ x => hU (r, x)) hχ₀ (fun r _ => hgraph r) (fun r _ => hsurj r) hz
    t (mem_univ _) y

/-- Moving compact-domain actions agree for field representatives that agree
near the zero-parameter slice. -/
theorem movingAction_eventuallyEq_of_field_germs {ι : Type*}
    (χ : ℝ × Vector n → Vector n) (U₁ U₂ : ℝ × Vector n → Vector m)
    (L : Vector n × (ι → ℝ) → ℝ) (owner : ι → Fin m) (dirs : ι → List (Fin n))
    (K : Set (Vector n)) (hK : IsCompact K)
    (hχ₀ : ∀ x, χ (0, x) = x) (hχ : Continuous χ)
    (hU : ∀ x ∈ K, U₁ =ᶠ[𝓝 (0, x)] U₂) :
    let W (U : ℝ × Vector n → Vector m) (t : ℝ) (y : Vector n) :=
      L (y, fun i => iteratedPartial (dirs i) (fun z => U (t, z) (owner i)) y)
    (fun t => ∫ y in (fun x => χ (t, x)) '' K, W U₁ t y) =ᶠ[𝓝 0]
      fun t => ∫ y in (fun x => χ (t, x)) '' K, W U₂ t y := by
  intro W
  let P (p : ℝ × Vector n) := (p.1, χ p)
  have hP : Continuous P := continuous_fst.prodMk hχ
  have he : ∀ x ∈ K, ∀ᶠ p : ℝ × Vector n in 𝓝 (0, x),
      W U₁ p.1 (χ p) = W U₂ p.1 (χ p) := by
    intro x hx
    have ht : Tendsto P (𝓝 (0, x)) (𝓝 (0, x)) := by
      have hc := hP.continuousAt (x := (0, x))
      change Tendsto P (𝓝 (0, x)) (𝓝 ((0 : ℝ), χ (0, x))) at hc
      rwa [hχ₀] at hc
    filter_upwards [ht ((hU x hx).eventuallyEq_nhds)] with p hp
    change U₁ =ᶠ[𝓝 (p.1, χ p)] U₂ at hp
    apply congrArg (fun z => L (χ p, z))
    funext i
    have hc : ContinuousAt (fun y : Vector n => (p.1, y)) (χ p) :=
      (continuous_const.prodMk continuous_id).continuousAt
    have heq : (fun y => U₁ (p.1, y) (owner i)) =ᶠ[𝓝 (χ p)]
        fun y => U₂ (p.1, y) (owner i) := by
      have hh : (fun y => U₁ (p.1, y)) =ᶠ[𝓝 (χ p)] fun y => U₂ (p.1, y) := hc hp
      exact hh.mono fun y hy => congrFun hy (owner i)
    exact (iteratedPartial_eq_of_eventuallyEq (dirs i) heq).eq_of_nhds
  have hh := hK.eventually_forall_of_forall_eventually
    (P := fun t x => W U₁ t (χ (t, x)) = W U₂ t (χ (t, x))) he
  filter_upwards [hh] with t ht
  apply MeasureTheory.setIntegral_congr_fun
  · exact (hK.image (hχ.comp (continuous_const.prodMk continuous_id))).measurableSet
  · rintro y ⟨x, hx, rfl⟩
    exact ht x hx

/-- A field constructed from a finite coordinate map has Noether's
fixed-coordinate rate. Both generators are derivatives of the input family. -/
theorem exists_transformedField_with_rate
    (χ : ℝ × Vector n → Vector n) (V : ℝ × Vector n → Vector m) (x₀ : Vector n)
    (hχ₀ : ∀ x, χ (0, x) = x)
    (hχ : ContDiffAt ℝ ∞ χ (0, x₀))
    (hV : ContDiffAt ℝ ∞ V (0, x₀)) :
    ∃ U : ℝ × Vector n → Vector m, ContDiffAt ℝ ∞ U (0, x₀) ∧
      (∀ᶠ p : ℝ × Vector n in 𝓝 (0, x₀), U (p.1, χ p) = V p) ∧
      fderiv ℝ U (0, x₀) (1, 0) =
        fderiv ℝ V (0, x₀) (1, 0) -
          fderiv ℝ (fun y => V (0, y)) x₀ (fderiv ℝ χ (0, x₀) (1, 0)) := by
  obtain ⟨U, hU, he⟩ := exists_transformedField χ V x₀ hχ₀ hχ hV
  refine ⟨U, hU, he, ?_⟩
  have hpath := (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const 0 x₀)
  have hχrate := (hχ.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 hpath
  have hVrate := (hV.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 hpath
  have he₁ : ∀ᶠ ε : ℝ in 𝓝 0, U (ε, χ (ε, x₀)) = V (ε, x₀) :=
    (continuous_id.prodMk continuous_const).continuousAt (x := (0 : ℝ)) he
  have hUrate := HasDerivAt.congr_of_eventuallyEq hVrate he₁
  have h := fixedCoordinateRate_of_movingField U (fun ε x => χ (ε, x)) x₀
    _ _ (hχ₀ x₀) hχrate (hU.differentiableAt (by simp)) hUrate
  have he₀ : (fun y => U (0, y)) =ᶠ[𝓝 x₀] fun y => V (0, y) := by
    have hh := (continuous_const.prodMk continuous_id).continuousAt (x := x₀) he
    filter_upwards [hh] with y hy
    change U (0, χ (0, y)) = V (0, y) at hy
    rwa [hχ₀] at hy
  rw [he₀.fderiv_eq] at h
  exact h

/-- A smooth coordinate family based at the identity is injective on a
fixed compact set for all sufficiently small parameters. One parameter
neighborhood works for the whole set. -/
theorem eventually_injOn_coordinateFamily {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    (χ : P × Vector n → Vector n) (K : Set (Vector n)) (hK : IsCompact K)
    (hχ₀ : ∀ x, χ (0, x) = x)
    (hχ : ∀ x ∈ K, ContDiffAt ℝ ∞ χ (0, x)) :
    ∀ᶠ ε : P in 𝓝 0, InjOn (fun x => χ (ε, x)) K := by
  have hloc : ∀ a ∈ K ×ˢ K, ∀ᶠ p : P × (Vector n × Vector n) in 𝓝 (0, a),
      χ (p.1, p.2.1) = χ (p.1, p.2.2) → p.2.1 = p.2.2 := by
    intro ⟨x, y⟩ ha
    let left (p : P × (Vector n × Vector n)) : P × Vector n := (p.1, p.2.1)
    let right (p : P × (Vector n × Vector n)) : P × Vector n := (p.1, p.2.2)
    have hl : Continuous left := continuous_fst.prodMk (continuous_fst.comp continuous_snd)
    have hr : Continuous right := continuous_fst.prodMk (continuous_snd.comp continuous_snd)
    by_cases hxy : x = y
    · subst y
      obtain ⟨I, _, hI⟩ := exists_transformedField χ Prod.snd x hχ₀
        (hχ x ha.1) contDiffAt_snd
      have hleft := hl.continuousAt (x := (0, (x, x))) hI
      have hright := hr.continuousAt (x := (0, (x, x))) hI
      filter_upwards [hleft, hright] with p hp hq hpq
      change I (p.1, χ (p.1, p.2.1)) = p.2.1 at hp
      change I (p.1, χ (p.1, p.2.2)) = p.2.2 at hq
      rw [hpq] at hp
      exact hp.symm.trans hq
    · have hlbase : ContinuousAt χ (left (0, (x, y))) := (hχ x ha.1).continuousAt
      have hrbase : ContinuousAt χ (right (0, (x, y))) := (hχ y ha.2).continuousAt
      have hlχ : ContinuousAt (χ ∘ left) (0, (x, y)) := hlbase.comp hl.continuousAt
      have hrχ : ContinuousAt (χ ∘ right) (0, (x, y)) := hrbase.comp hr.continuousAt
      have hne : (χ ∘ left) (0, (x, y)) ≠ (χ ∘ right) (0, (x, y)) := by
        simpa [left, right, hχ₀] using hxy
      filter_upwards [(hlχ.ne_iff_eventually_ne hrχ).mp hne] with p hp hpq
      exact (hp hpq).elim
  have h := (hK.prod hK).eventually_forall_of_forall_eventually
    (x₀ := (0 : P)) (P := fun ε (a : Vector n × Vector n) =>
      χ (ε, a.1) = χ (ε, a.2) → a.1 = a.2) hloc
  filter_upwards [h] with ε hε x hx y hy hxy
  exact hε (x, y) ⟨hx, hy⟩ hxy

/-- A jointly smooth coordinate family based at the identity has, uniformly
on a fixed compact set for small parameters, the injectivity and positive
Jacobian needed for the moving-action change of variables. -/
theorem eventually_coordinateFamily_changeOfVariables_at_zero
    (χ : ℝ × Vector n → Vector n) (K : Set (Vector n)) (hK : IsCompact K)
    (hχ₀ : ∀ x, χ (0, x) = x) (hχ : ∀ x, ContDiffAt ℝ ∞ χ (0, x)) :
    ∀ᶠ ε : ℝ in 𝓝 0, InjOn (fun x => χ (ε, x)) K ∧
      ∀ x ∈ K, DifferentiableAt ℝ (fun y => χ (ε, y)) x ∧
        0 < (fderiv ℝ (fun y => χ (ε, y)) x).det := by
  let S := ContinuousLinearMap.inr ℝ ℝ (Vector n)
  let D (p : ℝ × Vector n) := (fderiv ℝ χ p).comp S
  have hd (p : ℝ × Vector n) (hp : DifferentiableAt ℝ χ p) :
      HasFDerivAt (fun y => χ (p.1, y)) (D p) p.2 :=
    hp.hasFDerivAt.comp p.2
      ((hasFDerivAt_const (𝕜 := ℝ) p.1 p.2).prodMk (hasFDerivAt_id p.2))
  have hl : ∀ x ∈ K, ∀ᶠ p : ℝ × Vector n in 𝓝 (0, x),
      DifferentiableAt ℝ χ p ∧ 0 < (D p).det := by
    intro x _
    have hc : ContinuousAt (fun p => (D p).det) (0, x) :=
      ContinuousLinearMap.continuous_det.continuousAt.comp
        (((hχ x).continuousAt_fderiv (by simp)).clm_comp continuousAt_const)
    have hdx := hd (0, x) ((hχ x).differentiableAt (by simp))
    have hi : (fun y => χ (0, y)) = id := funext hχ₀
    rw [hi] at hdx
    have he : D (0, x) = ContinuousLinearMap.id ℝ (Vector n) :=
      hdx.unique (hasFDerivAt_id x)
    have hp := hc (isOpen_Ioi.mem_nhds (show 0 < (D (0, x)).det by
      rw [he]
      change 0 < (LinearMap.id : Vector n →ₗ[ℝ] Vector n).det
      rw [LinearMap.det_id]
      exact zero_lt_one))
    have hs := ((hχ x).of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp)
    filter_upwards [hs, hp] with p hs hp
    exact ⟨hs.differentiableAt (by simp), hp⟩
  have hpos := hK.eventually_forall_of_forall_eventually
    (x₀ := (0 : ℝ)) (P := fun ε x => DifferentiableAt ℝ χ (ε, x) ∧ 0 < (D (ε, x)).det) hl
  filter_upwards [eventually_injOn_coordinateFamily χ K hK hχ₀ (fun x _ => hχ x),
    hpos] with ε hinj hε
  exact ⟨hinj, fun x hx => ⟨(hd (ε, x) (hε x hx).1).differentiableAt, by
    rw [(hd (ε, x) (hε x hx).1).fderiv]
    exact (hε x hx).2⟩⟩

theorem eventually_coordinateFamily_changeOfVariables
    (χ : ℝ × Vector n → Vector n) (K : Set (Vector n)) (hK : IsCompact K)
    (hχ₀ : ∀ x, χ (0, x) = x) (hχ : ContDiff ℝ ∞ χ) :
    ∀ᶠ ε : ℝ in 𝓝 0, InjOn (fun x => χ (ε, x)) K ∧
      ∀ x ∈ K, DifferentiableAt ℝ (fun y => χ (ε, y)) x ∧
        0 < (fderiv ℝ (fun y => χ (ε, y)) x).det :=
  eventually_coordinateFamily_changeOfVariables_at_zero χ K hK hχ₀ (fun _ => hχ.contDiffAt)

/-- A single representative agrees with the finite transformation as a germ
at every point of the zero-parameter slice. Its inverse is selected on a
source where displacements are small and nearby points cannot collide. -/
theorem exists_transformedField_along_zero_of_localSmoothness {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    (χ : P × Vector n → Vector n) (V : P × Vector n → Vector m)
    (hχ₀ : ∀ x, χ (0, x) = x)
    (hχ : ∀ x, ContDiffAt ℝ ∞ χ (0, x)) (hV : ∀ x, ContDiffAt ℝ ∞ V (0, x)) :
    ∃ U : P × Vector n → Vector m,
      ∀ x : Vector n, ContDiffAt ℝ ∞ U (0, x) ∧
        ∀ᶠ p : P × Vector n in 𝓝 (0, x), U (p.1, χ p) = V p := by
  let G (p : P × Vector n) := (p.1, χ p)
  let S := {p : P × Vector n | dist (χ p) p.2 < 1 ∧
    InjOn (fun y => χ (p.1, y)) (Metric.closedBall p.2 2)}
  have hS (x : Vector n) : S ∈ 𝓝 (0, x) := by
    have hdisp : ContinuousAt (fun p : P × Vector n => dist (χ p) p.2) (0, x) :=
      (hχ x).continuousAt.dist continuous_snd.continuousAt
    have hsmall : ∀ᶠ p in 𝓝 (0, x), dist (χ p) p.2 < 1 :=
      hdisp (isOpen_Iio.mem_nhds (by simp [hχ₀]))
    have hsp : ∀ᶠ p : P × Vector n in 𝓝 (0, x), dist p.2 x < 1 :=
      (continuous_snd.continuousAt (x := ((0 : P), x))) (Metric.ball_mem_nhds x zero_lt_one)
    have hi := eventually_injOn_coordinateFamily χ (Metric.closedBall x 3)
      (isCompact_closedBall x 3) hχ₀ (fun y _ => hχ y)
    have ht := continuous_fst.continuousAt (x := ((0 : P), x)) hi
    filter_upwards [hsmall, hsp, ht] with p hp hpx hpinj
    refine ⟨hp, hpinj.mono ?_⟩
    intro y hy
    apply Metric.mem_closedBall.mpr
    have hy' := Metric.mem_closedBall.mp hy
    linarith [dist_triangle y p.2 x]
  have hG : InjOn G S := by
    intro p hp q hq he
    have hε : p.1 = q.1 := congrArg (fun z => z.1) (show G p = G q from he)
    have hy : χ p = χ q := congrArg Prod.snd he
    have hp' : dist (χ p) p.2 < 1 := hp.1
    have hq' : dist (χ p) q.2 < 1 := hy.symm ▸ hq.1
    have hdist : dist q.2 p.2 ≤ 2 := by
      have ht := dist_triangle q.2 (χ p) p.2
      rw [dist_comm q.2 (χ p)] at ht
      linarith
    have hf : χ (p.1, p.2) = χ (p.1, q.2) := by
      rw [hε]
      exact (congrArg χ (Prod.ext hε rfl : (p.1, p.2) = (q.1, p.2))).symm.trans hy
    have hsame := hp.2 (Metric.mem_closedBall_self (by norm_num))
      (Metric.mem_closedBall.mpr hdist) hf
    exact Prod.ext hε hsame
  let U := V ∘ Function.invFunOn G S
  have hleft (p : P × Vector n) (hp : p ∈ S) : U (G p) = V p :=
    congrArg V (hG.leftInvOn_invFunOn hp)
  refine ⟨U, fun x => ⟨?_, (show ∀ᶠ p in 𝓝 (0, x), p ∈ S from hS x).mono
    fun p hp => hleft p hp⟩⟩
  obtain ⟨H, hH, hH₀, _, hright⟩ := exists_jointCoordinateInverse χ x hχ₀ (hχ x)
  have hHS : ∀ᶠ q in 𝓝 (0, x), H q ∈ S := by
    apply hH.continuousAt
    rw [hH₀]
    exact hS x
  have hVH : ContDiffAt ℝ ∞ V (H (0, x)) := by rw [hH₀]; exact hV x
  apply (hVH.comp (0, x) hH).congr_of_eventuallyEq
  filter_upwards [hHS, hright] with q hq he
  change G (H q) = q at he
  calc
    U q = U (G (H q)) := congrArg U he.symm
    _ = V (H q) := hleft (H q) hq

theorem exists_transformedField_along_zero {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    (χ : P × Vector n → Vector n) (V : P × Vector n → Vector m)
    (hχ₀ : ∀ x, χ (0, x) = x)
    (hχ : ContDiff ℝ ∞ χ) (hV : ContDiff ℝ ∞ V) :
    ∃ U : P × Vector n → Vector m,
      ∀ x : Vector n, ContDiffAt ℝ ∞ U (0, x) ∧
        ∀ᶠ p : P × Vector n in 𝓝 (0, x), U (p.1, χ p) = V p :=
  exists_transformedField_along_zero_of_localSmoothness χ V hχ₀
    (fun _ => hχ.contDiffAt) (fun _ => hV.contDiffAt)

/-- One transformed field works on the entire compact set for small parameters.
For each finite derivative order the regularity holds uniformly in the parameter. -/
theorem exists_transformedField_near_compact
    (χ : ℝ × Vector n → Vector n) (V : ℝ × Vector n → Vector m)
    (K : Set (Vector n)) (hK : IsCompact K)
    (hχ₀ : ∀ x, χ (0, x) = x)
    (hχ : ContDiff ℝ ∞ χ) (hV : ContDiff ℝ ∞ V) :
    ∃ U : ℝ × Vector n → Vector m,
      (∀ x ∈ K, ContDiffAt ℝ ∞ U (0, x)) ∧
      (∀ᶠ ε in 𝓝 (0 : ℝ), ∀ x ∈ K, U (ε, χ (ε, x)) = V (ε, x)) ∧
      ∀ k : ℕ, ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ x ∈ K,
        ContDiffAt ℝ k U (ε, χ (ε, x)) := by
  obtain ⟨U, hU⟩ := exists_transformedField_along_zero χ V hχ₀ hχ hV
  let G (p : ℝ × Vector n) := (p.1, χ p)
  refine ⟨U, fun x _ => (hU x).1, ?_, ?_⟩
  · exact hK.eventually_forall_of_forall_eventually fun x _ => (hU x).2
  · intro k
    apply hK.eventually_forall_of_forall_eventually
    intro x hx
    have h := ((hU x).1.of_le (show (k : WithTop ℕ∞) ≤ ∞ by simp)).eventually
      (by simp)
    have hG₀ : G (0, x) = (0, x) := by simp [G, hχ₀]
    have hc : ContinuousAt G (0, x) := continuous_fst.continuousAt.prodMk hχ.continuous.continuousAt
    rw [← hG₀] at h
    exact hc h

/-- At the identity the spatial Jacobian rate of a jointly smooth
coordinate family is the divergence of its parameter generator. -/
theorem hasDerivAt_coordinateFamily_jacobian_at_zero
    (χ : ℝ × Vector n → Vector n) (x : Vector n)
    (hχ₀ : ∀ y, χ (0, y) = y) (hχ : ContDiffAt ℝ ∞ χ (0, x)) :
    HasDerivAt (fun ε : ℝ => (fderiv ℝ (fun y => χ (ε, y)) x).det)
      (coordinateDivergence (fun y i => deriv (fun ε => χ (ε, y) i) 0) x) 0 := by
  let ξ (y : Vector n) (i : Fin n) := deriv (fun ε => χ (ε, y) i) 0
  let A (ε : ℝ) := fieldGradient (fun y => χ (ε, y)) x
  let B := fieldGradient ξ x
  have hχi (i : Fin n) : ContDiffAt ℝ ∞ (fun p => χ p i) (0, x) :=
    contDiffAt_pi.mp hχ i
  have hA : HasDerivAt A B 0 := hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j =>
    hasDerivAt_iteratedPartial_family_at [j] (fun p => χ p i) 0 x (hχi i)
  let detArray (M : Fin n → Fin n → ℝ) := (Matrix.of M).det
  have hdet : Differentiable ℝ detArray := by
    unfold detArray
    simp only [Matrix.det_apply', Matrix.of_apply]
    fun_prop
  have hA₀ : Matrix.of (A 0) = (1 : Matrix (Fin n) (Fin n) ℝ) := by
    have he : (fun y => χ (0, y)) = id := funext hχ₀
    ext i j
    change fieldGradient (fun y => χ (0, y)) x i j = _
    rw [he]
    simp [fieldGradient, partial_coord, Matrix.one_apply, Pi.single_apply]
  have hlin : HasDerivAt (fun ε : ℝ => A 0 + ε • B) B 0 :=
    (((hasDerivAt_id (0 : ℝ)).smul_const B).const_add (A 0)).congr_deriv (one_smul ℝ B)
  have h₁ := (hdet (A 0)).hasFDerivAt.comp_hasDerivAt 0 hA
  have h₂ := (hdet (A 0)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hlin (by simp)
  have he : (fun ε : ℝ => detArray (A 0 + ε • B)) =
      fun ε => Matrix.det ((1 : Matrix (Fin n) (Fin n) ℝ) + ε • Matrix.of B) := by
    funext ε
    change Matrix.det (Matrix.of (A 0 + ε • B)) = _
    congr 1
    rw [← hA₀]
    rfl
  have htrace : (Matrix.of B).trace = coordinateDivergence ξ x := rfl
  have hlinDet := hasDerivAt_det_one_add_smul (Matrix.of B)
  rw [htrace, ← he] at hlinDet
  have hrate := h₂.unique hlinDet
  rw [hrate] at h₁
  have hdetEq : (fun ε : ℝ => (fderiv ℝ (fun y => χ (ε, y)) x).det) =ᶠ[𝓝 0]
      fun ε => detArray (A ε) := by
    have hc : ContinuousAt (fun ε : ℝ => (ε, x)) 0 :=
      continuousAt_id.prodMk continuousAt_const
    have hs : ∀ᶠ ε : ℝ in 𝓝 0, ContDiffAt ℝ 1 χ (ε, x) :=
      hc ((hχ.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp))
    filter_upwards [hs] with ε hs
    change (fderiv ℝ (fun y => χ (ε, y)) x).toLinearMap.det = _
    rw [← LinearMap.det_toMatrix']
    congr 1
    have hd : DifferentiableAt ℝ (fun y => χ (ε, y)) x :=
      (hs.differentiableAt (by simp)).comp x
        ((hasFDerivAt_const (𝕜 := ℝ) ε x).prodMk (hasFDerivAt_id x)).differentiableAt
    ext i j
    rw [LinearMap.toMatrix'_apply]
    change (fderiv ℝ (fun y => χ (ε, y)) x (Pi.single j 1)) i =
      partialDeriv (fun y => χ (ε, y) i) j x
    rw [partialDeriv, fderiv_apply hd]
    rfl
  exact h₁.congr_of_eventuallyEq hdetEq

theorem hasDerivAt_coordinateFamily_jacobian
    (χ : ℝ × Vector n → Vector n) (x : Vector n)
    (hχ₀ : ∀ y, χ (0, y) = y) (hχ : ContDiff ℝ ∞ χ) :
    HasDerivAt (fun ε : ℝ => (fderiv ℝ (fun y => χ (ε, y)) x).det)
      (coordinateDivergence (fun y i => deriv (fun ε => χ (ε, y) i) 0) x) 0 :=
  hasDerivAt_coordinateFamily_jacobian_at_zero χ x hχ₀ hχ.contDiffAt

/-- Equation (11) for a smooth coordinate family. The coordinate velocity,
Jacobian rate, and compact-domain change-of-variables conditions follow
from the family itself. -/
theorem local_density_invariance_of_coordinateFamily_germ
    (χ : ℝ × Vector n → Vector n) (W : ℝ × Vector n → ℝ)
    (hχ₀ : ∀ x, χ (0, x) = x) (hχ : ∀ x, ContDiffAt ℝ ∞ χ (0, x)) (hW : ∀ x, ContDiffAt ℝ 1 W (0, x))
    (hinv : ∀ c r, ∀ᶠ ε : ℝ in 𝓝 0,
      (∫ y in (fun x => χ (ε, x)) '' Metric.closedBall c r, W (ε, y)) =
        ∫ y in (fun x => χ (0, x)) '' Metric.closedBall c r, W (0, y)) :
    ∀ x, fderiv ℝ W (0, x) (1, 0) +
      coordinateDivergence (fun y => W (0, y) • fderiv ℝ χ (0, y) (1, 0)) x = 0 := by
  let ξ (x : Vector n) := fderiv ℝ χ (0, x) (1, 0)
  let J (ε : ℝ) (x : Vector n) := (fderiv ℝ (fun y => χ (ε, y)) x).det
  have hχrate (x : Vector n) : HasDerivAt (fun ε => χ (ε, x)) (ξ x) 0 :=
    ((hχ x).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0
      ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const 0 x))
  have hξeq : (fun y i => deriv (fun ε => χ (ε, y) i) 0) = ξ := by
    funext y i
    exact (hasDerivAt_pi.mp (hχrate y) i).deriv
  have hJrate (x : Vector n) : HasDerivAt (fun ε => J ε x) (coordinateDivergence ξ x) 0 := by
    rw [← hξeq]
    exact hasDerivAt_coordinateFamily_jacobian_at_zero χ x hχ₀ (hχ x)
  have hJ₀ (x : Vector n) : J 0 x = 1 := by
    change (fderiv ℝ (fun y => χ (0, y)) x).det = 1
    rw [show (fun y => χ (0, y)) = id from funext hχ₀, fderiv_id]
    exact LinearMap.det_id
  have hξsmooth : ContDiff ℝ ∞ ξ := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    exact (((hχ x).fderiv_right (by simp)).comp x
      (contDiffAt_const.prodMk contDiffAt_id)).clm_apply contDiffAt_const
  have hW₀ : Differentiable ℝ (fun y => W (0, y)) :=
    fun x => ((hW x).comp x (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
  have hξ (j : Fin n) : Differentiable ℝ (fun y => ξ y j) :=
    (contDiff_pi.mp hξsmooth j).differentiable (by simp)
  let M (p : ℝ × Vector n) (i j : Fin n) :=
    (fderiv ℝ χ p (0, Pi.single j 1)) i
  have heJ (p : ℝ × Vector n) (hp : DifferentiableAt ℝ χ p) : J p.1 p.2 = (Matrix.of (M p)).det := by
    have hd := hp.hasFDerivAt.comp p.2
      ((hasFDerivAt_const (𝕜 := ℝ) p.1 p.2).prodMk (hasFDerivAt_id p.2))
    change (fderiv ℝ (fun y => χ (p.1, y)) p.2).toLinearMap.det = _
    rw [← LinearMap.det_toMatrix']
    change (LinearMap.toMatrix' (fderiv ℝ (χ ∘ fun y => (p.1, id y)) p.2).toLinearMap).det = _
    rw [hd.fderiv]
    congr 1
  have hJs (x : Vector n) : ContDiffAt ℝ 1 (fun p : ℝ × Vector n => J p.1 p.2) (0, x) := by
    let detArray (a : Fin n → Fin n → ℝ) := (Matrix.of a).det
    have hd : ContDiff ℝ 1 detArray := by
      unfold detArray
      simp only [Matrix.det_apply', Matrix.of_apply]
      fun_prop
    have hm : ContDiffAt ℝ 1 M (0, x) := by
      apply contDiffAt_pi.mpr
      intro i
      apply contDiffAt_pi.mpr
      intro j
      have h := ((hχ x).fderiv_right (m := 1) (by simp)).clm_apply
        (contDiffAt_const (c := ((0 : ℝ), (Pi.single j 1 : Vector n))))
      exact (contDiff_pi.mp (contDiff_id : ContDiff ℝ 1 (id : Vector n → Vector n)) i).contDiffAt.comp
        (0, x) h
    apply (hd.contDiffAt.comp (0, x) hm).congr_of_eventuallyEq
    have hs := ((hχ x).of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp)
    filter_upwards [hs] with p hp
    exact heJ p (hp.differentiableAt (by simp))
  let F (p : ℝ × Vector n) := J p.1 p.2 * W (p.1, χ p)
  have hF (x : Vector n) : ContDiffAt ℝ 1 F (0, x) := by
    have hbase : ((0 : ℝ), χ (0, x)) = (0, x) := by rw [hχ₀]
    exact (hJs x).mul ((hbase ▸ hW x).comp (0, x)
      (contDiffAt_fst.prodMk ((hχ x).of_le (by simp))))
  let G (x : Vector n) := fderiv ℝ W (0, x) (1, 0) +
    coordinateDivergence (fun y => W (0, y) • ξ y) x
  have hG (x : Vector n) : HasDerivAt (fun ε => J ε x * W (ε, χ (ε, x))) (G x) 0 :=
    hasDerivAt_pulledBackDensity W (fun ε x => χ (ε, x)) J ξ x (hχ₀ x)
      (hχrate x) (hJ₀ x) (hJrate x) ((hW x).differentiableAt (by simp)) hW₀ hξ
  have hrate (x : Vector n) : fderiv ℝ F (0, x) (1, 0) = G x := by
    have hd : HasFDerivAt F (fderiv ℝ F (0, x)) (0, x) :=
      ((hF x).differentiableAt (by simp)).hasFDerivAt
    have hc := hd.comp_hasDerivAt 0
      ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) x))
    exact hc.unique (hG x)
  have hGc : Continuous G := by
    rw [show G = fun x => fderiv ℝ F (0, x) (1, 0) from funext fun x => (hrate x).symm]
    apply continuous_iff_continuousAt.mpr
    intro x
    exact (((hF x).continuousAt_fderiv (by simp)).comp
      (continuous_const.prodMk continuous_id).continuousAt).clm_apply continuousAt_const
  refine movingAction_local_invariance_near_zero (fun ε x => χ (ε, x))
    (fun ε y => W (ε, y)) (fun ε x => F (ε, x)) hF G hG hGc (fun c r => ?_) hinv
  filter_upwards [eventually_coordinateFamily_changeOfVariables_at_zero χ _ (isCompact_closedBall c r)
    hχ₀ hχ] with ε hε
  exact ⟨hε.1, fun x hx => ⟨(hε.2 x hx).1, (hε.2 x hx).2, rfl⟩⟩

theorem local_density_invariance_of_smooth_coordinateFamily_near_zero
    (χ : ℝ × Vector n → Vector n) (W : ℝ × Vector n → ℝ)
    (hχ₀ : ∀ x, χ (0, x) = x) (hχ : ContDiff ℝ ∞ χ) (hW : ∀ x, ContDiffAt ℝ 1 W (0, x))
    (hinv : ∀ c r, ∀ᶠ ε : ℝ in 𝓝 0,
      (∫ y in (fun x => χ (ε, x)) '' Metric.closedBall c r, W (ε, y)) =
        ∫ y in (fun x => χ (0, x)) '' Metric.closedBall c r, W (0, y)) :
    ∀ x, fderiv ℝ W (0, x) (1, 0) +
      coordinateDivergence (fun y => W (0, y) • fderiv ℝ χ (0, y) (1, 0)) x = 0 :=
  local_density_invariance_of_coordinateFamily_germ χ W hχ₀ (fun _ => hχ.contDiffAt) hW hinv

theorem local_density_invariance_of_smooth_coordinateFamily
    (χ : ℝ × Vector n → Vector n) (W : ℝ × Vector n → ℝ)
    (hχ₀ : ∀ x, χ (0, x) = x) (hχ : ContDiff ℝ ∞ χ) (hW : ContDiff ℝ 1 W)
    (hinv : ∀ c r, ∀ᶠ ε : ℝ in 𝓝 0,
      (∫ y in (fun x => χ (ε, x)) '' Metric.closedBall c r, W (ε, y)) =
        ∫ y in (fun x => χ (0, x)) '' Metric.closedBall c r, W (0, y)) :
    ∀ x, fderiv ℝ W (0, x) (1, 0) +
      coordinateDivergence (fun y => W (0, y) • fderiv ℝ χ (0, y) (1, 0)) x = 0 :=
  local_density_invariance_of_smooth_coordinateFamily_near_zero χ W hχ₀ hχ
    (fun _ => hW.contDiffAt) hinv

/-- Finite coordinate and field transformations induce the higher-order
Lagrangian density used in the moving-action proof of equation (11). -/
theorem exists_transformedField_higherOrder_action {ι : Type*} [Fintype ι]
    (χ : ℝ × Vector n → Vector n) (V : ℝ × Vector n → Vector m)
    (L : Vector n × (ι → ℝ) → ℝ) (owner : ι → Fin m) (dirs : ι → List (Fin n))
    (hχ₀ : ∀ x, χ (0, x) = x)
    (hχ : ContDiff ℝ ∞ χ) (hV : ContDiff ℝ ∞ V) (hL : ContDiff ℝ 1 L) :
    ∃ U : ℝ × Vector n → Vector m,
      (∀ x, ContDiffAt ℝ ∞ U (0, x) ∧
        ∀ᶠ p : ℝ × Vector n in 𝓝 (0, x), U (p.1, χ p) = V p) ∧
      let W (p : ℝ × Vector n) :=
        L (p.2, fun i => iteratedPartial (dirs i) (fun y => U (p.1, y) (owner i)) p.2)
      (∀ c r, ∀ᶠ ε : ℝ in 𝓝 0,
        (∫ y in (fun x => χ (ε, x)) '' Metric.closedBall c r, W (ε, y)) =
          ∫ y in (fun x => χ (0, x)) '' Metric.closedBall c r, W (0, y)) →
      ∀ x, fderiv ℝ W (0, x) (1, 0) +
        coordinateDivergence (fun y => W (0, y) • fderiv ℝ χ (0, y) (1, 0)) x = 0 := by
  obtain ⟨U, hU⟩ := exists_transformedField_along_zero χ V hχ₀ hχ hV
  refine ⟨U, hU, ?_⟩
  dsimp only
  intro hinv
  exact local_density_invariance_of_smooth_coordinateFamily_near_zero χ _ hχ₀ hχ
    (fun x => contDiffAt_higherOrderDensity_family L U owner dirs hL (0, x) (hU x).1) hinv

end LeanSolid.Noether
