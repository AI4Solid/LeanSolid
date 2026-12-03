module

public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Topology.OpenPartialHomeomorph.Continuity
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-! # Local one-parameter subgroups in Cartesian identity coordinates -/

public section

open Filter Set
open scoped ContDiff Topology Manifold

namespace LeanSolid.Noether

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- A germ of smooth associative multiplication with a local identity has a
local one-parameter subgroup in every tangent direction. The proof integrates
the left-invariant vector field and uses local ODE uniqueness. -/
theorem exists_localOneParameter_of_chartMultiplication
    (μ : E × E → E) (S : Set E) (hS : IsOpen S) (h0 : 0 ∈ S)
    (hμ : ∀ a ∈ S, ∀ b ∈ S, ContDiffAt ℝ 2 μ (a, b))
    (hleft : ∀ b ∈ S, μ (0, b) = b)
    (hright : ∀ a ∈ S, μ (a, 0) = a)
    (hassoc : ∀ a ∈ S, ∀ b ∈ S, ∀ᶠ z in 𝓝 (0 : E),
      μ (μ (a, b), z) = μ (a, μ (b, z)))
    (d : E) :
    ∃ (c : ℝ → E) (ε : ℝ), 0 < ε ∧ c 0 = 0 ∧ HasDerivAt c d 0 ∧
      (∀ t ∈ Ioo (-ε) ε, c t ∈ S ∧ DifferentiableAt ℝ c t) ∧
      ∀ r ∈ Ioo (-ε) ε, ∀ᶠ s : ℝ in 𝓝 0, c (r + s) = μ (c r, c s) := by
  let X (a : E) := fderiv ℝ μ (a, 0) (0, d)
  have hX (a : E) (ha : a ∈ S) : ContDiffAt ℝ 1 X a := by
    exact (((hμ a ha 0 h0).fderiv_right (m := 1) (by norm_num)).comp a
      (contDiffAt_id.prodMk contDiffAt_const)).clm_apply contDiffAt_const
  have hX₀ : X 0 = d := by
    have hh := ((hμ 0 h0 0 h0).differentiableAt (by simp)).hasFDerivAt.comp (0 : E)
      ((hasFDerivAt_const (𝕜 := ℝ) (0 : E) (0 : E)).prodMk (hasFDerivAt_id (0 : E)))
    have hh' : HasFDerivAt (fun b : E => μ (0, b))
        ((fderiv ℝ μ (0, 0)).comp (ContinuousLinearMap.inr ℝ E E)) 0 := hh
    have hn : ∀ᶠ b in 𝓝 (0 : E), b ∈ S := hS.mem_nhds h0
    have he : (fun b : E => μ (0, b)) =ᶠ[𝓝 (0 : E)] id := hn.mono hleft
    have hD := (hh'.congr_of_eventuallyEq he.symm).unique (hasFDerivAt_id (0 : E))
    exact congrArg (fun f : E →L[ℝ] E => f d) hD
  have htranslate (a b : E) (ha : a ∈ S) (hb : b ∈ S) (hab : μ (a, b) ∈ S) :
      fderiv ℝ μ (a, b) (0, X b) = X (μ (a, b)) := by
    let L (p : E) := μ (a, p)
    let R (p : E) := μ (b, p)
    let M (p : E) := μ (μ (a, b), p)
    have hL : HasFDerivAt L
        ((fderiv ℝ μ (a, b)).comp (ContinuousLinearMap.inr ℝ E E)) b :=
      ((hμ a ha b hb).differentiableAt (by simp)).hasFDerivAt.comp b
        ((hasFDerivAt_const (𝕜 := ℝ) a b).prodMk (hasFDerivAt_id b))
    have hR : HasFDerivAt R
        ((fderiv ℝ μ (b, 0)).comp (ContinuousLinearMap.inr ℝ E E)) 0 :=
      ((hμ b hb 0 h0).differentiableAt (by simp)).hasFDerivAt.comp (0 : E)
        ((hasFDerivAt_const (𝕜 := ℝ) b (0 : E)).prodMk (hasFDerivAt_id (0 : E)))
    have hM : HasFDerivAt M
        ((fderiv ℝ μ (μ (a, b), 0)).comp (ContinuousLinearMap.inr ℝ E E)) 0 :=
      ((hμ _ hab 0 h0).differentiableAt (by simp)).hasFDerivAt.comp (0 : E)
        ((hasFDerivAt_const (𝕜 := ℝ) (μ (a, b)) (0 : E)).prodMk (hasFDerivAt_id (0 : E)))
    have he : M =ᶠ[𝓝 (0 : E)] L ∘ R := hassoc a ha b hb
    have hL' : HasFDerivAt L
        ((fderiv ℝ μ (a, b)).comp (ContinuousLinearMap.inr ℝ E E)) (R 0) := by
      change HasFDerivAt L _ (μ (b, 0))
      rwa [hright b hb]
    have hh := hL'.comp (0 : E) hR
    have hD := hh.unique (hM.congr_of_eventuallyEq he.symm)
    exact congrArg (fun f : E →L[ℝ] E => f d) hD
  obtain ⟨c, hc₀, δ, hδ, hc⟩ :=
    (hX 0 h0).exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
  have hδ0 : (0 : ℝ) ∈ Ioo (0 - δ) (0 + δ) := by constructor <;> linarith
  have hc0 := hc 0 hδ0
  have hcS : ∀ᶠ t : ℝ in 𝓝 0, c t ∈ S := by
    apply hc0.continuousAt
    rw [hc₀]
    exact hS.mem_nhds h0
  obtain ⟨ε, hε, hnear⟩ := Metric.eventually_nhds_iff_ball.mp
    (hcS.and (isOpen_Ioo.mem_nhds hδ0 : ∀ᶠ t : ℝ in 𝓝 0, t ∈ Ioo (0 - δ) (0 + δ)))
  rw [Real.ball_eq_Ioo, zero_sub, zero_add] at hnear
  let I := Ioo (-ε) ε
  have hI0 : (0 : ℝ) ∈ I := by exact ⟨neg_lt_zero.mpr hε, hε⟩
  have hs (t : ℝ) (ht : t ∈ I) : HasDerivAt c (X (c t)) t := hc t (hnear t ht).2
  refine ⟨c, ε, hε, hc₀, ?_, fun t ht => ⟨(hnear t ht).1, (hs t ht).differentiableAt⟩, ?_⟩
  · simpa only [hc₀, hX₀] using hc0
  · intro r hr
    let a := c r
    have ha : a ∈ S := (hnear r hr).1
    let f (t : ℝ) := c (r + t)
    let g (t : ℝ) := μ (a, c t)
    have hshift : ∀ᶠ t : ℝ in 𝓝 0, r + t ∈ I := by
      have hh : ContinuousAt (fun t : ℝ => r + t) 0 :=
        (continuous_const.add continuous_id).continuousAt
      apply hh
      simpa only [add_zero] using isOpen_Ioo.mem_nhds hr
    have hf : ∀ᶠ t : ℝ in 𝓝 0, HasDerivAt f (X (f t)) t := by
      filter_upwards [hshift] with t ht
      have hh := (hs (r + t) ht).scomp t (h := fun s : ℝ => r + s)
        ((hasDerivAt_id t).const_add r)
      exact hh.congr_deriv (one_smul ℝ _)
    have hgc : ContinuousAt g 0 := by
      have hp : ContinuousAt (fun b : E => (a, b)) (0 : E) :=
        continuousAt_const.prodMk continuousAt_id
      have hm : ContinuousAt (fun b : E => μ (a, b)) 0 :=
        (hμ a ha 0 h0).continuousAt.comp hp
      exact hm.comp_of_eq hc0.continuousAt hc₀
    have hg0 : g 0 = a := by simp only [g, hc₀, hright a ha]
    have hgS : ∀ᶠ t : ℝ in 𝓝 0, g t ∈ S := by
      apply hgc
      rw [hg0]
      exact hS.mem_nhds ha
    have hg : ∀ᶠ t : ℝ in 𝓝 0, HasDerivAt g (X (g t)) t := by
      filter_upwards [isOpen_Ioo.mem_nhds hI0, hgS] with t ht hgt
      have hb := (hnear t ht).1
      have hp : HasDerivAt (fun s : ℝ => (a, c s)) (0, X (c t)) t :=
        (hasDerivAt_const t a).prodMk (hs t ht)
      have hm : HasFDerivAt μ (fderiv ℝ μ (a, c t)) (a, c t) :=
        ((hμ a ha (c t) hb).differentiableAt (by simp)).hasFDerivAt
      have hh := hm.comp_hasDerivAt_of_eq t hp rfl
      exact hh.congr_deriv (htranslate a (c t) ha hb hgt)
    obtain ⟨K, B, hB, hLip⟩ := (hX a ha).exists_lipschitzOnWith
    have hfB : ∀ᶠ t : ℝ in 𝓝 0, f t ∈ B := by
      have hh : ContinuousAt f 0 := (hf.self_of_nhds).continuousAt
      apply hh
      simpa only [f, add_zero] using hB
    have hgB : ∀ᶠ t : ℝ in 𝓝 0, g t ∈ B := by
      apply hgc
      rwa [hg0]
    exact ODE_solution_unique_of_eventually
      (v := fun _ => X) (s := fun _ => B) (K := K)
      (Eventually.of_forall fun _ => hLip) (hf.and hfB) (hg.and hgB) (by simpa [f] using hg0.symm)

/-- Construct the local subgroup in an identity chart of a group. Smoothness
is required only for multiplication in the chosen chart neighborhood.
The chart neighborhood is chosen so products of its points are still in the chart. -/
theorem exists_localOneParameter_of_groupChart {G : Type*}
    [Group G] [TopologicalSpace G] [ContinuousMul G]
    (e : OpenPartialHomeomorph E G) (S : Set E)
    (hS : IsOpen S) (h0 : (0 : E) ∈ S) (hsource : S ⊆ e.source) (he : e 0 = 1)
    (hprod : ∀ a ∈ S, ∀ b ∈ S, e a * e b ∈ e.target)
    (hμ : ∀ a ∈ S, ∀ b ∈ S, ContDiffAt ℝ 2
      (fun p : E × E => e.symm (e p.1 * e p.2)) (a, b)) (d : E) :
    ∃ (c : ℝ → E) (ε : ℝ), 0 < ε ∧ c 0 = 0 ∧ HasDerivAt c d 0 ∧
      (∀ t ∈ Ioo (-ε) ε, c t ∈ S ∧ DifferentiableAt ℝ c t) ∧
      ∀ r ∈ Ioo (-ε) ε, ∀ᶠ s : ℝ in 𝓝 0, e (c (r + s)) = e (c r) * e (c s) := by
  let μ (p : E × E) := e.symm (e p.1 * e p.2)
  have hleft (b : E) (hb : b ∈ S) : μ (0, b) = b := by
    simp only [μ, he, one_mul, e.left_inv (hsource hb)]
  have hright (a : E) (ha : a ∈ S) : μ (a, 0) = a := by
    simp only [μ, he, mul_one, e.left_inv (hsource ha)]
  have hnear (g : G) (hg : g ∈ e.target) :
      ∀ᶠ z : E in 𝓝 0, g * e z ∈ e.target := by
    have hc : ContinuousAt (fun z : E => g * e z) 0 :=
      continuousAt_const.mul (e.continuousAt (hsource h0))
    apply hc
    simpa only [he, mul_one] using e.open_target.mem_nhds hg
  have hassoc (a : E) (ha : a ∈ S) (b : E) (hb : b ∈ S) :
      ∀ᶠ z : E in 𝓝 0, μ (μ (a, b), z) = μ (a, μ (b, z)) := by
    filter_upwards [hnear (e b) (e.map_source (hsource hb))] with z hz
    change e.symm (e (e.symm (e a * e b)) * e z) =
      e.symm (e a * e (e.symm (e b * e z)))
    rw [e.right_inv (hprod a ha b hb), e.right_inv hz, mul_assoc]
  obtain ⟨c, ε, hε, hc0, hd, hc, hgroup⟩ :=
    exists_localOneParameter_of_chartMultiplication μ S hS h0 hμ hleft hright hassoc d
  refine ⟨c, ε, hε, hc0, hd, hc, fun r hr => ?_⟩
  have hε0 : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨neg_lt_zero.mpr hε, hε⟩
  filter_upwards [hgroup r hr, isOpen_Ioo.mem_nhds hε0] with s hs hsi
  rw [hs]
  exact e.right_inv (hprod (c r) (hc r hr).1 (c s) (hc s hsi).1)

/-- The Lie-group multiplication and a smooth identity chart supply all the
local multiplication hypotheses for the ODE construction. -/
theorem exists_localOneParameter_of_lieGroup {G : Type*}
    [Group G] [TopologicalSpace G] [ChartedSpace E G] [ContinuousMul G]
    [LieGroup (𝓘(ℝ, E)) 2 G]
    (e : OpenPartialHomeomorph E G) (h0 : (0 : E) ∈ e.source) (he : e 0 = 1)
    (hforward : ∀ a ∈ e.source, ContMDiffAt (𝓘(ℝ, E)) (𝓘(ℝ, E)) 2 e a)
    (hback : ∀ g ∈ e.target, ContMDiffAt (𝓘(ℝ, E)) (𝓘(ℝ, E)) 2 e.symm g)
    (d : E) :
    ∃ (c : ℝ → E) (ε : ℝ), 0 < ε ∧ c 0 = 0 ∧ HasDerivAt c d 0 ∧
      (∀ t ∈ Ioo (-ε) ε, c t ∈ e.source ∧ DifferentiableAt ℝ c t) ∧
      ∀ r ∈ Ioo (-ε) ε, ∀ᶠ s : ℝ in 𝓝 0, e (c (r + s)) = e (c r) * e (c s) := by
  have hprod : {p : E × E | e p.1 * e p.2 ∈ e.target} ∈ 𝓝 ((0 : E), (0 : E)) := by
    have hc : ContinuousAt (fun a : E => e a) (0 : E) := e.continuousAt h0
    have hf : ContinuousAt (fun p : E × E => e p.1) (0, 0) :=
      hc.comp_of_eq (continuous_fst.continuousAt (x := ((0 : E), (0 : E)))) rfl
    have hg : ContinuousAt (fun p : E × E => e p.2) (0, 0) :=
      hc.comp_of_eq (continuous_snd.continuousAt (x := ((0 : E), (0 : E)))) rfl
    apply hf.mul hg
    change e.target ∈ 𝓝 (e 0 * e 0)
    simpa only [he, mul_one] using e.open_target.mem_nhds (e.map_source h0)
  obtain ⟨P, Q, hP, hP₀, hQ, hQ₀, hPQ⟩ := mem_nhds_prod_iff'.mp hprod
  let S := P ∩ Q ∩ e.source
  have hS : IsOpen S := (hP.inter hQ).inter e.open_source
  have hS₀ : (0 : E) ∈ S := ⟨⟨hP₀, hQ₀⟩, h0⟩
  have hsub : S ⊆ e.source := fun _ h => h.2
  have hmul (a : E) (ha : a ∈ S) (b : E) (hb : b ∈ S) :
      e a * e b ∈ e.target := hPQ (show (a, b) ∈ P ×ˢ Q from ⟨ha.1.1, hb.1.2⟩)
  have hs (a : E) (ha : a ∈ S) (b : E) (hb : b ∈ S) :
      ContDiffAt ℝ 2 (fun p : E × E => e.symm (e p.1 * e p.2)) (a, b) := by
    have hf : ContMDiffAt (𝓘(ℝ, E × E)) (𝓘(ℝ, E)) 2
        (fun p : E × E => e p.1) (a, b) :=
      (hforward a ha.2).comp (a, b)
        (show ContDiffAt ℝ 2 (Prod.fst : E × E → E) (a, b) from contDiffAt_fst).contMDiffAt
    have hg : ContMDiffAt (𝓘(ℝ, E × E)) (𝓘(ℝ, E)) 2
        (fun p : E × E => e p.2) (a, b) :=
      (hforward b hb.2).comp (a, b)
        (show ContDiffAt ℝ 2 (Prod.snd : E × E → E) (a, b) from contDiffAt_snd).contMDiffAt
    have h := (hback (e a * e b) (hmul a ha b hb)).comp (a, b) (hf.mul hg)
    exact h.contDiffAt
  obtain ⟨c, ε, hε, hc, hd, hmem, hgroup⟩ :=
    exists_localOneParameter_of_groupChart e S hS hS₀ hsub he hmul hs d
  exact ⟨c, ε, hε, hc, hd, fun t ht => ⟨hsub (hmem t ht).1, (hmem t ht).2⟩, hgroup⟩

/-- The local flow of a vector field tangent to a graph preserves the graph.
Each initial point uses its own time neighborhood. This is the graph case
of Olver's infinitesimal criterion of invariance. -/
theorem eventually_mem_graph_of_tangent_ODE {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u : E → F) (X : E × F → E × F) (x : E) (γ : ℝ → E × F)
    (hu : Differentiable ℝ u)
    (hX : ContDiffAt ℝ 1 X (x, u x))
    (htan : ∀ y, (X (y, u y)).2 = fderiv ℝ u y (X (y, u y)).1)
    (hbase : ContDiffAt ℝ 1 (fun y => (X (y, u y)).1) x)
    (hγ₀ : γ 0 = (x, u x))
    (hγ : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt γ (X (γ t)) t) :
    ∀ᶠ t in 𝓝 (0 : ℝ), (γ t).2 = u (γ t).1 := by
  let V (y : E) := (X (y, u y)).1
  obtain ⟨c, hc₀, ε, hε, hc⟩ :=
    hbase.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
  have hε₀ : (0 : ℝ) ∈ Ioo (0 - ε) (0 + ε) := by constructor <;> linarith
  let β (t : ℝ) := (c t, u (c t))
  have hβ₀ : β 0 = (x, u x) := by simp only [β, hc₀]
  have hβ : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt β (X (β t)) t := by
    filter_upwards [isOpen_Ioo.mem_nhds hε₀] with t ht
    have hd : HasDerivAt c (V (c t)) t := hc t ht
    have hu' := (hu (c t)).hasFDerivAt.comp_hasDerivAt t hd
    have hh : HasDerivAt β (V (c t), fderiv ℝ u (c t) (V (c t))) t := hd.prodMk hu'
    exact hh.congr_deriv (Prod.ext rfl (htan (c t)).symm)
  obtain ⟨K, B, hB, hLip⟩ := hX.exists_lipschitzOnWith
  have hγB : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ B := by
    have hh := hγ.self_of_nhds.continuousAt
    apply hh
    rwa [hγ₀]
  have hβB : ∀ᶠ t in 𝓝 (0 : ℝ), β t ∈ B := by
    have hh := hβ.self_of_nhds.continuousAt
    apply hh
    rwa [hβ₀]
  have he := ODE_solution_unique_of_eventually
    (v := fun _ => X) (s := fun _ => B) (K := K)
    (Eventually.of_forall fun _ => hLip) (hγ.and hγB) (hβ.and hβB) (hγ₀.trans hβ₀.symm)
  filter_upwards [he] with t ht
  rw [ht]

/-- Infinitesimal graph invariance for a local action written as a family of
maps. The composition law is only required as a germ in the increment. -/
theorem eventually_mem_graph_of_tangent_localAction {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u : E → F) (A : ℝ → (E × F) → (E × F)) (X : E × F → E × F)
    (x : E) (hu : ContDiff ℝ 2 u) (hX : ContDiff ℝ 1 X)
    (hzero : ∀ z, A 0 z = z)
    (hgen : ∀ z, HasDerivAt (fun t => A t z) (X z) 0)
    (hlaw : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ z, ∀ᶠ s in 𝓝 (0 : ℝ),
      A (r + s) z = A s (A r z))
    (htan : ∀ y, (X (y, u y)).2 = fderiv ℝ u y (X (y, u y)).1) :
    ∀ᶠ t in 𝓝 (0 : ℝ), (A t (x, u x)).2 = u (A t (x, u x)).1 := by
  have hbase : ContDiffAt ℝ 1 (fun y => (X (y, u y)).1) x :=
    contDiffAt_fst.comp x (hX.contDiffAt.comp x
      (contDiffAt_id.prodMk ((hu.of_le (by norm_num)).contDiffAt)))
  have hγ : ∀ᶠ r in 𝓝 (0 : ℝ), HasDerivAt (fun t => A t (x, u x))
      (X (A r (x, u x))) r := by
    filter_upwards [hlaw] with r hr
    let z := (x, u x)
    have hp : HasDerivAt (fun t : ℝ => t - r) 1 r := (hasDerivAt_id r).sub_const r
    have h := (hgen (A r z)).scomp_of_eq r (h := fun t : ℝ => t - r) hp (sub_self r).symm
    apply (h.congr_deriv (one_smul ℝ _)).congr_of_eventuallyEq
    have hc : ContinuousAt (fun t : ℝ => t - r) r := hp.continuousAt
    have ht : Tendsto (fun t : ℝ => t - r) (𝓝 r) (𝓝 0) := by
      change Tendsto (fun t : ℝ => t - r) (𝓝 r) (𝓝 (r - r)) at hc
      rwa [sub_self] at hc
    have hh : ∀ᶠ t in 𝓝 r, A (r + (t - r)) z = A (t - r) (A r z) := ht (hr z)
    filter_upwards [hh] with t ht
    simpa only [Function.comp_apply, add_comm r, sub_add_cancel] using ht
  exact eventually_mem_graph_of_tangent_ODE u X x (fun t => A t (x, u x))
    (hu.differentiable (by simp)) hX.contDiffAt htan hbase (hzero _) hγ

/-- The same chart construction using opposite multiplication, so increments
act on the left. This orientation directly differentiates a left action. -/
theorem exists_localOneParameter_leftIncrement_of_groupChart {G : Type*}
    [Group G] [TopologicalSpace G] [ContinuousMul G]
    (e : OpenPartialHomeomorph E G) (S : Set E)
    (hS : IsOpen S) (h0 : (0 : E) ∈ S) (hsource : S ⊆ e.source) (he : e 0 = 1)
    (hprod : ∀ a ∈ S, ∀ b ∈ S, e a * e b ∈ e.target)
    (hμ : ∀ a ∈ S, ∀ b ∈ S, ContDiffAt ℝ 2
      (fun p : E × E => e.symm (e p.1 * e p.2)) (a, b)) (d : E) :
    ∃ (c : ℝ → E) (ε : ℝ), 0 < ε ∧ c 0 = 0 ∧ HasDerivAt c d 0 ∧
      (∀ t ∈ Ioo (-ε) ε, c t ∈ S ∧ DifferentiableAt ℝ c t) ∧
      ∀ r ∈ Ioo (-ε) ε, ∀ᶠ s : ℝ in 𝓝 0, e (c (r + s)) = e (c s) * e (c r) := by
  let f := e.transHomeomorph (MulOpposite.opHomeomorph : G ≃ₜ Gᵐᵒᵖ)
  have hprod' (a : E) (ha : a ∈ S) (b : E) (hb : b ∈ S) :
      f a * f b ∈ f.target := by
    change MulOpposite.op (e b * e a) ∈ MulOpposite.opHomeomorph.symm ⁻¹' e.target
    exact hprod b hb a ha
  have hμ' (a : E) (ha : a ∈ S) (b : E) (hb : b ∈ S) : ContDiffAt ℝ 2
      (fun p : E × E => f.symm (f p.1 * f p.2)) (a, b) := by
    change ContDiffAt ℝ 2 (fun p : E × E => e.symm (e p.2 * e p.1)) (a, b)
    have hs : ContDiffAt ℝ 2 (fun p : E × E => (p.2, p.1)) (a, b) :=
      contDiffAt_snd.prodMk contDiffAt_fst
    have hh := (hμ b hb a ha).comp (a, b) (f := fun p : E × E => (p.2, p.1)) hs
    exact hh
  obtain ⟨c, ε, hε, hc₀, hd, hc, hg⟩ :=
    exists_localOneParameter_of_groupChart f S hS h0 hsource
      (show MulOpposite.op (e 0) = 1 by rw [he]; rfl) hprod' hμ' d
  refine ⟨c, ε, hε, hc₀, hd, hc, fun r hr => ?_⟩
  filter_upwards [hg r hr] with t ht
  exact congrArg MulOpposite.unop ht

end LeanSolid.Noether
