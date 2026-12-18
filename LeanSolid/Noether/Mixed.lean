module

public import LeanSolid.Noether.GaugeConverse
public import LeanSolid.Noether.Transport
import Mathlib.Tactic.FunProp

/-! Finite integration of arbitrary-function identities along smooth
field paths, including simultaneous finite and functional parameters. -/

@[expose] public section
noncomputable section
open LeanSolid.Math MeasureTheory Set
open scoped ContDiff
namespace LeanSolid.Noether

variable {d m ρ : ℕ} {κ : Type*} [Fintype κ] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {L : Vector d × (ι → ℝ) → ℝ} {o : ι → Fin m} {r : ι → List (Fin d)}
    {u v : Vector d → Vector m} {K : Set (Vector d)}
    {ds : Fin ρ → κ → List (Fin d)}
    {G : Fin ρ → Fin m → κ → Vector d → ℝ}
    {f : Fin ρ → Vector d → ℝ}

theorem jet_tsupport_subset (js : List (Fin d)) (f : Vector d → ℝ) :
    tsupport (iteratedPartial js f) ⊆ tsupport f := by
  induction js with
  | nil => exact Subset.rfl
  | cons j js ih => exact (tsupport_fderiv_apply_subset ℝ (Pi.single j 1)).trans ih

theorem gauge_tsupport_subset (ds : Fin ρ → κ → List (Fin d))
    (G : Fin ρ → Fin m → κ → Vector d → ℝ) (hk : IsCompact K)
    (hc : ∀ b, tsupport (f b) ⊆ K) (a : Fin m) :
    tsupport (gaugeFamily ds G f a) ⊆ K := by
  apply closure_minimal _ hk.isClosed
  intro x hx
  by_contra hn
  apply hx
  apply Finset.sum_eq_zero
  intro b _
  apply Finset.sum_eq_zero
  intro k _
  exact mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport
    fun h => hn (hc b (jet_tsupport_subset _ _ h)))

theorem integrated_euler_pairing (o : ι → Fin m) (r : ι → List (Fin d))
    (hL : ContDiff ℝ ∞ L) (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (hk : IsCompact K) (hc : ∀ a, tsupport (fun y => v y a) ⊆ K) :
    (∫ x in K, ∑ i, slotWeight L o r u i x * fieldSlots o r v x i) =
      ∫ x, ∑ a, eulerField L o r u a x * v x a := by
  let A := slotWeight L o r u
  let V := fun i x => v x (o i)
  have ha := slotWeight_smooth o r hL hu
  have hs (i) : ContDiff ℝ ∞ (V i) := contDiff_pi.mp hv _
  have hcs (i) : HasCompactSupport (V i) := hk.of_isClosed_subset (isClosed_tsupport _) (hc _)
  have hj (i) : Integrable (fun x => A i x * iteratedPartial (r i) (V i) x) :=
    ((ha i).continuous.mul (contDiff_iteratedPartial _ (hs i)).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.mul_left ((hcs i).of_isClosed_subset (isClosed_tsupport _)
        (jet_tsupport_subset _ _)))
  have he (i) : Integrable (fun x => formalAdjointPartial (r i) (A i) x * V i x) :=
    ((contDiff_formalAdjointPartial _ (ha i)).continuous.mul (hs i).continuous).integrable_of_hasCompactSupport
      (hcs i).mul_left
  simp_rw [euler_pairing]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · change (∫ x, ∑ i, A i x * iteratedPartial (r i) (V i) x) =
      ∫ x, ∑ i, formalAdjointPartial (r i) (A i) x * V i x
    rw [integral_finsetSum _ (fun i _ => hj i),integral_finsetSum _ (fun i _ => he i)]
    exact Finset.sum_congr rfl fun i _ =>
      integral_iteratedPartial_eq_adjoint _ (ha i) (hs i) (hcs i)
  · intro x hx
    apply Finset.sum_eq_zero
    intro i _
    change A i x * iteratedPartial (r i) (V i) x = 0
    exact mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport
      fun h => hx (hc _ (jet_tsupport_subset _ _ h)))

theorem gauge_integrated_rate_zero
    (hL : ContDiff ℝ ∞ L) (hu : ContDiff ℝ ∞ u) (hg : ∀ b a k, ContDiff ℝ ∞ (G b a k))
    (hf : ∀ b, ContDiff ℝ ∞ (f b)) (hk : IsCompact K) (hc : ∀ b, tsupport (f b) ⊆ K)
    (h : ∀ x b, gaugeAdjoint (ds b) (G b) (eulerField L o r u) x = 0) :
    (∫ x in K, ∑ i, slotWeight L o r u i x *
      fieldSlots o r (fun y a => gaugeFamily ds G f a y) x i) = 0 := by
  rw [integrated_euler_pairing o r hL hu (gauge_characteristic_smooth ds hg hf) hk
    (gauge_tsupport_subset ds G hk hc)]
  have he := eulerField_smooth o r hL hu
  have hcs (b) : HasCompactSupport (f b) := hk.of_isClosed_subset (isClosed_tsupport _) (hc b)
  have hi (b) : Integrable (fun x => ∑ a, eulerField L o r u a x *
      gaugeRate (ds b) (G b) (f b) a x) := by
    apply integrable_finsetSum
    intro a _
    have hs : ContDiff ℝ ∞ (gaugeRate (ds b) (G b) (f b) a) :=
      ContDiff.sum fun k _ => (hg _ _ _).mul (contDiff_iteratedPartial _ (hf _))
    exact ((he a).continuous.mul hs.continuous).integrable_of_hasCompactSupport
      (gaugeRate_compact _ _ (hcs b) a).mul_left
  simp only [gaugeFamily,Finset.mul_sum]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin m)))]
  rw [integral_finsetSum _ (fun b _ => hi b)]
  apply Finset.sum_eq_zero
  intro b _
  rw [gauge_duality _ (hg b) he (hf b) (hcs b)]
  simp [h]

/-- Integrate (16) on a compact region containing all parameter
supports. G and the test tuple can change with the path parameter.
Their linearized characteristic is required at every intermediate field. -/
theorem gauge_action_invariant (hL : ContDiff ℝ ∞ L)
    {U : ℝ × Vector d → Vector m} (hu : ContDiff ℝ ∞ U)
    (ds : Fin ρ → κ → List (Fin d)) (hk : IsCompact K)
    {I : Set ℝ} (ho : IsOpen I) (hi : IsPreconnected I)
    {T : ℝ} (h0 : 0 ∈ I) (ht : T ∈ I)
    (h : ∀ t ∈ I, ∃ (G : Fin ρ → Fin m → κ → Vector d → ℝ)
        (f : Fin ρ → Vector d → ℝ),
      (∀ b a k, ContDiff ℝ ∞ (G b a k)) ∧ (∀ b, ContDiff ℝ ∞ (f b)) ∧
      (∀ b, tsupport (f b) ⊆ K) ∧
      (∀ x a, deriv (fun s => U (s,x) a) t = gaugeFamily ds G f a x) ∧
      ∀ x b, gaugeAdjoint (ds b) (G b) (eulerField L o r (fun y => U (t,y))) x = 0) :
    (∫ x in K, pathDensity L o r U (T,x)) = ∫ x in K, pathDensity L o r U (0,x) := by
  let F := fun s => ∫ x in K, pathDensity L o r U (s,x)
  have hw : ContDiff ℝ 1 (pathDensity L o r U) :=
    contDiff_iff_contDiffAt.mpr fun p => contDiffAt_higherOrderDensity_family L U o r
      (hL.of_le (by simp)) p hu.contDiffAt
  have hd (t : ℝ) (hm : t ∈ I) : HasDerivAt F 0 t := by
    obtain ⟨G,f,hg,hf,hc,hr,hid⟩ := h t hm
    let w := fun y => U (t,y)
    have hs : ContDiff ℝ ∞ w := hu.comp (contDiff_const.prodMk contDiff_id)
    let D := fun x => ∑ i, slotWeight L o r w i x *
      fieldSlots o r (fun y a => gaugeFamily ds G f a y) x i
    let V := fun s x => pathDensity L o r U (t+s,x)
    have hv : ContDiff ℝ 1 (Function.uncurry V) := by
      change ContDiff ℝ 1 (fun p : ℝ × Vector d => pathDensity L o r U (t+p.1,p.2))
      fun_prop
    have ha (x) : HasDerivAt (fun s => V s x) (D x) 0 := by
      have hh := hasDerivAt_higherOrderDensity_family_at L U o r t x hu.contDiffAt
        (hL.differentiable (by simp) _)
      dsimp only at hh
      simp_rw [hr] at hh
      apply HasDerivAt.comp_const_add (f := fun s => pathDensity L o r U (s,x)) t 0
      rw [add_zero]
      exact hh
    have hb : HasDerivAt (fun s => F (t+s)) 0 0 :=
      (hasDerivAt_pulledBackAction K hk V hv D ha).congr_deriv
        (gauge_integrated_rate_zero hL hs hg hf hk hc hid)
    have hh := hb.comp_of_eq t (show HasDerivAt (fun s => s-t) 1 t from
      (hasDerivAt_id' t).sub_const t) (sub_self t).symm
    simpa only [Function.comp_def,add_sub_cancel,zero_mul] using hh
  exact ho.is_const_of_fderiv_eq_zero hi
    (fun t hm => (hd t hm).differentiableAt.differentiableWithinAt)
    (fun t hm => by simp [← toSpanSingleton_deriv,(hd t hm).deriv]) ht h0
end LeanSolid.Noether
