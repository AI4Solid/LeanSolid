module

public import LeanSolid.Noether.Mixed
public import LeanSolid.Noether.Regular

/-! Mixed finite and arbitrary-function symmetries, §§2–4. -/

@[expose] public section
noncomputable section
open LeanSolid.Math MeasureTheory Set Filter
open scoped ContDiff Topology
namespace LeanSolid.Noether

variable {d m ρ σ : ℕ} {κ : Type*} [Fintype κ] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {L : Vector d × (ι → ℝ) → ℝ} {o : ι → Fin m} {r : ι → List (Fin d)}
    {u : Vector d → Vector m}
    {ds : Fin ρ → κ → List (Fin d)}
    {G : Fin ρ → Fin m → κ → Vector d → ℝ}
    {f : Fin ρ → Vector d → ℝ}

/-- The fixed-coordinate characteristic of a mixed transformation.
The first sum combines the constant directions in (13), and the
second uses the parameter derivative slots of (16). -/
def mixedRate (ds : Fin ρ → κ → List (Fin d))
    (G : Fin ρ → Fin m → κ → Vector d → ℝ)
    (Y : Fin σ → Vector d → Vector m)
    (p : Vector σ) (f : Fin ρ → Vector d → ℝ) (x : Vector d) (a : Fin m) :=
  (∑ j, p j * Y j x a) + gaugeFamily ds G f a x

/-- The two types of relations combine with no cross term. -/
theorem mixed_converse_pairing (hL : ContDiff ℝ ∞ L) (hu : ContDiff ℝ ∞ u)
    (hg : ∀ b a k, ContDiff ℝ ∞ (G b a k)) (hf : ∀ b, ContDiff ℝ ∞ (f b))
    (Y : Fin σ → Vector d → Vector m) (p : Vector σ)
    (J : Fin σ → Vector d → Vector d) (x : Vector d)
    (h13 : ∀ j, (∑ a, eulerField L o r u a x * Y j x a) = -coordinateDivergence (J j) x)
    (h16 : ∀ b, gaugeAdjoint (ds b) (G b) (eulerField L o r u) x = 0) :
    (∑ a, eulerField L o r u a x * mixedRate ds G Y p f x a) =
      -(∑ j, p j * coordinateDivergence (J j) x) +
        coordinateDivergence (gaugeFlux ds G (eulerField L o r u) f) x := by
  simp only [mixedRate,mul_add,Finset.sum_add_distrib]
  rw [gauge_converse_pairing hg (eulerField_smooth o r hL hu) hf x h16]
  congr 1
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [← mul_neg,← h13,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

/-- Exact finite action for mixed paths when the coordinate transport
accounts for the boundary discrepancy. In the presence of zeros of
the density this flux condition avoids dividing by it. -/
theorem mixed_moving_action (hL : ContDiff ℝ ∞ L)
    {U : ℝ × Vector d → Vector m} (hu : ContDiff ℝ ∞ U)
    {χ : ℝ × Vector d → Vector d} (hc : ContDiff ℝ ∞ χ) (hz : ∀ x, χ (0,x) = x)
    {I : Set ℝ} (ho : IsOpen I) (hi : IsPreconnected I) (h0 : 0 ∈ I)
    (ds : Fin ρ → κ → List (Fin d)) (σ : ℕ)
    (h : ∀ t ∈ I, let w := fun y => U (t,y)
      ∃ (H : ℝ × Vector d → Vector d) (G : Fin ρ → Fin m → κ → Vector d → ℝ)
        (Y : Fin σ → Vector d → Vector m) (J : Fin σ → Vector d → Vector d) (p : Vector σ) (f : Fin ρ → Vector d → ℝ),
      ContDiff ℝ ∞ H ∧ (∀ x, H (0,x) = x) ∧
      (∀ᶠ s in 𝓝 (0:ℝ), ∀ y, χ (t+s,y) = H (s,χ (t,y))) ∧
      (∀ b a k, ContDiff ℝ ∞ (G b a k)) ∧ (∀ b, ContDiff ℝ ∞ (f b)) ∧
      pathRate U t = mixedRate ds G Y p f ∧
      (∀ x j, (∑ a, eulerField L o r w a x * Y j x a) = -coordinateDivergence (J j) x) ∧
      (∀ x b, gaugeAdjoint (ds b) (G b) (eulerField L o r w) x = 0) ∧
      ∀ x, coordinateDivergence (variationFlux L o r w (pathRate U t)) x +
        coordinateDivergence (fun y => pathDensity L o r U (t,y) • stepVelocity H y) x =
        (∑ j, p j * coordinateDivergence (J j) x) -
          coordinateDivergence (gaugeFlux ds G (eulerField L o r w) f) x)
    {T : ℝ} (ht : T ∈ I) {K : Set (Vector d)} (hk : IsCompact K)
    (hinj : InjOn (fun x => χ (T,x)) K) (hp : ∀ x ∈ K, 0 < pathJac χ T x) :
    (∫ y in (fun x => χ (T,x)) '' K, pathDensity L o r U (T,y)) =
      ∫ x in K, pathDensity L o r U (0,x) := by
  refine moving_converse o r hL hu hc hz ho hi h0 ?_ ht hk hinj hp
  intro t hm
  obtain ⟨H,G,Y,J,p,f,hh,hz',he,hg,hf,hv,h13,h16,hb⟩ := h t hm
  refine ⟨H,hh,hz',he,fun x => ?_⟩
  have hs : ContDiff ℝ ∞ (fun y => U (t,y)) := hu.comp (contDiff_const.prodMk contDiff_id)
  rw [hb x,hv,mixed_converse_pairing hL hs hg hf Y p J x (h13 x) (h16 x)]
  abel

/-- Mixed off-shell criterion. Testing the combined current against
all constant vectors and smooth functions is equivalent to the
simultaneous finite divergence laws and adjoint identities. -/
theorem mixed_relations_iff (hL : ContDiff ℝ ∞ L) (hu : ContDiff ℝ ∞ u)
    (ds : Fin ρ → κ → List (Fin d)) (hg : ∀ b a k, ContDiff ℝ ∞ (G b a k))
    (Y : Fin σ → Vector d → Vector m) (J : Fin σ → Vector d → Vector d)
    (o : ι → Fin m) (r : ι → List (Fin d)) (x : Vector d) :
    let E := eulerField L o r u
    (∀ (p : Vector σ) (f : Fin ρ → Vector d → ℝ), (∀ b, ContDiff ℝ ∞ (f b)) →
      (∑ a, E a x * mixedRate ds G Y p f x a) =
        -(∑ j, p j * coordinateDivergence (J j) x) +
          coordinateDivergence (gaugeFlux ds G E f) x) ↔
      (∀ j, (∑ a, E a x * Y j x a) = -coordinateDivergence (J j) x) ∧
      ∀ b, gaugeAdjoint (ds b) (G b) E x = 0 := by
  intro E
  constructor
  · intro h
    have ha (p : Vector σ) (f : Fin ρ → Vector d → ℝ) (hf : ∀ b, ContDiff ℝ ∞ (f b)) :
        (∑ a, E a x * ∑ j, p j * Y j x a) +
        (∑ b, gaugeAdjoint (ds b) (G b) E x * f b x) =
          -(∑ j, p j * coordinateDivergence (J j) x) := by
      have hh := h p f hf
      simp only [mixedRate,mul_add,Finset.sum_add_distrib] at hh
      have he : ∀ a, ContDiff ℝ ∞ (E a) := eulerField_smooth o r hL hu
      rw [gauge_pairing_decomposition hg he hf x,← add_assoc] at hh
      exact add_right_cancel hh
    constructor
    · intro j
      simpa [Pi.single_apply] using ha (Pi.single j 1) 0 (fun _ => contDiff_const)
    · intro b
      simpa using ha 0 (fun i _ => if i = b then (1:ℝ) else 0)
        (fun _ => contDiff_const)
  · rintro ⟨hd,he⟩ p f hf
    exact mixed_converse_pairing hL hu hg hf Y p J x hd he
end LeanSolid.Noether
