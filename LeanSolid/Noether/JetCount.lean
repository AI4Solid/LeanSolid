module

public import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Counting independent arbitrary functions in a regular differential
change of parameters. We use boxes of multi-indices to keep the exact
dimension polynomial elementary. -/

@[expose] public section
noncomputable section
open Filter
open scoped Topology
namespace LeanSolid.Noether

variable {d r s k l : ℕ}

/-- Rectangular Taylor data of r scalar functions of d variables.
Every coordinate derivative count is strictly less than n. -/
abbrev TaylorBox (d r n : ℕ) := Fin r × (Fin d → Fin n) → ℝ

/-- A mixed parameter has k constants and r independent formal smooth
jets. No convergence of a Taylor series is required. -/
abbrev MixedJets (d r k : ℕ) := (Fin k → ℝ) × (Fin r → (Fin d → ℕ) → ℝ)

/-- Read all constants and the finite box of partial derivatives. -/
def readBox (n : ℕ) : MixedJets d r k →ₗ[ℝ] ((Fin k → ℝ) × TaylorBox d r n) where
  toFun p := (p.1,fun i => p.2 i.1 fun j => (i.2 j).val)
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

/-- A polynomial test jet. The missing coordinates are filled with zero. -/
def extendBox (n : ℕ) : ((Fin k → ℝ) × TaylorBox d r n) →ₗ[ℝ] MixedJets d r k := by
  classical
  exact {
    toFun := fun p => (p.1,fun a i => if h : ∀ j, i j < n then
      p.2 (a,fun j => ⟨i j,h j⟩) else 0)
    map_add' := by
      intro p q
      apply Prod.ext
      · rfl
      funext a i
      by_cases h : ∀ j, i j < n <;> simp [h]
    map_smul' := by
      intro c p
      apply Prod.ext
      · rfl
      funext a i
      by_cases h : ∀ j, i j < n <;> simp [h] }

theorem read_extend (n : ℕ) (p : (Fin k → ℝ) × TaylorBox d r n) :
    readBox n (extendBox n p) = p := by
  apply Prod.ext
  · rfl
  funext i
  simp [readBox,extendBox]

/-- Finite differential dependence of a linearized parameter substitution:
a fixed derivative overhead suffices at every truncation order. -/
def FiniteJetOrder (T : MixedJets d r k →ₗ[ℝ] MixedJets d s l) (j : ℕ) : Prop :=
  ∀ n p q, readBox (n+j) p = readBox (n+j) q → readBox n (T p) = readBox n (T q)

theorem jet_box_rank (T : MixedJets d r k →ₗ[ℝ] MixedJets d s l)
    (U : MixedJets d s l →ₗ[ℝ] MixedJets d r k)
    (hi : Function.LeftInverse U T) {j : ℕ} (hu : FiniteJetOrder U j) (n : ℕ) :
    k + r * n^d ≤ l + s * (n+j)^d := by
  let B := (readBox (n+j)).comp (T.comp (extendBox n))
  have hinj : Function.Injective B := by
    intro a b he
    have hh := hu n (T (extendBox n a)) (T (extendBox n b)) he
    rwa [hi _,hi _,read_extend,read_extend] at hh
  have h := LinearMap.finrank_le_finrank_of_injective hinj
  simpa [Module.finrank_prod,Module.finrank_pi,TaylorBox,Fintype.card_fun] using h


/-- The leading term counts the arbitrary functions, independently of
any finite number of extra constants on either side. -/
theorem jet_count_bound (hd : d ≠ 0) {j : ℕ}
    (h : ∀ n : ℕ, k + r * n^d ≤ l + s * (n+j)^d) : r ≤ s := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have ha : Tendsto (fun n : ℕ => (j:ℝ)/n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ht
  have hb : Tendsto (fun n : ℕ => (l:ℝ)/(n:ℝ)^d) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop hd).comp ht)
  have hc : Tendsto (fun n : ℕ => (l:ℝ)/(n:ℝ)^d + s*(1+(j:ℝ)/n)^d)
      atTop (𝓝 (s:ℝ)) := by
    simpa using hb.add ((tendsto_const_nhds (x := (s:ℝ))).mul
      (((tendsto_const_nhds (x := (1:ℝ))).add ha).pow d))
  have he : (r:ℝ) ≤ s := by
    refine le_of_tendsto_of_tendsto tendsto_const_nhds hc ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
    have hi : (r:ℝ) * n^d ≤ (l:ℝ) + s*((n:ℝ)+j)^d := by
      exact_mod_cast le_trans (Nat.le_add_left _ k) (h n)
    change (r:ℝ) ≤ (l:ℝ)/(n:ℝ)^d + s*(1+(j:ℝ)/n)^d
    rw [show (1:ℝ)+j/(n:ℝ) = (n+j:ℝ)/n by field_simp,
      div_pow,← mul_div_assoc,← add_div,le_div_iff₀ (by positivity)]
    exact hi
  exact_mod_cast he

/-- The number of arbitrary functions is invariant under regular
two-sided finite-order changes of parameter jets. -/
theorem arbitrary_function_count (hd : d ≠ 0)
    (T : MixedJets d r k →ₗ[ℝ] MixedJets d s l)
    (U : MixedJets d s l →ₗ[ℝ] MixedJets d r k)
    (hi : Function.LeftInverse U T) (hj : Function.LeftInverse T U)
    {a b : ℕ} (ht : FiniteJetOrder T a) (hu : FiniteJetOrder U b) : r = s :=
  le_antisymm (jet_count_bound hd (jet_box_rank T U hi hu))
    (jet_count_bound hd (jet_box_rank U T hj ht))

/-- A prolonged linear differential substitution has a finite overhead.
Each output derivative indexed by i uses only input derivatives up to
i + j componentwise, as in the Leibniz rule. Coordinates may repeat,
and coefficients may mix all the input functions. -/
theorem finite_order_of_prolongation {τ : Type*} [Fintype τ]
    (T : MixedJets d r k →ₗ[ℝ] MixedJets d s l) (j : ℕ)
    (B : (Fin k → ℝ) →ₗ[ℝ] (Fin l → ℝ))
    (D : Fin s → (Fin d → ℕ) → (Fin k → ℝ) →ₗ[ℝ] ℝ)
    (A : Fin s → (Fin d → ℕ) → Fin r → τ → ℝ)
    (slot : Fin s → (Fin d → ℕ) → Fin r → τ → Fin d → ℕ)
    (hs : ∀ a i b t x, slot a i b t x ≤ i x + j)
    (hc : ∀ p, (T p).1 = B p.1)
    (hf : ∀ p a i, (T p).2 a i = D a i p.1 +
      ∑ b, ∑ t, A a i b t * p.2 b (slot a i b t)) :
    FiniteJetOrder T j := by
  intro n p q he
  have h0 : p.1 = q.1 := by
    have h := congrArg Prod.fst he
    exact h
  apply Prod.ext
  · change (T p).1 = (T q).1
    rw [hc,hc,h0]
  funext z
  let i := fun x => (z.2 x).val
  change (T p).2 z.1 i = (T q).2 z.1 i
  rw [hf,hf,h0]
  congr 1
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro t _
  let v : Fin d → Fin (n+j) := fun x => ⟨slot z.1 i b t x,
    lt_of_le_of_lt (hs _ _ _ _ _) (Nat.add_lt_add_right (z.2 x).isLt j)⟩
  exact congrArg (A z.1 i b t * ·) (congrFun (congrArg Prod.snd he) (b,v))

/-- If changes of variables respect the pure-function subgroup, the
finite quotient has invariant dimension as well. -/
theorem mixed_parameter_count (hd : d ≠ 0)
    (T : MixedJets d r k →ₗ[ℝ] MixedJets d s l)
    (U : MixedJets d s l →ₗ[ℝ] MixedJets d r k)
    (hi : Function.LeftInverse U T) (hj : Function.LeftInverse T U)
    {a b : ℕ} (ht : FiniteJetOrder T a) (hu : FiniteJetOrder U b)
    (B : (Fin k → ℝ) →ₗ[ℝ] (Fin l → ℝ)) (D : (Fin l → ℝ) →ₗ[ℝ] (Fin k → ℝ))
    (hB : ∀ p, (T p).1 = B p.1) (hD : ∀ p, (U p).1 = D p.1) :
    r = s ∧ k = l := by
  have hl : Function.LeftInverse D B := by
    intro p
    have h := congrArg Prod.fst (hi (p,0))
    rw [hD,hB] at h
    exact h
  have hr : Function.LeftInverse B D := by
    intro p
    have h := congrArg Prod.fst (hj (p,0))
    rw [hB,hD] at h
    exact h
  refine ⟨arbitrary_function_count hd T U hi hj ht hu,le_antisymm ?_ ?_⟩
  · simpa [Module.finrank_pi] using LinearMap.finrank_le_finrank_of_injective hl.injective
  · simpa [Module.finrank_pi] using LinearMap.finrank_le_finrank_of_injective hr.injective
end LeanSolid.Noether
