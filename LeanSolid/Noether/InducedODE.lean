module

public import LeanSolid.Noether.InducedFlow
public import LeanSolid.Math.ParametricField
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FunProp

@[expose] public section
noncomputable section
open Set Filter LeanSolid.Math
open scoped ContDiff Topology
namespace LeanSolid.Noether

private theorem clock_solution {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] {R : ℝ × V → V} {z : V} (hr : ContDiffAt ℝ 1 R (0,z)) :
    ∃ u : ℝ → V, u 0 = z ∧ ∀ᶠ t in 𝓝 0, HasDerivAt u (R (t,u t)) t := by
  have hy : ContDiffAt ℝ 1 (fun w : ℝ × V => ((1:ℝ),R w)) (0,z) :=
    contDiffAt_const.prodMk hr
  obtain ⟨F,hbase,ε,he,hd⟩ :=
    hy.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
  simp only [zero_sub,zero_add] at hd
  have h0 : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨neg_lt_zero.mpr he,he⟩
  refine ⟨fun t => (F t).2, by simp [hbase], ?_⟩
  filter_upwards [isOpen_Ioo.mem_nhds h0] with r hm
  let q := fun s => (F s).1 - s
  have hq (s : ℝ) (h : s ∈ Ioo (-ε) ε) : HasDerivAt q 0 s := by
    have ha : HasDerivAt (fun t => (F t).1) 1 s :=
      (ContinuousLinearMap.fst ℝ ℝ V).hasFDerivAt.comp_hasDerivAt s (hd s h)
    exact (ha.sub (hasDerivAt_id' s)).congr_deriv (sub_self _)
  have hh : q r = q 0 := isOpen_Ioo.is_const_of_fderiv_eq_zero isPreconnected_Ioo
    (fun t h => (hq t h).differentiableAt.differentiableWithinAt)
    (fun t h => by simp [← toSpanSingleton_deriv,(hq t h).deriv]) hm h0
  have hc : (F r).1 = r := sub_eq_zero.mp (by simpa [q,hbase] using hh)
  have hd' := (ContinuousLinearMap.snd ℝ ℝ V).hasFDerivAt.comp_hasDerivAt r (hd r hm)
  change HasDerivAt (fun t => (F t).2) (R ((F r).1,(F r).2)) r at hd'
  rwa [hc] at hd'

/-- Local simultaneous integration of (18)–(19) with smooth field coefficients
and any finite list of spatial derivative slots of the induced parameter. -/
theorem induced_system {d m : ℕ} {κ : Type} [Fintype κ] {g : Vector d → Vector d}
    (hg : ContDiff ℝ ∞ g) (y : Vector d) (z : Vector m)
    (ds : Fin d → κ → List (Fin d))
    (G : Fin d → Fin m → κ → Vector d × Vector m → ℝ)
    (hG : ∀ b a k, ContDiff ℝ ∞ (G b a k)) :
    let χ := fun t => inducedBase g t y
    ∃ (p : ℝ × Vector d → Vector d) (u : ℝ → Vector m),
      ContDiffAt ℝ ∞ p (0,y) ∧ u 0 = z ∧
      (∀ᶠ w in 𝓝 ((0:ℝ),y), p (w.1,inducedBase g w.1 w.2) = g w.2) ∧
      ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt χ (p (t,χ t)) t ∧
        HasDerivAt u (fun a => ∑ b, ∑ k, G b a k (χ t,u t) *
          iteratedPartial (ds b k) (fun x => p (t,x) b) (χ t)) t := by
  intro χ
  obtain ⟨p,_,hp,_,hpk,_⟩ := exists_induced_parameter hg y
  have hh : ContDiff ℝ ∞ χ := by unfold χ inducedBase; fun_prop
  let R (w : ℝ × Vector m) : Vector m := fun a => ∑ b, ∑ k, G b a k (χ w.1,w.2) *
    iteratedPartial (ds b k) (fun x => p (w.1,x) b) (χ w.1)
  have hr : ContDiffAt ℝ ∞ R (0,z) := by
    refine contDiffAt_pi.mpr fun a => ContDiffAt.sum fun b _ => ContDiffAt.sum fun k _ => ?_
    have ht := contDiffAt_iteratedPartial_family (ds b k) (fun w => p w b) (0,y)
      (contDiffAt_pi.mp hp b)
    rw [← show χ 0 = y by simp [χ,inducedBase]] at ht
    have hd := ht.comp (0,z)
      (show ContDiffAt ℝ ∞ (fun w : ℝ × Vector m => (w.1,χ w.1)) (0,z) by fun_prop)
    exact ((hG b a k).contDiffAt.comp (0,z)
      (show ContDiffAt ℝ ∞ (fun w : ℝ × Vector m => (χ w.1,w.2)) (0,z) by fun_prop)).mul hd
  obtain ⟨u,hu,hd⟩ := clock_solution (hr.of_le (by simp))
  refine ⟨p,u,hp,hu,hpk.mono fun _ h => h.1,?_⟩
  have hc : ContinuousAt (fun t : ℝ => (t,y)) 0 := by fun_prop
  filter_upwards [hd,hc.eventually hpk] with t ht h
  refine ⟨?_,ht⟩
  rw [show p (t,χ t) = g y from h.1]
  simpa [χ,inducedBase] using ((hasDerivAt_id' t).smul_const (g y)).const_add y

end LeanSolid.Noether
