module

public import LeanSolid.AnalyticalMechanics.Definitions
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue

/-! # Noether's first theorem for finite-dimensional autonomous mechanics -/

@[expose] public section

namespace LeanSolid.AnalyticalMechanics

open LeanSolid.Math

variable {n : ℕ}

/-- The momentum paired with the generator of a fixed-time variation. -/
noncomputable def noetherCharge (L : Lagrangian n) (motion : Motion n)
    (generator : ℝ → Vector n) (t : ℝ) : ℝ :=
  virtualWork (conjugateMomentum L (motion.position t) (motion.velocity t)) (generator t)

/-- On an unforced Euler–Lagrange trajectory, the derivative of the
Noether charge is the infinitesimal variation of the Lagrangian. -/
theorem hasDerivAt_noetherCharge (L : Lagrangian n) (motion : Motion n)
    (generator rate : ℝ → Vector n) (t : ℝ)
    (hEL : IsEulerLagrange L motion 0 t)
    (hgenerator : ∀ i, HasDerivAt (fun s => generator s i) (rate t i) t) :
    HasDerivAt (noetherCharge L motion generator)
      (virtualWork (gradient (fun q => L q (motion.velocity t)) (motion.position t))
          (generator t) +
        virtualWork (conjugateMomentum L (motion.position t) (motion.velocity t)) (rate t)) t := by
  unfold noetherCharge virtualWork
  rw [← Finset.sum_add_distrib]
  apply HasDerivAt.fun_sum
  intro i _
  have hm : HasDerivAt (fun s =>
      conjugateMomentum L (motion.position s) (motion.velocity s) i)
      (gradient (fun q => L q (motion.velocity t)) (motion.position t) i) t := by
    simpa using hEL i
  exact hm.mul (hgenerator i)

/-- Fixed-time infinitesimal invariance gives a conserved charge. -/
theorem noetherCharge_const_of_infinitesimal_invariance
    (L : Lagrangian n) (motion : Motion n) (generator rate : ℝ → Vector n)
    (hEL : ∀ t, IsEulerLagrange L motion 0 t)
    (hgenerator : ∀ t i, HasDerivAt (fun s => generator s i) (rate t i) t)
    (hinvariant : ∀ t,
      virtualWork (gradient (fun q => L q (motion.velocity t)) (motion.position t))
          (generator t) +
        virtualWork (conjugateMomentum L (motion.position t) (motion.velocity t)) (rate t) = 0) :
    ∀ a b, noetherCharge L motion generator a = noetherCharge L motion generator b := by
  have hz (t : ℝ) : HasDerivAt (noetherCharge L motion generator) 0 t := by
    rw [← hinvariant t]
    exact hasDerivAt_noetherCharge L motion generator rate t (hEL t) (hgenerator t)
  exact is_const_of_deriv_eq_zero (fun t => (hz t).differentiableAt) (fun t => (hz t).deriv)

/-- A Lagrangian-preserving variation gives the infinitesimal identity
when its first variation has the indicated position and velocity terms. -/
theorem noetherCharge_const_of_invariant_variation
    (L : Lagrangian n) (motion : Motion n) (generator rate : ℝ → Vector n)
    (position velocity : ℝ → ℝ → Vector n)
    (hEL : ∀ t, IsEulerLagrange L motion 0 t)
    (hgenerator : ∀ t i, HasDerivAt (fun s => generator s i) (rate t i) t)
    (hinvariant : ∀ t ε, L (position t ε) (velocity t ε) =
      L (motion.position t) (motion.velocity t))
    (hfirst : ∀ t, HasDerivAt (fun ε => L (position t ε) (velocity t ε))
      (virtualWork (gradient (fun q => L q (motion.velocity t)) (motion.position t))
          (generator t) +
        virtualWork (conjugateMomentum L (motion.position t) (motion.velocity t)) (rate t)) 0) :
    ∀ a b, noetherCharge L motion generator a = noetherCharge L motion generator b := by
  apply noetherCharge_const_of_infinitesimal_invariance L motion generator rate hEL hgenerator
  intro t
  have hconst : (fun ε => L (position t ε) (velocity t ε)) =
      fun _ => L (motion.position t) (motion.velocity t) := funext (hinvariant t)
  have hd := hfirst t
  rw [hconst] at hd
  exact hd.unique (hasDerivAt_const 0 _)

private theorem variation_chain (L : Lagrangian n)
    (q v a b : Vector n) (x : ℝ) (Q V : ℝ → Vector n)
    (hL : DifferentiableAt ℝ (fun z : Vector n × Vector n => L z.1 z.2) (q,v))
    (hQ : HasDerivAt Q a x) (hV : HasDerivAt V b x) (hq : Q x = q) (hv : V x = v) :
    HasDerivAt (fun s => L (Q s) (V s))
      (virtualWork (gradient (fun y => L y v) q) a +
        virtualWork (conjugateMomentum L q v) b) x := by
  classical
  let D := fderiv ℝ (fun z : Vector n × Vector n => L z.1 z.2) (q,v)
  have hd : HasFDerivAt (fun z : Vector n × Vector n => L z.1 z.2) D (q,v) :=
    hL.hasFDerivAt
  have h := hd.comp_hasDerivAt_of_eq x (HasDerivAt.prodMk hQ hV) (Prod.ext hq.symm hv.symm)
  have ha (i : Fin n) : gradient (fun y => L y v) q i = D (Pi.single i 1, 0) := by
    have hh := hd.comp q ((hasFDerivAt_id (𝕜 := ℝ) q).prodMk (hasFDerivAt_const v q))
    exact congrArg (fun F : Vector n →L[ℝ] ℝ => F (Pi.single i 1)) hh.fderiv
  have hb (i : Fin n) : conjugateMomentum L q v i = D (0, Pi.single i 1) := by
    have hh := hd.comp v ((hasFDerivAt_const q v).prodMk (hasFDerivAt_id (𝕜 := ℝ) v))
    exact congrArg (fun F : Vector n →L[ℝ] ℝ => F (Pi.single i 1)) hh.fderiv
  have coords (w : Vector n) : (∑ i : Fin n, w i • Pi.single i (1 : ℝ)) = w := by
    ext j
    simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, mul_ite]
  have decompose : D (a,b) = virtualWork (gradient (fun y => L y v) q) a +
      virtualWork (conjugateMomentum L q v) b := by
    have e : (a,b) = (∑ i : Fin n, a i • (Pi.single i (1 : ℝ), 0)) +
        (∑ i : Fin n, b i • (0, Pi.single i (1 : ℝ))) := by
      apply Prod.ext
      · simpa [Prod.fst_sum] using (coords a).symm
      · simpa [Prod.snd_sum] using (coords b).symm
    conv_lhs => rw [e]
    simp only [map_add, map_sum, map_smul, smul_eq_mul, virtualWork, ha, hb]
    simp only [mul_comm]
  exact h.congr_deriv decompose

/-- Exact fixed-time symmetry implies conservation by the chain rule. -/
theorem noetherCharge_const_of_invariant_lift
    (L : Lagrangian n) (motion : Motion n) (generator rate : ℝ → Vector n)
    (Q V : ℝ → ℝ → Vector n)
    (hEL : ∀ t, IsEulerLagrange L motion 0 t)
    (hgenerator : ∀ t i, HasDerivAt (fun s => generator s i) (rate t i) t)
    (hL : ∀ t, DifferentiableAt ℝ (fun z : Vector n × Vector n => L z.1 z.2)
      (motion.position t, motion.velocity t))
    (hq : ∀ t, Q t 0 = motion.position t)
    (hVtime : ∀ t ε, HasDerivAt (fun s => Q s ε) (V t ε) t)
    (hQ : ∀ t, HasDerivAt (Q t) (generator t) 0)
    (hV : ∀ t, HasDerivAt (V t) (rate t) 0)
    (hinvariant : ∀ t ε, L (Q t ε) (V t ε) = L (motion.position t) (motion.velocity t)) :
    ∀ a b, noetherCharge L motion generator a = noetherCharge L motion generator b := by
  apply noetherCharge_const_of_invariant_variation L motion generator rate Q V hEL hgenerator
    hinvariant
  intro t
  have hh := hVtime t 0
  rw [show (fun s => Q s 0) = motion.position from funext hq] at hh
  have hv := hh.unique (hasDerivAt_pi.mpr (motion.hasVelocity t))
  exact variation_chain L _ _ _ _ 0 _ _ (hL t) (hQ t) (hV t) (hq t) hv

/-- Energy for an autonomous Lagrangian. -/
noncomputable def lagrangianEnergy (L : Lagrangian n) (motion : Motion n) (t : ℝ) : ℝ :=
  noetherCharge L motion motion.velocity t - L (motion.position t) (motion.velocity t)

private theorem energy_derivative_zero (L : Lagrangian n) (motion : Motion n) (t : ℝ)
    (hEL : IsEulerLagrange L motion 0 t)
    (hL : DifferentiableAt ℝ (fun z : Vector n × Vector n => L z.1 z.2)
      (motion.position t, motion.velocity t)) :
    HasDerivAt (lagrangianEnergy L motion) 0 t := by
  have h := variation_chain L _ _ _ _ t _ _ hL
    (hasDerivAt_pi.mpr (motion.hasVelocity t)) (hasDerivAt_pi.mpr (motion.hasAcceleration t))
    rfl rfl
  have he := (hasDerivAt_noetherCharge L motion motion.velocity motion.acceleration t hEL
      (motion.hasAcceleration t)).sub h
  rw [sub_self] at he
  exact he

/-- Autonomous time translation conserves the Lagrangian energy. -/
theorem lagrangianEnergy_const (L : Lagrangian n) (motion : Motion n)
    (hEL : ∀ t, IsEulerLagrange L motion 0 t)
    (hL : ∀ t, DifferentiableAt ℝ (fun z : Vector n × Vector n => L z.1 z.2)
      (motion.position t, motion.velocity t)) :
    ∀ a b, lagrangianEnergy L motion a = lagrangianEnergy L motion b :=
  is_const_of_deriv_eq_zero
    (fun t => (energy_derivative_zero L motion t (hEL t) (hL t)).differentiableAt)
    (fun t => (energy_derivative_zero L motion t (hEL t) (hL t)).deriv)

/-- The time-shift and boundary-corrected Noether charge is constant under
first-order invariance of the transformed Lagrangian density. The initial
velocity numerator and time Jacobian are supplied directly. -/
theorem noetherCharge_const_of_normalized_time_boundary_variation
    (L : Lagrangian n) (motion : Motion n) (generator rate : ℝ → Vector n)
    (τ τRate B BRate : ℝ → ℝ) (Q U : ℝ → ℝ → Vector n)
    (J FRate : ℝ → ℝ → ℝ)
    (hEL : ∀ t, IsEulerLagrange L motion 0 t)
    (hL : ∀ t, DifferentiableAt ℝ (fun z : Vector n × Vector n => L z.1 z.2)
      (motion.position t, motion.velocity t))
    (hgenerator : ∀ t i, HasDerivAt (fun s => generator s i) (rate t i) t)
    (hτ : ∀ t, HasDerivAt τ (τRate t) t)
    (hB : ∀ t, HasDerivAt B (BRate t) t)
    (hUinitial : ∀ t, U t 0 = motion.velocity t)
    (hJinitial : ∀ t, J t 0 = 1)
    (hq : ∀ t, Q t 0 = motion.position t)
    (hQ : ∀ t, HasDerivAt (Q t) (generator t) 0)
    (hU : ∀ t, HasDerivAt (U t) (rate t) 0)
    (hJ : ∀ t, HasDerivAt (J t) (τRate t) 0)
    (hFRate : ∀ t, HasDerivAt (FRate t) (BRate t) 0)
    (hinvariant : ∀ t, ∀ᶠ ε in nhds (0 : ℝ),
      L (Q t ε) ((J t ε)⁻¹ • U t ε) * J t ε =
        L (motion.position t) (motion.velocity t) + FRate t ε) :
    ∀ a b, (noetherCharge L motion generator a - lagrangianEnergy L motion a * τ a - B a) =
      (noetherCharge L motion generator b - lagrangianEnergy L motion b * τ b - B b) := by
  have hz (t : ℝ) : HasDerivAt
      (fun s => noetherCharge L motion generator s - lagrangianEnergy L motion s * τ s - B s)
      0 t := by
    have hu := hUinitial t
    have hj := hJinitial t
    have hV : HasDerivAt (fun ε => (J t ε)⁻¹ • U t ε)
        (fun i => rate t i - motion.velocity t i * τRate t) 0 := by
      apply hasDerivAt_pi.mpr
      intro i
      have hi := hasDerivAt_pi.mp (hU t) i
      simpa [Pi.div_def, Pi.smul_apply, smul_eq_mul, ← div_eq_inv_mul, hu, hj] using
        hi.div (hJ t) (by simp [hj])
    have hvar := variation_chain L _ _ _ _ 0 _ _ (hL t) (hQ t) hV (hq t)
      (by simp [hj, hu])
    have hd := hvar.mul (hJ t)
    have hboundary := (hFRate t).const_add (L (motion.position t) (motion.velocity t))
    have hid := hd.unique (hboundary.congr_of_eventuallyEq (hinvariant t))
    have hcharge := hasDerivAt_noetherCharge L motion generator rate t (hEL t) (hgenerator t)
    have he := (energy_derivative_zero L motion t (hEL t) (hL t)).mul (hτ t)
    apply ((hcharge.sub he).sub (hB t)).congr_deriv
    simp only [hq, hu, hj, inv_one, one_smul, mul_one, zero_mul, zero_add] at hid ⊢
    simp only [lagrangianEnergy, noetherCharge, virtualWork, mul_sub, sub_mul,
      ← mul_assoc, Finset.sum_sub_distrib, Finset.sum_mul] at hid ⊢
    linarith
  exact is_const_of_deriv_eq_zero (fun t => (hz t).differentiableAt) (fun t => (hz t).deriv)

/-- Invariance of the transformed Lagrangian density up to a total time
derivative conserves the charge corrected by the time shift and boundary term.
Here J is the time Jacobian and U is the velocity before dividing by J. -/
theorem noetherCharge_const_of_time_boundary_variation
    (L : Lagrangian n) (motion : Motion n) (generator rate : ℝ → Vector n)
    (τ τRate B BRate : ℝ → ℝ) (Q U : ℝ → ℝ → Vector n)
    (T J F FRate : ℝ → ℝ → ℝ)
    (hEL : ∀ t, IsEulerLagrange L motion 0 t)
    (hL : ∀ t, DifferentiableAt ℝ (fun z : Vector n × Vector n => L z.1 z.2)
      (motion.position t, motion.velocity t))
    (hgenerator : ∀ t i, HasDerivAt (fun s => generator s i) (rate t i) t)
    (hτ : ∀ t, HasDerivAt τ (τRate t) t)
    (hB : ∀ t, HasDerivAt B (BRate t) t)
    (hQtime : ∀ t ε, HasDerivAt (fun s => Q s ε) (U t ε) t)
    (hTtime : ∀ t ε, HasDerivAt (fun s => T s ε) (J t ε) t)
    (_hTinitial : ∀ t, T t 0 = t)
    (_hTparam : ∀ t, HasDerivAt (T t) (τ t) 0)
    (_hFtime : ∀ t ε, HasDerivAt (fun s => F s ε) (FRate t ε) t)
    (hq : ∀ t, Q t 0 = motion.position t)
    (hQ : ∀ t, HasDerivAt (Q t) (generator t) 0)
    (hU : ∀ t, HasDerivAt (U t) (rate t) 0)
    (hJ : ∀ t, HasDerivAt (J t) (τRate t) 0)
    (_hF : ∀ t, HasDerivAt (F t) (B t) 0)
    (hFRate : ∀ t, HasDerivAt (FRate t) (BRate t) 0)
    (hinvariant : ∀ t, ∀ᶠ ε in nhds (0 : ℝ),
      L (Q t ε) ((J t ε)⁻¹ • U t ε) * J t ε =
        L (motion.position t) (motion.velocity t) + FRate t ε) :
    ∀ a b, (noetherCharge L motion generator a - lagrangianEnergy L motion a * τ a - B a) =
      (noetherCharge L motion generator b - lagrangianEnergy L motion b * τ b - B b) := by
  have hUinitial (t : ℝ) : U t 0 = motion.velocity t := by
    have h := hQtime t 0
    rw [show (fun s => Q s 0) = motion.position from funext hq] at h
    exact h.unique (hasDerivAt_pi.mpr (motion.hasVelocity t))
  have hJinitial (t : ℝ) : J t 0 = 1 := by
    have h := hTtime t 0
    rw [show (fun s => T s 0) = id from funext _hTinitial] at h
    exact h.unique (hasDerivAt_id t)
  exact noetherCharge_const_of_normalized_time_boundary_variation L motion generator rate
    τ τRate B BRate Q U J FRate hEL hL hgenerator hτ hB hUinitial hJinitial hq hQ hU hJ
    hFRate hinvariant

/-- A translation symmetry in one generalized coordinate conserves its
conjugate momentum. -/
theorem cyclic_conjugateMomentum_const
    (L : Lagrangian n) (motion : Motion n) (i : Fin n)
    (hEL : ∀ t, IsEulerLagrange L motion 0 t)
    (hsmooth : ∀ t, DifferentiableAt ℝ (fun q => L q (motion.velocity t)) (motion.position t))
    (hinvariant : ∀ (q v : Vector n) (ε : ℝ), L (q + ε • Pi.single i (1 : ℝ)) v = L q v) :
    ∀ a b, conjugateMomentum L (motion.position a) (motion.velocity a) i =
      conjugateMomentum L (motion.position b) (motion.velocity b) i := by
  have hz (t : ℝ) : HasDerivAt
      (fun s => conjugateMomentum L (motion.position s) (motion.velocity s) i) 0 t := by
    let basis : Vector n := Pi.single i 1
    have hpath : HasDerivAt (fun ε : ℝ => motion.position t + ε • basis) basis 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const basis).const_add (motion.position t)
    have hd := (hsmooth t).hasFDerivAt.comp_hasDerivAt_of_eq 0 hpath (by simp)
    have he : (fun ε : ℝ => L (motion.position t + ε • basis) (motion.velocity t)) =
        fun _ => L (motion.position t) (motion.velocity t) :=
      funext (hinvariant (motion.position t) (motion.velocity t))
    change HasDerivAt (fun ε : ℝ => L (motion.position t + ε • basis) (motion.velocity t))
      (gradient (fun q => L q (motion.velocity t)) (motion.position t) i) 0 at hd
    rw [he] at hd
    have hgradient := hd.unique (hasDerivAt_const 0 _)
    have h := hEL t i
    simpa [hgradient] using h
  exact is_const_of_deriv_eq_zero (fun t => (hz t).differentiableAt) (fun t => (hz t).deriv)

end LeanSolid.AnalyticalMechanics
