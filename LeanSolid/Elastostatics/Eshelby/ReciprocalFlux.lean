module

public import LeanSolid.Elastostatics.Eshelby.EnclosingFlux
public import LeanSolid.Elastostatics.Eshelby.RegionInteraction
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Ring

/-! # Local reciprocal power and its divergence -/

@[expose] public section
namespace LeanSolid.Elastostatics.Eshelby
open LeanSolid.Math LeanSolid.ContinuumMechanics MeasureTheory
open scoped Matrix

private theorem local_power {n : ℕ} (x : Vector n) (σ : Vector n → Tensor n)
    (v : Vector n → Vector n)
    (hσ : ∀ i j, DifferentiableAt ℝ (fun x => σ x i j) x)
    (hv : ∀ i, DifferentiableAt ℝ (fun x => v x i) x) :
    spatialDivergence (stressPowerFlux σ v) x =
      v x ⬝ᵥ tensorDivergence σ x + contract (σ x) (deformationGradient v x) := by
  have hsum (j : Fin n) :
      partialDeriv (fun y => stressPowerFlux σ v y j) j x =
        ∑ i, partialDeriv (fun y => σ y i j * v y i) j x := by
    change partialDeriv (fun y => ∑ i, σ y i j * v y i) j x = _
    unfold partialDeriv
    have hd : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        DifferentiableAt ℝ (fun y => σ y i j * v y i) x :=
      fun i _ => (hσ i j).mul (hv i)
    exact (congrArg (fun f : Vector n →L[ℝ] ℝ => f (Pi.single j 1))
      (fderiv_fun_sum hd)).trans (sum_apply _ _ _)
  have hp (i j : Fin n) :
      partialDeriv (fun y => σ y i j * v y i) j x =
        partialDeriv (fun y => σ y i j) j x * v x i +
        σ x i j * partialDeriv (fun y => v y i) j x :=
    by
      unfold partialDeriv
      rw [fderiv_fun_mul (hσ i j) (hv i)]
      simp [mul_comm, add_comm]
  change (∑ j, partialDeriv (fun y => stressPowerFlux σ v y j) j x) = _
  simp only [hsum, hp]
  rw [Finset.sum_comm]
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, dotProduct, tensorDivergence,
    contract, deformationGradient, Matrix.of_apply]
  congr 1
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _


noncomputable def reciprocalFlux (σ β : Vector 3 → Tensor 3)
    (u v : Vector 3 → Vector 3) (x : Vector 3) : Vector 3 :=
  stressPowerFlux σ v x - stressPowerFlux β u x

theorem reciprocalFlux_normal (σ β : Vector 3 → Tensor 3) (u v : Vector 3 → Vector 3)
    (x n : Vector 3) :
    reciprocalFlux σ β u v x ⬝ᵥ n = v x ⬝ᵥ (σ x *ᵥ n) - u x ⬝ᵥ (β x *ᵥ n) := by
  rw [reciprocalFlux, sub_dotProduct, stressPowerFlux_dot_normal, stressPowerFlux_dot_normal]

theorem reciprocal_density (lam mu : ℝ) (G H P : Tensor 3) (hp : P.transpose = P) :
    contract (LinearElasticity.stress lam mu (symPart G - P)) H -
      contract (LinearElasticity.stress lam mu (symPart H)) G =
      -contract (LinearElasticity.stress lam mu (symPart H)) P := by
  have hs (A B : Tensor 3) (hA : A.transpose = A) :
      contract (LinearElasticity.stress lam mu A) B =
        contract (LinearElasticity.stress lam mu (symPart B)) A := by
    rw [LinearElasticity.stress_contract_comm lam mu (symPart B) A,
      contract_comm _ B, contract_comm _ (symPart B),
      contract_symPart_of_symmetric _ _ (LinearElasticity.stress_transpose lam mu A hA)]
  rw [hs _ H (by rw [Matrix.transpose_sub, symPart_transpose, hp]),
    sub_eq_add_neg (symPart G), ← neg_one_smul ℝ P, contract_add_right, contract_smul_right]
  have he := contract_symPart_of_symmetric G _
    (LinearElasticity.stress_transpose lam mu (symPart H) (symPart_transpose H))
  rw [contract_comm _ (symPart G), he, contract_comm G]
  ring

theorem power_smooth (σ : Vector 3 → Tensor 3) (v : Vector 3 → Vector 3)
    (x : Vector 3) (hσ : ∀ i j, ContDiffAt ℝ 1 (fun y => σ y i j) x)
    (hv : ∀ i, ContDiffAt ℝ 1 (fun y => v y i) x) (j : Fin 3) :
    ContDiffAt ℝ 1 (fun y => stressPowerFlux σ v y j) x := by
  change ContDiffAt ℝ 1 (fun y => ∑ i, σ y i j * v y i) x
  exact ContDiffAt.sum fun i _ => (hσ i j).mul (hv i)

theorem reciprocalFlux_divergence (lam mu : ℝ) (σ β : Vector 3 → Tensor 3)
    (u v : Vector 3 → Vector 3) (x : Vector 3)
    (hσ : ∀ i j, ContDiffAt ℝ 1 (fun y => σ y i j) x)
    (hβ : ∀ i j, ContDiffAt ℝ 1 (fun y => β y i j) x)
    (hu : ∀ i, ContDiffAt ℝ 1 (fun y => u y i) x)
    (hv : ∀ i, ContDiffAt ℝ 1 (fun y => v y i) x)
    (hd : tensorDivergence σ x = 0) (he : tensorDivergence β x = 0)
    (ha : σ x = LinearElasticity.stress lam mu (symPart (deformationGradient u x)))
    (hb : β x = LinearElasticity.stress lam mu (symPart (deformationGradient v x))) :
    spatialDivergence (reciprocalFlux σ β u v) x = 0 := by
  have hsub : spatialDivergence (reciprocalFlux σ β u v) x =
      spatialDivergence (stressPowerFlux σ v) x - spatialDivergence (stressPowerFlux β u) x := by
    change (∑ j, partialDeriv (fun y => stressPowerFlux σ v y j - stressPowerFlux β u y j) j x) =
      (∑ j, partialDeriv (fun y => stressPowerFlux σ v y j) j x) -
      ∑ j, partialDeriv (fun y => stressPowerFlux β u y j) j x
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold partialDeriv
    rw [fderiv_fun_sub ((power_smooth σ v x hσ hv j).differentiableAt one_ne_zero)
      ((power_smooth β u x hβ hu j).differentiableAt one_ne_zero), sub_apply]
  rw [hsub, local_power x σ v (fun i j => (hσ i j).differentiableAt one_ne_zero)
    (fun i => (hv i).differentiableAt one_ne_zero),
    local_power x β u (fun i j => (hβ i j).differentiableAt one_ne_zero)
    (fun i => (hu i).differentiableAt one_ne_zero), hd, he, dotProduct_zero, dotProduct_zero,
    zero_add, zero_add, ha, hb]
  simpa [contract] using reciprocal_density lam mu (deformationGradient u x)
    (deformationGradient v x) 0 (by simp)

theorem weighted_work (χ : Vector 3 → ℝ) (v : Vector 3 → Vector 3) (σ : Tensor 3)
    (x : Vector 3) (hc : DifferentiableAt ℝ χ x)
    (hv : ∀ i, DifferentiableAt ℝ (fun y => v y i) x) :
    contract σ (deformationGradient (fun y => χ y • v y) x) =
      χ x * contract σ (deformationGradient v x) + v x ⬝ᵥ (σ *ᵥ coordinateGradient χ x) := by
  have he (i j : Fin 3) :
      deformationGradient (fun y => χ y • v y) x i j =
        χ x * deformationGradient v x i j + v x i * coordinateGradient χ x j := by
    change fderiv ℝ (fun y => χ y * v y i) x (Pi.single j 1) = _
    rw [fderiv_fun_mul hc (hv i), add_apply, smul_apply, smul_apply]
    rfl
  unfold contract
  simp only [he, Matrix.mulVec, dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem weighted_divergence (χ : Vector 3 → ℝ) (β : Vector 3 → Tensor 3)
    (x : Vector 3) (hc : DifferentiableAt ℝ χ x)
    (hb : ∀ i j, DifferentiableAt ℝ (fun y => β y i j) x) (hd : tensorDivergence β x = 0) :
    tensorDivergence (fun y => χ y • β y) x = β x *ᵥ coordinateGradient χ x := by
  have he (i j : Fin 3) : partialDeriv (fun y => (χ y • β y) i j) j x =
      χ x * partialDeriv (fun y => β y i j) j x + β x i j * coordinateGradient χ x j := by
    change fderiv ℝ (fun y => χ y * β y i j) x (Pi.single j 1) = _
    rw [fderiv_fun_mul hc (hb i j), add_apply, smul_apply, smul_apply]
    rfl
  funext i
  unfold tensorDivergence
  simp_rw [he]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  change χ x * tensorDivergence β x i + _ = _
  rw [hd, Pi.zero_apply, mul_zero, zero_add]
  rfl

end LeanSolid.Elastostatics.Eshelby
