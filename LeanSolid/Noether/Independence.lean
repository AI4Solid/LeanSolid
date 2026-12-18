module

public import LeanSolid.Noether
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FunProp

/-! # Noether I, effective directions and independence in (13)

The coefficient rows are tested on arbitrary virtual Euler values. Their
independence need not imply functional independence of numerical charges
along an individual trajectory. -/

@[expose] public section
noncomputable section
open LeanSolid.Math
open scoped ContDiff
namespace LeanSolid.Noether

variable {d m ρ : ℕ} {α : Type*}

/-- The formal Euler pairing of a multiplier along a family of fields.
The last argument is an arbitrary vector in the dual field coordinates
identified with Cartesian coordinates. -/
def multiplierRow :
    (α → Vector d → Vector m) →ₗ[ℝ] (α → Vector d → Vector m → ℝ) where
  toFun v := fun a x e => ∑ j, e j * v a x j
  map_add' v w := by
    ext a x e
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' c v := by
    ext a x e
    simp [Finset.mul_sum, mul_left_comm]

theorem multiplierRow_injective :
    Function.Injective (multiplierRow (α := α) (m := m) (d := d)) := by
  intro v w h
  ext a x j
  have he := congrFun (congrFun (congrFun h a) x) (Pi.single j 1)
  simpa [multiplierRow, Pi.single_apply] using he

/-- Apply to the very basis returned by
`exists_family_noether_currents_of_graph_orbits`. Its formal divergence
rows are independent after removal of the common graph stabilizer. -/
theorem independent_noether_rows {σ : Type*}
    (T : Vector ρ →ₗ[ℝ] (α → Vector d → Vector m))
    (b : Module.Basis σ ℝ (LinearMap.range T)) :
    LinearIndependent ℝ (fun i => multiplierRow (b i : α → Vector d → Vector m)) := by
  let M := multiplierRow.comp (LinearMap.range T).subtype
  have hM : Function.Injective M :=
    multiplierRow_injective.comp (LinearMap.range T).subtype_injective
  exact b.linearIndependent.map' M (LinearMap.ker_eq_bot.mpr hM)

/-- For point transformations, testing all smooth graphs detects both
generator components. Constant graphs detect the vertical component,
and affine graphs of prescribed slope detect base motion. At least one
field coordinate is required for the slope test. -/
theorem point_generator_detected (a : Fin m)
    (ξ : Vector d → Vector m → Vector d) (η : Vector d → Vector m → Vector m)
    (h : ∀ u : Vector d → Vector m, ContDiff ℝ ∞ u → ∀ x,
      η x (u x) - fderiv ℝ u x (ξ x (u x)) = 0) :
    ∀ x z, ξ x z = 0 ∧ η x z = 0 := by
  intro x z
  have hv : η x z = 0 := by simpa using h (fun _ => z) contDiff_const x
  refine ⟨?_,hv⟩
  ext j
  let A : Vector d →L[ℝ] Vector m :=
    (ContinuousLinearMap.proj j).smulRight (Pi.single a 1)
  let u := fun y => z + A (y - x)
  have hu : ContDiff ℝ ∞ u := by unfold u; fun_prop
  have hx : u x = z := by simp [u]
  have hd : HasFDerivAt u A x := by
    exact (A.hasFDerivAt.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const x)).const_add z
  have he := h u hu x
  rw [hx,hv,hd.fderiv,zero_sub,neg_eq_zero] at he
  simpa [A] using congrFun he a

end LeanSolid.Noether
