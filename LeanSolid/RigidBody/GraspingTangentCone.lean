module

public import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.Linarith

/-! # Positive tangent cones at local contact faces -/

@[expose] public section

namespace LeanSolid.RigidBody.Grasping

open Filter Set
open scoped Topology NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If the local intersection of finitely many inward inequalities is
inside the body, every velocity with nonnegative rates is a positive
tangent direction, provided the faces admit a common strict direction. -/
theorem mem_posTangentConeAt_of_local_face_intersection
    {ι : Type*} [Fintype ι] (body : Set E) (p v w : E)
    (face : ι → E → ℝ) (D : ι → E →L[ℝ] ℝ)
    (hderiv : ∀ i, HasFDerivAt (face i) (D i) p)
    (hbody : ∀ᶠ x in nhds p, (∀ i, face i p ≤ face i x) → x ∈ body)
    (hv : ∀ i, 0 ≤ D i v) (hw : ∀ i, 0 < D i w) :
    v ∈ tangentConeAt ℝ≥0 body p := by
  have hstrict (u : E) (hu : ∀ i, 0 < D i u) :
      u ∈ tangentConeAt ℝ≥0 body p := by
    have hs : ∀ᶠ t in nhdsWithin (0 : ℝ) (Ioi 0),
        ∀ i, face i p ≤ face i (p + t • u) := by
      rw [Filter.eventually_all]
      intro i
      let path : ℝ → E := fun t => p + t • u
      have hpath : HasDerivAt path u 0 := by
        simpa [path] using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add p
      have hp : path 0 = p := by simp [path]
      have hd := (hderiv i).comp_hasDerivAt_of_eq 0 hpath hp.symm
      have hs := ((hasDerivWithinAt_iff_tendsto_slope' (s := Ioi (0 : ℝ))
        (lt_irrefl (0 : ℝ))).mp hd.hasDerivWithinAt).eventually
          (IsOpen.mem_nhds isOpen_Ioi (hu i))
      filter_upwards [hs, self_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := (0 : ℝ))]
        with t ht htpos
      rw [slope_def_field, sub_zero] at ht
      have hpos : 0 < face i (path t) - face i (path 0) := by
        simpa only [zero_mul, Function.comp_apply] using (lt_div_iff₀ (show 0 < t from htpos)).mp ht
      exact le_of_lt (sub_pos.mp (by simpa only [hp] using hpos))
    have hpath : Tendsto (fun t : ℝ => p + t • u) (nhds (0 : ℝ)) (nhds p) :=
      (continuous_const.add (continuous_id.smul continuous_const)).tendsto' _ _ (by simp)
    have hmem := hpath.eventually hbody
    apply mem_tangentConeAt_of_add_smul_mem
      (c := fun t : ℝ≥0 => t)
      (tendsto_id'.mpr (nhdsGT_le_nhdsNE (0 : ℝ≥0)))
    have hcoe : Tendsto (fun t : ℝ≥0 => (t : ℝ)) (nhdsWithin 0 (Ioi 0))
        (nhdsWithin 0 (Ioi 0)) := by
      apply tendsto_nhdsWithin_iff.mpr
      constructor
      · exact (NNReal.continuous_coe.tendsto' _ _ rfl).mono_left nhdsWithin_le_nhds
      · exact self_mem_nhdsWithin
    filter_upwards [hcoe.eventually hs, (hcoe.mono_right nhdsWithin_le_nhds).eventually hmem] with t hface hn
    exact hn hface
  have hclosed : IsClosed (tangentConeAt ℝ≥0 body p) := by
    rw [tangentConeAt_eq_biInter_closure]
    exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_closure
  have ht : Tendsto (fun t : ℝ => v + t • w) (nhdsWithin (0 : ℝ) (Ioi 0)) (nhds v) :=
    ((continuous_const.add (continuous_id.smul continuous_const)).tendsto' _ _ (by simp)).mono_left
      nhdsWithin_le_nhds
  apply hclosed.mem_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := (0 : ℝ))] with t htpos
  apply hstrict
  intro i
  rw [map_add, map_smul, smul_eq_mul]
  exact add_pos_of_nonneg_of_pos (hv i) (mul_pos htpos (hw i))

/-- At a regular local intersection the positive tangent cone is exactly
the intersection of the linearized inward halfspaces. -/
theorem mem_posTangentConeAt_iff_of_local_face_intersection
    {ι : Type*} [Fintype ι] (body : Set E) (p v w : E)
    (face : ι → E → ℝ) (D : ι → E →L[ℝ] ℝ)
    (hderiv : ∀ i, HasFDerivAt (face i) (D i) p)
    (hbody : ∀ᶠ x in nhds p, x ∈ body ↔ ∀ i, face i p ≤ face i x)
    (hw : ∀ i, 0 < D i w) :
    v ∈ tangentConeAt ℝ≥0 body p ↔ ∀ i, 0 ≤ D i v := by
  constructor
  · intro hv i
    have hmin : IsLocalMinOn (face i) body p := by
      filter_upwards [hbody.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
        with x hx hxbody
      exact (hx.mp hxbody) i
    exact hmin.hasFDerivWithinAt_nonneg (hderiv i).hasFDerivWithinAt hv
  · intro hv
    exact mem_posTangentConeAt_of_local_face_intersection body p v w face D hderiv
      (hbody.mono fun _ h => h.mpr) hv hw

/-- At a concave union, a direction into either constituent face already
gives a tangent direction of the body. It may be grazing on that face. -/
theorem mem_posTangentConeAt_of_local_face_union
    (body : Set E) (p v : E) (f g : E → ℝ) (Df Dg : E →L[ℝ] ℝ)
    (hf : HasFDerivAt f Df p) (hg : HasFDerivAt g Dg p)
    (hbody : ∀ᶠ x in nhds p, (f p ≤ f x ∨ g p ≤ g x) → x ∈ body)
    (hDf : ∃ w, 0 < Df w) (hDg : ∃ w, 0 < Dg w)
    (hv : 0 ≤ Df v ∨ 0 ≤ Dg v) :
    v ∈ tangentConeAt ℝ≥0 body p := by
  have single (face : E → ℝ) (D : E →L[ℝ] ℝ) (hd : HasFDerivAt face D p)
      (hm : ∀ᶠ x in nhds p, face p ≤ face x → x ∈ body)
      (hstrict : ∃ w, 0 < D w) (hn : 0 ≤ D v) :
      v ∈ tangentConeAt ℝ≥0 body p := by
    obtain ⟨w, hw⟩ := hstrict
    exact mem_posTangentConeAt_of_local_face_intersection (ι := Unit) body p v w
      (fun _ => face) (fun _ => D) (fun _ => hd)
      (hm.mono fun _ h hc => h (hc ())) (fun _ => hn) (fun _ => hw)
  exact hv.elim
    (single f Df hf (hbody.mono fun _ h hs => h (Or.inl hs)) hDf)
    (single g Dg hg (hbody.mono fun _ h hs => h (Or.inr hs)) hDg)

end LeanSolid.RigidBody.Grasping
