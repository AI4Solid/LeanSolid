module

public import LeanSolid.Elastostatics.Eshelby.ExteriorDisplacement
public import LeanSolid.Elastostatics.Eshelby.KelvinKernel
public import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! # Semiaxis scaling between normalized and physical equators -/

@[expose] public section

namespace LeanSolid.Elastostatics.Eshelby

open LeanSolid.Math
open scoped Matrix

local notation "E" => EuclideanSpace ℝ (Fin 3)

/-- The linear part of the ball-to-ellipsoid map applied to a direction. -/
noncomputable def physicalDirection (e : Ellipsoid) (u : Vector 3) : Vector 3 :=
  fun i => e.semiaxis i * u i

/-- A frequency scaled by the reciprocal semiaxes pairs with the physical
observation direction exactly as in normalized coordinates. -/
theorem reciprocalDirection_dot_physicalDirection (e : Ellipsoid) (z : E) (u : Vector 3) :
    reciprocalDirection e z ⬝ᵥ physicalDirection e u = z.ofLp ⬝ᵥ u := by
  apply Finset.sum_congr rfl
  intro i _
  simp only [reciprocalDirection, physicalDirection]
  field_simp [(e.semiaxis_pos i).ne']

/-- The cross product after reciprocal semiaxis scaling is the original cross
product scaled by the cofactor matrix. -/
theorem reciprocalDirection_cross (e : Ellipsoid) (v w : E) :
    reciprocalDirection e v ⨯₃ reciprocalDirection e w =
      (∏ i, e.semiaxis i)⁻¹ • physicalDirection e (v.ofLp ⨯₃ w.ofLp) := by
  funext i
  have h₀ := (e.semiaxis_pos 0).ne'
  have h₁ := (e.semiaxis_pos 1).ne'
  have h₂ := (e.semiaxis_pos 2).ne'
  fin_cases i <;>
    simp [cross_apply, reciprocalDirection, physicalDirection, Fin.prod_univ_three] <;>
    field_simp [h₀, h₁, h₂]

/-- The planar area factor of reciprocal semiaxis scaling is the length of
the transformed cross product divided by the semiaxis product. -/
theorem norm_reciprocalDirection_cross (e : Ellipsoid) (v w : E) :
    ‖(WithLp.toLp 2 (reciprocalDirection e v ⨯₃ reciprocalDirection e w) : E)‖ =
      ‖(WithLp.toLp 2 (physicalDirection e (v.ofLp ⨯₃ w.ofLp)) : E)‖ /
        ∏ i, e.semiaxis i := by
  have hpos : 0 < ∏ i, e.semiaxis i := Finset.prod_pos fun i _ => e.semiaxis_pos i
  rw [reciprocalDirection_cross]
  change ‖(∏ i, e.semiaxis i)⁻¹ •
    (WithLp.toLp 2 (physicalDirection e (v.ofLp ⨯₃ w.ofLp)) : E)‖ = _
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hpos.le), div_eq_inv_mul]

/-- A full azimuth rotation preserves the oriented area vector of its two
generating directions. -/
theorem cross_equator_tangent (v w : Vector 3) (φ : ℝ) :
    (fun i => Real.cos φ * v i + Real.sin φ * w i) ⨯₃
      (fun i => -Real.sin φ * v i + Real.cos φ * w i) = v ⨯₃ w := by
  have h (i j : Fin 3) :
      (Real.cos φ * v i + Real.sin φ * w i) * (-Real.sin φ * v j + Real.cos φ * w j) -
        (Real.cos φ * v j + Real.sin φ * w j) * (-Real.sin φ * v i + Real.cos φ * w i) =
        v i * w j - v j * w i := by
    calc
      _ = (Real.sin φ ^ 2 + Real.cos φ ^ 2) * (v i * w j - v j * w i) := by ring
      _ = _ := by rw [Real.sin_sq_add_cos_sq, one_mul]
  funext i
  fin_cases i <;> apply h

/-- The planar determinant in product coordinates is the determinant of
the two coordinate columns. -/
theorem det_planarContinuousLinearMap (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) :
    L.det = (L (1, 0)).1 * (L (0, 1)).2 - (L (0, 1)).1 * (L (1, 0)).2 := by
  let a := L (1, 0)
  let b := L (0, 1)
  let M : Matrix (Fin 2) (Fin 2) ℝ := !![a.1, b.1; a.2, b.2]
  have hL : L = (Matrix.toLin (Module.Basis.finTwoProd ℝ)
      (Module.Basis.finTwoProd ℝ) M).toContinuousLinearMap := by
    dsimp only [M]
    rw [Matrix.toLin_finTwoProd_toContinuousLinearMap]
    apply ContinuousLinearMap.ext
    intro p
    have hp : p = p.1 • ((1, 0) : ℝ × ℝ) + p.2 • ((0, 1) : ℝ × ℝ) := by
      apply Prod.ext <;> simp
    conv_lhs => rw [hp, map_add, map_smul, map_smul]
    change (p.1 * a.1 + p.2 * b.1, p.1 * a.2 + p.2 * b.2) =
      (a.1 * p.1 + b.1 * p.2, a.2 * p.1 + b.2 * p.2)
    simp only [mul_comm]
  calc
    L.det = M.det := by rw [hL, LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin]
    _ = _ := Matrix.det_fin_two_of _ _ _ _

/-- In an orthonormal physical plane the planar determinant multiplies the
oriented area vector of the two basis vectors. -/
theorem cross_equatorEmbedding_columns (B : OrthonormalBasis (Fin 3) ℝ E)
    (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) :
    (equatorEmbedding B (L (1, 0))).ofLp ⨯₃ (equatorEmbedding B (L (0, 1))).ofLp =
      L.det • ((B 0).ofLp ⨯₃ (B 1).ofLp) := by
  rw [det_planarContinuousLinearMap]
  let a := L (1, 0)
  let b := L (0, 1)
  have h (i j : Fin 3) :
      (a.1 * B 0 i + a.2 * B 1 i) * (b.1 * B 0 j + b.2 * B 1 j) -
        (a.1 * B 0 j + a.2 * B 1 j) * (b.1 * B 0 i + b.2 * B 1 i) =
        (a.1 * b.2 - b.1 * a.2) * (B 0 i * B 1 j - B 0 j * B 1 i) := by ring
  funext i
  fin_cases i <;> apply h

/-- Two vectors of an orthonormal frame determine a unit area vector. -/
theorem norm_cross_orthonormalEquator (B : OrthonormalBasis (Fin 3) ℝ E) :
    ‖(WithLp.toLp 2 ((B 0).ofLp ⨯₃ (B 1).ofLp) : E)‖ = 1 := by
  have hd (x y : E) : x.ofLp ⬝ᵥ y.ofLp = inner ℝ x y := by
    simp [dotProduct, PiLp.inner_apply, mul_comm]
  have ht := cross_dot_cross (B 0).ofLp (B 1).ofLp (B 0).ofLp (B 1).ofLp
  have horth : inner ℝ (B 0) (B 1) = 0 := B.orthonormal.inner_eq_zero (by decide)
  have horth' : inner ℝ (B 1) (B 0) = 0 := by rwa [real_inner_comm]
  let z : E := WithLp.toLp 2 ((B 0).ofLp ⨯₃ (B 1).ofLp)
  change z.ofLp ⬝ᵥ z.ofLp = _ at ht
  simp only [hd, real_inner_self_eq_norm_sq, B.norm_eq_one, horth, horth', one_pow,
    one_mul, mul_zero, sub_zero] at ht
  nlinarith [norm_nonneg z]

/-- The oriented unit area vector of the equator agrees with its normal
up to orientation, so their lengths agree after semiaxis scaling. -/
theorem norm_physicalDirection_cross_orthonormalEquator (e : Ellipsoid)
    (B : OrthonormalBasis (Fin 3) ℝ E) :
    ‖(WithLp.toLp 2 (physicalDirection e ((B 0).ofLp ⨯₃ (B 1).ofLp)) : E)‖ =
      ‖(WithLp.toLp 2 (physicalDirection e (B 2).ofLp) : E)‖ := by
  let z : E := WithLp.toLp 2 ((B 0).ofLp ⨯₃ (B 1).ofLp)
  have hd (x y : E) : inner ℝ x y = x.ofLp ⬝ᵥ y.ofLp := by
    simp [dotProduct, PiLp.inner_apply, mul_comm]
  have hz₀ : B.repr z 0 = 0 := by
    rw [B.repr_apply_apply, hd]
    exact dot_self_cross _ _
  have hz₁ : B.repr z 1 = 0 := by
    rw [B.repr_apply_apply, hd]
    exact dot_cross_self _ _
  let s := B.repr z 2
  have hz : z = s • B 2 := by
    have h := B.sum_repr z
    simp only [Fin.sum_univ_three, hz₀, hz₁, zero_smul, zero_add] at h
    exact h.symm
  have hs : |s| = 1 := by
    have hn : ‖z‖ = 1 := norm_cross_orthonormalEquator B
    rwa [hz, norm_smul, B.norm_eq_one, mul_one, Real.norm_eq_abs] at hn
  have he : physicalDirection e z.ofLp = s • physicalDirection e (B 2).ofLp := by
    rw [hz]
    funext i
    change e.semiaxis i * (s * B 2 i) = s * (e.semiaxis i * B 2 i)
    ring
  change ‖(WithLp.toLp 2 (physicalDirection e z.ofLp) : E)‖ = _
  rw [he]
  change ‖s • (WithLp.toLp 2 (physicalDirection e (B 2).ofLp) : E)‖ = _
  rw [norm_smul, Real.norm_eq_abs, hs, one_mul]

/-- The determinant of the coordinate representation of reciprocal semiaxis
scaling equals the area ratio on the underlying plane. -/
theorem abs_det_equatorScaling (e : Ellipsoid) (B : OrthonormalBasis (Fin 3) ℝ E)
    (v w : E) (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))
    (hv : (equatorEmbedding B (L (1, 0))).ofLp = reciprocalDirection e v)
    (hw : (equatorEmbedding B (L (0, 1))).ofLp = reciprocalDirection e w) :
    |L.det| = ‖(WithLp.toLp 2 (physicalDirection e (v.ofLp ⨯₃ w.ofLp)) : E)‖ /
      ∏ i, e.semiaxis i := by
  have h := cross_equatorEmbedding_columns B L
  rw [hv, hw] at h
  have hh := congrArg (fun x : Vector 3 => ‖(WithLp.toLp 2 x : E)‖) h
  change ‖(WithLp.toLp 2 (reciprocalDirection e v ⨯₃ reciprocalDirection e w) : E)‖ =
    ‖L.det • (WithLp.toLp 2 ((B 0).ofLp ⨯₃ (B 1).ofLp) : E)‖ at hh
  rw [norm_smul, norm_cross_orthonormalEquator B, mul_one, Real.norm_eq_abs,
    norm_reciprocalDirection_cross] at hh
  exact hh.symm

/-- Reciprocal semiaxis scaling as a continuous linear map. -/
noncomputable def reciprocalDirectionMap (e : Ellipsoid) : E →L[ℝ] E :=
  ({ toFun := fun z => WithLp.toLp 2 (reciprocalDirection e z)
     map_add' := fun v w => by
       apply WithLp.ofLp_injective 2
       funext i
       exact add_div _ _ _
     map_smul' := fun c v => by
       apply WithLp.ofLp_injective 2
       funext i
       exact mul_div_assoc _ _ _ } : E →ₗ[ℝ] E).toContinuousLinearMap

theorem reciprocalDirectionMap_injective (e : Ellipsoid) :
    Function.Injective (reciprocalDirectionMap e) := by
  intro v w h
  apply WithLp.ofLp_injective 2
  funext i
  have hi : v i / e.semiaxis i = w i / e.semiaxis i :=
    congrArg (fun z : E => z i) h
  exact (div_left_inj₀ (e.semiaxis_pos i).ne').mp hi

/-- The first two basis components recover any vector perpendicular to the
third basis vector. -/
theorem equatorEmbedding_repr_of_inner_eq_zero (B : OrthonormalBasis (Fin 3) ℝ E)
    (z : E) (hz : inner ℝ (B 2) z = 0) :
    equatorEmbedding B (B.repr z 0, B.repr z 1) = z := by
  have h := B.sum_repr z
  rw [Fin.sum_univ_three, show B.repr z 2 = 0 by rwa [B.repr_apply_apply], zero_smul, add_zero] at h
  exact h

/-- Reciprocal scaling identifies the normalized equator with the physical
equator when their frame normals are related by direct semiaxis scaling. -/
theorem exists_equatorScaling_equiv (e : Ellipsoid)
    (B C : OrthonormalBasis (Fin 3) ℝ E) (c : ℝ)
    (hC : C 2 = c • (WithLp.toLp 2 (physicalDirection e (B 2).ofLp) : E)) :
    ∃ L : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ), ∀ p,
      equatorEmbedding C (L p) = reciprocalDirectionMap e (equatorEmbedding B p) := by
  let A := (reciprocalDirectionMap e).comp (equatorEmbedding B)
  let P := ((EuclideanSpace.proj (𝕜 := ℝ) 0).prod (EuclideanSpace.proj (𝕜 := ℝ) 1)).comp
    C.repr.toContinuousLinearEquiv.toContinuousLinearMap
  let M := P.comp A
  have hdot (v w : E) : inner ℝ v w = v.ofLp ⬝ᵥ w.ofLp := by
    simp [dotProduct, PiLp.inner_apply, mul_comm]
  have hframe (p : ℝ × ℝ) : inner ℝ (B 2) (equatorEmbedding B p) = 0 := by
    change inner ℝ (B 2) (p.1 • B 0 + p.2 • B 1) = 0
    have h₀ : inner ℝ (B 2) (B 0) = 0 := B.orthonormal.inner_eq_zero (by decide)
    have h₁ : inner ℝ (B 2) (B 1) = 0 := B.orthonormal.inner_eq_zero (by decide)
    simp [inner_add_right, real_inner_smul_right, h₀, h₁]
  have hA (p : ℝ × ℝ) : inner ℝ (C 2) (A p) = 0 := by
    rw [hC, real_inner_smul_left, real_inner_comm (A p), hdot]
    change c * (reciprocalDirection e (equatorEmbedding B p) ⬝ᵥ
      physicalDirection e (B 2).ofLp) = 0
    rw [reciprocalDirection_dot_physicalDirection, ← hdot, real_inner_comm, hframe, mul_zero]
  have hM (p : ℝ × ℝ) : equatorEmbedding C (M p) = A p :=
    equatorEmbedding_repr_of_inner_eq_zero C (A p) (hA p)
  have hB : Function.Injective (equatorEmbedding B) := by
    intro p q hpq
    have hz : equatorEmbedding B (p - q) = 0 := by rw [map_sub, hpq, sub_self]
    have hh := equatorEmbedding_dot_self B (p - q)
    rw [hz] at hh
    have hn : (p - q).1 ^ 2 + (p - q).2 ^ 2 = 0 := by simpa using hh.symm
    apply sub_eq_zero.mp
    apply Prod.ext <;> change _ = (0 : ℝ) <;>
      nlinarith [sq_nonneg (p - q).1, sq_nonneg (p - q).2]
  have hi : Function.Injective M := by
    intro p q h
    apply hB
    apply reciprocalDirectionMap_injective e
    exact (hM p).symm.trans ((congrArg (equatorEmbedding C) h).trans (hM q))
  let L := (LinearEquiv.ofBijective M.toLinearMap
    ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩).toContinuousLinearEquiv
  exact ⟨L, hM⟩

/-- The normalized ellipsoidal equator integral gives the physical Kelvin
value after multiplication by the semiaxis area factor. -/
theorem integral_inverseAcoustic_scaledEquator (e : Ellipsoid) (lam mu : ℝ)
    (hμ : mu ≠ 0) (hLong : lam + 2 * mu ≠ 0) (B C : OrthonormalBasis (Fin 3) ℝ E)
    (c : ℝ) (hC : C 2 = c • (WithLp.toLp 2 (physicalDirection e (B 2).ofLp) : E))
    (j k : Fin 3) :
    (‖(WithLp.toLp 2 (physicalDirection e ((B 0).ofLp ⨯₃ (B 1).ofLp)) : E)‖ /
      ∏ i, e.semiaxis i) * (∫ φ in (0 : ℝ)..(2 * Real.pi), inverseAcoustic lam mu
        (reciprocalDirection e (equatorEmbedding B (Real.cos φ, Real.sin φ))) j k) =
      (8 * Real.pi ^ 2) * kelvinKernel lam mu (C 2) j k := by
  obtain ⟨L, hL⟩ := exists_equatorScaling_equiv e B C c hC
  have hcols (p : ℝ × ℝ) : (equatorEmbedding C (L p)).ofLp =
      reciprocalDirection e (equatorEmbedding B p) := congrArg WithLp.ofLp (hL p)
  have hv : equatorEmbedding B (1, 0) = B 0 := by
    change (1 : ℝ) • B 0 + (0 : ℝ) • B 1 = _
    simp
  have hw : equatorEmbedding B (0, 1) = B 1 := by
    change (0 : ℝ) • B 0 + (1 : ℝ) • B 1 = _
    simp
  have hd := abs_det_equatorScaling e C (B 0) (B 1) L.toContinuousLinearMap
    (by change (equatorEmbedding C (L (1, 0))).ofLp = _; rw [hcols, hv])
    (by change (equatorEmbedding C (L (0, 1))).ofLp = _; rw [hcols, hw])
  have h := integral_inverseAcoustic_equatorEmbedding_linearEquiv lam mu hμ hLong C L j k
  simpa only [hd, hcols] using h

/-- The normalized equator integral equals the Kelvin kernel at the
physical observation vector times the semiaxis product and `8π²`. -/
theorem integral_inverseAcoustic_scaledEquator_eq_kelvin (e : Ellipsoid) (lam mu : ℝ)
    (hμ : mu ≠ 0) (hLong : lam + 2 * mu ≠ 0) (B : OrthonormalBasis (Fin 3) ℝ E)
    (j k : Fin 3) :
    (∫ φ in (0 : ℝ)..(2 * Real.pi), inverseAcoustic lam mu
      (reciprocalDirection e (equatorEmbedding B (Real.cos φ, Real.sin φ))) j k) =
      (8 * Real.pi ^ 2) * (∏ i, e.semiaxis i) * kelvinKernel lam mu
        (WithLp.toLp 2 (physicalDirection e (B 2).ofLp)) j k := by
  let z : E := WithLp.toLp 2 (physicalDirection e (B 2).ofLp)
  have hz : z ≠ 0 := by
    intro h
    have he : B 2 = 0 := by
      apply WithLp.ofLp_injective 2
      funext i
      have hi : e.semiaxis i * B 2 i = 0 := congrArg (fun x : E => x i) h
      exact (mul_eq_zero.mp hi).resolve_left (e.semiaxis_pos i).ne'
    simpa [he] using B.norm_eq_one 2
  have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz
  let u : E := ‖z‖⁻¹ • z
  have hu : ‖u‖ = 1 := by
    simp only [u, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), inv_mul_cancel₀ hr.ne']
  let S := EuclideanSpace.basisFun (Fin 3) ℝ
  have hn : ‖S 2‖ = ‖u‖ := (S.norm_eq_one 2).trans hu.symm
  let T : E ≃ₗᵢ[ℝ] E := (ℝ ∙ (S 2 - u))ᗮ.reflection
  let C := S.map T
  have hC : C 2 = u := Submodule.reflection_sub hn
  have h := integral_inverseAcoustic_scaledEquator e lam mu hμ hLong B C ‖z‖⁻¹ hC j k
  rw [norm_physicalDirection_cross_orthonormalEquator, hC] at h
  change ‖z‖ / (∏ i, e.semiaxis i) * _ = (8 * Real.pi ^ 2) *
    kelvinKernel lam mu (‖z‖⁻¹ • z) j k at h
  rw [kelvinKernel_smul lam mu _ (inv_pos.mpr hr), inv_inv] at h
  have haxes : 0 < ∏ i, e.semiaxis i := Finset.prod_pos fun i _ => e.semiaxis_pos i
  apply mul_right_cancel₀ hr.ne'
  calc
    _ = (∏ i, e.semiaxis i) * (‖z‖ / (∏ i, e.semiaxis i) *
        (∫ φ in (0 : ℝ)..(2 * Real.pi), inverseAcoustic lam mu
          (reciprocalDirection e (equatorEmbedding B (Real.cos φ, Real.sin φ))) j k)) := by
            field_simp [haxes.ne']
    _ = _ := by rw [h]; ring

end LeanSolid.Elastostatics.Eshelby
