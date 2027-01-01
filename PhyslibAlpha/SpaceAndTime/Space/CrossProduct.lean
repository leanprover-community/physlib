/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Physlib.SpaceAndTime.Space.CrossProduct
import PhyslibAlpha.SpaceAndTime.Time.Derivatives
/-!

# Identities for the cross product in three dimensions

Components and algebraic identities of the cross product `⨯ₑ₃` on `EuclideanSpace ℝ (Fin 3)`.

## i. Overview

The magnetic force on a charged particle is a cross product with the magnetic field, and the motion
in a magnetic field uses the algebra of the cross product throughout. This module supplements
`Physlib.SpaceAndTime.Space.CrossProduct` with the components of `⨯ₑ₃`, its linearity in each
argument, its antisymmetry and the expansion of double cross products. These identities follow from
those of Mathlib for the cross product `⨯₃` on `Fin 3 → ℝ`. The module also gives the norm of a
cross product, and of a cross product with a unit vector.

For the motion of a particle the module gives the derivatives of cross products: a cross product of
differentiable functions is differentiable, the product rule holds for functions of a real
variable, and the time derivative passes onto the varying factor of a cross product with a constant
vector. A vector that rotates, so that its time derivative is its cross product with another vector,
keeps its magnitude. The curl of a cross product is in
`PhyslibAlpha.SpaceAndTime.Space.Derivatives.Curl`.

## ii. Key results

- `Space.cross_cross_eq` : The expansion of a double cross product.
- `Space.inner_cross_cross` : The inner product of two cross products.
- `Space.norm_cross_le` : The norm of a cross product is at most the product of the norms.
- `Space.norm_cross_of_norm_eq_one` : The cross product with a unit vector has the length of the
  perpendicular part.
- `Space.cross_cross_of_norm_eq_one` : Taking the cross product with a unit vector twice reverses
  the perpendicular part.
- `Space.cross_cross_right_self` : Taking the cross product with any vector twice reverses the
  perpendicular part and multiplies it by the squared norm of that vector.
- `Space.differentiable_fun_cross` : The cross product of differentiable functions is
  differentiable.
- `Space.hasDerivAt_cross` : The product rule for functions of a real variable.
- `Space.time_deriv_cross_const` : The time derivative of a cross product with a constant vector.
- `Space.norm_eq_of_time_deriv_eq_cross` : A vector that rotates with a time-dependent angular
  velocity keeps its magnitude.

## iii. Table of contents

- A. Components of the cross product and the inner product
- B. Algebraic identities
- C. Derivatives of cross products

## iv. References

* A. Beresnyak, NRL Plasma Formulary, Naval Research Laboratory, 2023,
  [page 4](https://www.nrl.navy.mil/Portals/38/PDF%20Files/NRL_Plasma_Formulary_2023.pdf#page=5),
  which is page 5 of the PDF, equations (2) and (4), for the vector identities.
  [ref: beresnyak_2023]
* F. W. J. Olver et al. (eds.), NIST Digital Library of Mathematical Functions, §1.6(i),
  equations [1.6.9](https://dlmf.nist.gov/1.6.E9) and [1.6.11](https://dlmf.nist.gov/1.6.E11),
  for the components of the cross product and the double cross product. [ref: nist_dlmf]
-/

@[expose] public section

namespace Space

open Matrix InnerProductSpace

variable (u v w : EuclideanSpace ℝ (Fin 3)) (a : ℝ)

/-!

## A. Components of the cross product and the inner product

-/

/-- The first component of the cross product. -/
lemma cross_apply_zero : (v ⨯ₑ₃ w) 0 = v 1 * w 2 - v 2 * w 1 := by
  simp [crossProduct]

/-- The second component of the cross product. -/
lemma cross_apply_one : (v ⨯ₑ₃ w) 1 = v 2 * w 0 - v 0 * w 2 := by
  simp [crossProduct]

/-- The third component of the cross product. -/
lemma cross_apply_two : (v ⨯ₑ₃ w) 2 = v 0 * w 1 - v 1 * w 0 := by
  simp [crossProduct]

/-- The inner product in three dimensions in terms of components. -/
lemma inner_eq_three : ⟪v, w⟫_ℝ = v 0 * w 0 + v 1 * w 1 + v 2 * w 2 := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three]
  ring

/-- Vectors in three dimensions are equal if their three components are equal. -/
lemma ext_three {v w : EuclideanSpace ℝ (Fin 3)} (h0 : v 0 = w 0) (h1 : v 1 = w 1)
    (h2 : v 2 = w 2) : v = w := by
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-!

## B. Algebraic identities

The identities follow from those of Mathlib for the cross product `⨯₃` on `Fin 3 → ℝ`.

-/

/-- The cross product is additive in its first argument. -/
lemma cross_add_left : (u + v) ⨯ₑ₃ w = u ⨯ₑ₃ w + v ⨯ₑ₃ w := by
  simp [map_add, LinearMap.add_apply]

/-- The cross product of a difference in the first argument. -/
lemma cross_sub_left : (u - v) ⨯ₑ₃ w = u ⨯ₑ₃ w - v ⨯ₑ₃ w := by
  simp [map_sub, LinearMap.sub_apply]

/-- The cross product is additive in its second argument. -/
lemma cross_add_right : u ⨯ₑ₃ (v + w) = u ⨯ₑ₃ v + u ⨯ₑ₃ w := by
  simp [map_add]

/-- The cross product of a difference in the second argument. -/
lemma cross_sub_right : u ⨯ₑ₃ (v - w) = u ⨯ₑ₃ v - u ⨯ₑ₃ w := by
  simp [map_sub]

/-- A scalar factor of the first argument moves out of the cross product. -/
lemma cross_smul_left : (a • v) ⨯ₑ₃ w = a • (v ⨯ₑ₃ w) := by
  simp [map_smul, LinearMap.smul_apply]

/-- A scalar factor of the second argument moves out of the cross product. -/
lemma cross_smul_right : v ⨯ₑ₃ (a • w) = a • (v ⨯ₑ₃ w) := by
  simp [map_smul]

/-- The cross product changes sign when its arguments are interchanged. -/
lemma cross_anticomm : v ⨯ₑ₃ w = -(w ⨯ₑ₃ v) := by
  beta_reduce
  rw [← _root_.cross_anticomm (WithLp.equiv 2 _ v) (WithLp.equiv 2 _ w)]
  simp only [WithLp.equiv_symm_apply, WithLp.toLp_neg, neg_neg]

/-- The cross product of a vector with itself vanishes. -/
lemma cross_self_eq_zero : v ⨯ₑ₃ v = 0 := by
  simp

/-- The expansion of a double cross product. -/
lemma cross_cross_eq : (u ⨯ₑ₃ v) ⨯ₑ₃ w = ⟪u, w⟫_ℝ • v - ⟪v, w⟫_ℝ • u := by
  simp [cross_cross_eq_smul_sub_smul, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]

/-- The inner product of two cross products. -/
lemma inner_cross_cross (x : EuclideanSpace ℝ (Fin 3)) :
    ⟪u ⨯ₑ₃ v, w ⨯ₑ₃ x⟫_ℝ = ⟪u, w⟫_ℝ * ⟪v, x⟫_ℝ - ⟪u, x⟫_ℝ * ⟪v, w⟫_ℝ := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, cross_dot_cross, dotProduct_comm]

/-- The cross product is perpendicular to its first argument. -/
lemma inner_cross_left_self : ⟪v ⨯ₑ₃ w, v⟫_ℝ = 0 := by
  rw [real_inner_comm, inner_self_cross]

/-- The cross product is perpendicular to its second argument. -/
lemma inner_cross_right_self : ⟪v ⨯ₑ₃ w, w⟫_ℝ = 0 := by
  rw [real_inner_comm, inner_cross_self]

/-- The norm of a cross product is at most the product of the norms. -/
lemma norm_cross_le (v w : EuclideanSpace ℝ (Fin 3)) : ‖v ⨯ₑ₃ w‖ ≤ ‖v‖ * ‖w‖ := by
  have h := inner_cross_cross v w v w
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    real_inner_comm w v] at h
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  nlinarith [mul_self_nonneg ⟪v, w⟫_ℝ]

/-- The cross product with a unit vector `b` has the length of the part of `x` perpendicular to
`b`. -/
lemma norm_cross_of_norm_eq_one {b : EuclideanSpace ℝ (Fin 3)} (hb : ‖b‖ = 1)
    (x : EuclideanSpace ℝ (Fin 3)) : ‖x ⨯ₑ₃ b‖ = ‖x - ⟪x, b⟫_ℝ • b‖ := by
  have hbb : ⟪b, b⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hb, one_pow]
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, inner_cross_cross]
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, hbb,
    real_inner_comm b x]
  ring

/-- Taking the cross product with a unit vector `b` twice reverses the part of `x` perpendicular to
`b`: `(x ⨯ₑ₃ b) ⨯ₑ₃ b = ⟪x, b⟫_ℝ • b - x`. -/
lemma cross_cross_of_norm_eq_one {b : EuclideanSpace ℝ (Fin 3)} (hb : ‖b‖ = 1)
    (x : EuclideanSpace ℝ (Fin 3)) : (x ⨯ₑ₃ b) ⨯ₑ₃ b = ⟪x, b⟫_ℝ • b - x := by
  rw [cross_cross_eq, real_inner_self_eq_norm_sq, hb, one_pow, one_smul]

/-- Taking the cross product with a vector `w` on the right twice reverses the part of a vector
perpendicular to `w` and multiplies that part by the squared norm of `w`. -/
lemma cross_cross_right_self :
    (v ⨯ₑ₃ w) ⨯ₑ₃ w = -(‖w‖ ^ 2 • (ℝ ∙ w)ᗮ.starProjection v) := by
  have h := Submodule.smul_starProjection_singleton ℝ (v := w) v
  rw [RCLike.ofReal_real_eq_id, id_eq] at h
  rw [cross_cross_eq, real_inner_self_eq_norm_sq, Submodule.starProjection_orthogonal_val,
    smul_sub, neg_sub, h, real_inner_comm]

/-!

## C. Derivatives of cross products

-/

/-- The cross product of two differentiable vector fields is differentiable. -/
lemma differentiable_fun_cross {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → EuclideanSpace ℝ (Fin 3)} (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ g) : Differentiable ℝ fun x => f x ⨯ₑ₃ g x := by
  refine differentiable_euclidean.mpr fun i => ?_
  fin_cases i <;>
  simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, cross_apply_zero, cross_apply_one,
    cross_apply_two] <;>
  fun_prop

/-- The product rule for the cross product of two functions of a real variable. -/
lemma hasDerivAt_cross {u w : ℝ → EuclideanSpace ℝ (Fin 3)} {u' w' : EuclideanSpace ℝ (Fin 3)}
    {t : ℝ} (hu : HasDerivAt u u' t) (hw : HasDerivAt w w' t) :
    HasDerivAt (fun t => u t ⨯ₑ₃ w t) (u' ⨯ₑ₃ w t + u t ⨯ₑ₃ w') t := by
  have hui (i : Fin 3) : HasDerivAt (fun t => u t i) (u' i) t :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t hu
  have hwi (i : Fin 3) : HasDerivAt (fun t => w t i) (w' i) t :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t hw
  refine hasDerivAt_iff_hasFDerivAt.mpr (hasFDerivWithinAt_univ.mp
    (hasFDerivWithinAt_euclidean.mpr fun i => hasFDerivWithinAt_univ.mpr ?_))
  refine HasDerivAt.hasFDerivAt (f := fun t => (u t ⨯ₑ₃ w t) i)
    (f' := (u' ⨯ₑ₃ w t + u t ⨯ₑ₃ w') i) ?_ |>.congr_fderiv ?_
  · fin_cases i
    · simp only [Fin.zero_eta, cross_apply_zero, PiLp.add_apply]
      exact (((hui 1).fun_mul (hwi 2)).fun_sub ((hui 2).fun_mul (hwi 1))).congr_deriv (by ring)
    · simp only [Fin.mk_one, cross_apply_one, PiLp.add_apply]
      exact (((hui 2).fun_mul (hwi 0)).fun_sub ((hui 0).fun_mul (hwi 2))).congr_deriv (by ring)
    · simp only [Fin.reduceFinMk, cross_apply_two, PiLp.add_apply]
      exact (((hui 0).fun_mul (hwi 1)).fun_sub ((hui 1).fun_mul (hwi 0))).congr_deriv (by ring)
  · ext
    simp

open Time in
/-- The time derivative of the cross product with a constant vector `c` on the right. This is the
companion of `Space.time_deriv_cross_commute`. -/
lemma time_deriv_cross_const {f : Time → EuclideanSpace ℝ (Fin 3)} (hf : Differentiable ℝ f)
    (c : EuclideanSpace ℝ (Fin 3)) (t : Time) :
    ∂ₜ (fun t => f t ⨯ₑ₃ c) t = ∂ₜ f t ⨯ₑ₃ c := by
  have hneg : (fun t => f t ⨯ₑ₃ c) = -fun t => c ⨯ₑ₃ f t := by
    funext t
    exact cross_anticomm _ _
  rw [hneg, Time.deriv_neg, ← time_deriv_cross_commute hf]
  exact (cross_anticomm _ _).symm

open Time in
/-- A vector that rotates with a time-dependent angular velocity keeps its magnitude. -/
lemma norm_eq_of_time_deriv_eq_cross {f g : Time → EuclideanSpace ℝ (Fin 3)}
    (hf : Differentiable ℝ f) (h : ∀ t, ∂ₜ f t = f t ⨯ₑ₃ g t) (t t' : Time) : ‖f t‖ = ‖f t'‖ := by
  have hi := Time.eq_of_deriv_eq_zero (hf.inner ℝ hf) (fun t => by
    rw [Time.deriv_inner (hf t) (hf t), h, inner_cross_left_self, inner_self_cross, add_zero]) t t'
  simpa only [real_inner_self_eq_norm_sq, sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)] using hi

end Space
