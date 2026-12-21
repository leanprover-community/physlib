/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import PhyslibAlpha.SpaceAndTime.Space.CrossProduct
public import Physlib.SpaceAndTime.Space.Derivatives.Curl
public import Physlib.SpaceAndTime.Space.Derivatives.Div
/-!

# The curl of products of vector fields

The curl of a cross product and of a scalar field times a vector field.

## i. Overview

This module supplements `Physlib.SpaceAndTime.Space.Derivatives.Curl` with two product rules. The
curl of the cross product of two vector fields is
`∇ ⨯ (f ⨯ₑ₃ g) = f (∇ ⬝ g) - g (∇ ⬝ f) + (g ⬝ ∇) f - (f ⬝ ∇) g`, which appears for example in the
induction equation of magnetohydrodynamics. The curl of a scalar field `a` times a vector field `f`
is `∇ ⨯ (a f) = a (∇ ⨯ f) + ∇ a ⨯ₑ₃ f`. The module also gives the components of `v ⨯ₑ₃ (∇ ⨯ f)`
for a constant vector `v`. Physlib has the divergence of a cross product as `Space.div_cross`.

## ii. Key results

- `Space.curl_cross_apply` : The components of the curl of a cross product.
- `Space.cross_curl_apply` : The components of the cross product of a vector with a curl.
- `Space.curl_fun_smul` : The curl of a scalar field times a vector field.

## iii. Table of contents

- A. The curl of a cross product
- B. The curl of a scalar field times a vector field

## iv. References

* A. Beresnyak, NRL Plasma Formulary, Naval Research Laboratory, 2023,
  [page 4](https://www.nrl.navy.mil/Portals/38/PDF%20Files/NRL_Plasma_Formulary_2023.pdf#page=5),
  which is page 5 of the PDF, equations (8) and (10), for the vector identities.
  [ref: beresnyak_2023]
* F. W. J. Olver et al. (eds.), NIST Digital Library of Mathematical Functions, §1.6(iii),
  equation [1.6.28](https://dlmf.nist.gov/1.6.E28), for the curl of a scalar field times a vector
  field. [ref: nist_dlmf]
-/

@[expose] public section

namespace Space

open Matrix

/-!

## A. The curl of a cross product

-/

/-- The partial derivatives of the component `f_j g_k - f_k g_j` of a cross product, by the product
rule. -/
private lemma deriv_mul_sub_mul {f g : Space → EuclideanSpace ℝ (Fin 3)} (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ g) (x : Space) (i j k : Fin 3) :
    ∂[i] (fun y => f y j * g y k - f y k * g y j) x =
      f x j * ∂[i] (fun y => g y k) x + g x k * ∂[i] (fun y => f y j) x -
      (f x k * ∂[i] (fun y => g y j) x + g x j * ∂[i] (fun y => f y k) x) := by
  have hfi (i : Fin 3) : DifferentiableAt ℝ (fun y => f y i) x := by fun_prop
  have hgi (i : Fin 3) : DifferentiableAt ℝ (fun y => g y i) x := by fun_prop
  simp only [Space.deriv_eq]
  rw [fderiv_fun_sub ((hfi j).fun_mul (hgi k)) ((hfi k).fun_mul (hgi j)),
    fderiv_fun_mul (hfi j) (hgi k), fderiv_fun_mul (hfi k) (hgi j)]
  simp

/-- The curl of the cross product of two differentiable vector fields, by components:
`∇ ⨯ (f ⨯ₑ₃ g) = f (∇ ⬝ g) - g (∇ ⬝ f) + (g ⬝ ∇) f - (f ⬝ ∇) g`. -/
lemma curl_cross_apply {f g : Space → EuclideanSpace ℝ (Fin 3)} (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ g) (x : Space) (i : Fin 3) :
    (∇ ⨯ fun y => f y ⨯ₑ₃ g y) x i =
      f x i * (∇ ⬝ g) x - g x i * (∇ ⬝ f) x + ∑ j, g x j * ∂[j] (fun y => f y i) x -
        ∑ j, f x j * ∂[j] (fun y => g y i) x := by
  have key := deriv_mul_sub_mul hf hg x
  fin_cases i <;>
  simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, div, curl, Fin.sum_univ_three,
    cross_apply_zero, cross_apply_one, cross_apply_two, key, Fin.isValue, Fin.reduceAdd] <;>
  ring

/-- The component `i` of the cross product `v ⨯ₑ₃ (∇ ⨯ f)` of a constant vector with the curl of a
vector field. -/
lemma cross_curl_apply (v : EuclideanSpace ℝ (Fin 3)) (f : Space → EuclideanSpace ℝ (Fin 3))
    (x : Space) (i : Fin 3) :
    (v ⨯ₑ₃ (∇ ⨯ f) x) i =
      ∑ j, v j * ∂[i] (fun x => f x j) x - ∑ j, v j * ∂[j] (fun x => f x i) x := by
  fin_cases i <;>
  simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, cross_apply_zero, cross_apply_one,
    cross_apply_two, curl, Fin.sum_univ_three, Fin.isValue, Fin.reduceAdd] <;> ring

/-!

## B. The curl of a scalar field times a vector field

-/

variable {a : Space → ℝ} {f : Space → EuclideanSpace ℝ (Fin 3)}

/-- The product rule for the partial derivatives of a scalar field times a component of a vector
field. -/
private lemma deriv_mul_apply (ha : Differentiable ℝ a) (hf : Differentiable ℝ f) (x : Space)
    (i j : Fin 3) : ∂[i] (fun y => a y * f y j) x =
      a x * ∂[i] (fun y => f y j) x + f x j * ∂[i] a x := by
  have hfj : DifferentiableAt ℝ (fun y => f y j) x := by fun_prop
  simp only [Space.deriv_eq]
  rw [fderiv_fun_mul (ha x) hfj]
  simp

/-- The curl of the product of a scalar field and a vector field,
`∇ ⨯ (a f) = a (∇ ⨯ f) + ∇ a ⨯ₑ₃ f`. -/
lemma curl_fun_smul (ha : Differentiable ℝ a) (hf : Differentiable ℝ f) (x : Space) :
    (∇ ⨯ fun y => a y • f y) x = a x • (∇ ⨯ f) x + ∇ a x ⨯ₑ₃ f x := by
  ext i
  fin_cases i <;>
  simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul, cross_apply_zero, cross_apply_one, cross_apply_two, grad_apply, curl,
    deriv_mul_apply ha hf, Fin.isValue, Fin.reduceAdd] <;> ring

end Space
