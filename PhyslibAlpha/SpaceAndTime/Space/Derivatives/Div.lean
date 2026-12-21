/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Physlib.SpaceAndTime.Space.Derivatives.Div
/-!

# The divergence of a scalar field times a vector field at a point

The product rule for the divergence under differentiability at one point.

## i. Overview

Physlib gives the divergence of a scalar field `a` times a vector field `f` as
`∇ ⬝ (a f) = ∇ a ⬝ f + a (∇ ⬝ f)` in `Space.div_fun_smul`, for fields that are differentiable
everywhere. This module supplements `Physlib.SpaceAndTime.Space.Derivatives.Div` with the same
identity at a point where both fields are differentiable. It applies for example to the particle
flux `n u`, the density times the mean velocity, in the continuity equation, where the fields need
not be differentiable away from the point of interest.

## ii. Key results

- `Space.div_fun_smul_of_differentiableAt` : The divergence of a scalar field times a vector field
  at a point.

## iii. Table of contents

- A. The divergence of a scalar field times a vector field

## iv. References

* A. Beresnyak, NRL Plasma Formulary, Naval Research Laboratory, 2023,
  [page 4](https://www.nrl.navy.mil/Portals/38/PDF%20Files/NRL_Plasma_Formulary_2023.pdf#page=5),
  which is page 5 of the PDF, equation (7). [ref: beresnyak_2023]
* F. W. J. Olver et al. (eds.), NIST Digital Library of Mathematical Functions, §1.6(iii),
  equation [1.6.25](https://dlmf.nist.gov/1.6.E25). [ref: nist_dlmf]
-/

@[expose] public section

namespace Space

open InnerProductSpace

/-!

## A. The divergence of a scalar field times a vector field

-/

/-- The divergence at a point of the product of a scalar field and a vector field that are
differentiable at this point. -/
lemma div_fun_smul_of_differentiableAt {d : ℕ} {a : Space d → ℝ}
    {f : Space d → EuclideanSpace ℝ (Fin d)} {x : Space d} (ha : DifferentiableAt ℝ a x)
    (hf : DifferentiableAt ℝ f x) :
    (∇ ⬝ fun y => a y • f y) x = ⟪∇ a x, f x⟫_ℝ + a x * (∇ ⬝ f) x := by
  have h (i : Fin d) : ∂[i] (fun y => (a y • f y) i) x =
      ∂[i] a x * f x i + a x * ∂[i] (fun y => f y i) x := by
    have hi : DifferentiableAt ℝ (fun y => f y i) x := differentiableAt_euclidean.mp hf i
    simp only [PiLp.smul_apply, smul_eq_mul, Space.deriv_eq]
    rw [fderiv_fun_mul ha hi]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
    ring
  simp_rw [div, h, Finset.sum_add_distrib, ← Finset.mul_sum, grad_inner_eq]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

end Space
