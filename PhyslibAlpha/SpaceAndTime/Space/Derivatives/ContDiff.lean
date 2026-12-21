/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Physlib.SpaceAndTime.Space.Derivatives.Curl
public import Physlib.SpaceAndTime.Space.Derivatives.Div
/-!

# The smoothness of the divergence and the curl

The divergence and the curl of a vector field have one derivative less than the field.

## i. Overview

The divergence `∇ ⬝ f` and the curl `∇ ⨯ f` of a vector field `f` on space are sums of first
partial derivatives of its components. If `f` is `n + 1` times continuously differentiable, they
are therefore `n` times continuously differentiable. This is the regularity needed to apply the
identities of vector calculus, such as `∇ ⬝ (∇ ⨯ f) = 0`, to fields that arise from other fields,
for example to the magnetic field `B = ∇ ⨯ A` of a vector potential `A`.

The divergence is treated in any dimension `d` and the curl in three dimensions, where it is
defined. The order `n` may be infinite, so that the divergence and the curl of a smooth field are
smooth.

## ii. Key results

- `Space.contDiff_div` : The divergence of a field of class `n + 1` is of class `n`.
- `Space.contDiff_curl` : The curl of a field of class `n + 1` is of class `n`.

## iii. Table of contents

- A. The divergence
- B. The curl

## iv. References

* None.
-/

@[expose] public section

namespace Space

variable {n : WithTop ℕ∞}

/-!

## A. The divergence

-/

/-- If a vector field `f` on `d`-dimensional space is `n + 1` times continuously differentiable,
then its divergence `∇ ⬝ f` is `n` times continuously differentiable. -/
lemma contDiff_div {d : ℕ} {f : Space d → EuclideanSpace ℝ (Fin d)}
    (hf : ContDiff ℝ (n + 1) f) : ContDiff ℝ n (∇ ⬝ f) := by
  have h (i : Fin d) : ContDiff ℝ n (∂[i] fun x => f x i) :=
    ((contDiff_euclidean.mp hf i).fderiv_right le_rfl).clm_apply contDiff_const
  exact ContDiff.sum (f := fun i x => ∂[i] (fun x => f x i) x) fun i _ => h i

/-!

## B. The curl

-/

/-- If a vector field `f` on space is `n + 1` times continuously differentiable, then its curl
`∇ ⨯ f` is `n` times continuously differentiable. -/
lemma contDiff_curl {f : Space → EuclideanSpace ℝ (Fin 3)} (hf : ContDiff ℝ (n + 1) f) :
    ContDiff ℝ n (∇ ⨯ f) := by
  have h (i j : Fin 3) : ContDiff ℝ n (∂[i] fun x => f x j) :=
    ((contDiff_euclidean.mp hf j).fderiv_right le_rfl).clm_apply contDiff_const
  refine contDiff_euclidean.mpr fun i => ?_
  fin_cases i
  · exact (h 1 2).sub (h 2 1)
  · exact (h 2 0).sub (h 0 2)
  · exact (h 0 1).sub (h 1 0)

end Space
