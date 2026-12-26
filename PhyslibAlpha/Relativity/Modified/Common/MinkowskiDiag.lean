/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Physlib.Relativity.MinkowskiMatrix
import Mathlib.Tactic.Ring

/-!

# The flat Minkowski diagonal

The diagonal entries `η^{μμ}` of the flat Minkowski metric in the `+---` convention, shared by
the modified-gravity theories that work in a flat frame.

## i. Overview

A flat-frame theory needs the diagonal entries of the Minkowski metric and the sum of their
squares over the spacetime index set `Fin 1 ⊕ Fin d`, where the timelike direction is `Sum.inl 0`
and the spatial directions are `Sum.inr i`. The entries are the diagonal components of the
Minkowski matrix `minkowskiMatrix` of `Physlib.Relativity.MinkowskiMatrix`, namely `+1` in the time
direction and `-1` in each spatial direction. Every diagonal entry squares to `1`, and the sum of
squares is the spacetime dimension `1 + d`.

## ii. Key results

- `minkowskiDiag` : the diagonal entries `η^{μμ}` in the `+---` convention.
- `minkowskiDiag_sq` : every diagonal entry squares to `1`.
- `sum_minkowskiDiag_sq` : the sum of squared diagonal entries is `1 + d`.

## iii. Table of contents

- A. Flat Minkowski diagonal

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 2, Sec. 2.3. [ref: wald_1984_general_relativity]
* C. W. Misner, K. S. Thorne, and J. A. Wheeler, *Gravitation* (1973), Ch. 8, Sec. 8.4.
  [ref: mtw_1973_gravitation]
-/

@[expose] public section

namespace GeneralRelativity

namespace Modified

namespace Common

/-!

## A. Flat Minkowski diagonal

In the `+---` convention the timelike entry is `+1` and every spatial entry is `-1`; the
finite sums over the index set therefore reduce to the dimension count.

-/

/-- Diagonal Minkowski entries `η^{μμ}` in the `+---` convention, the diagonal components of
`minkowskiMatrix`. -/
def minkowskiDiag {d : ℕ} (μ : Fin 1 ⊕ Fin d) : ℝ :=
  minkowskiMatrix μ μ

/-- Every diagonal Minkowski entry squares to `1`. -/
@[simp] lemma minkowskiDiag_sq {d : ℕ} (μ : Fin 1 ⊕ Fin d) :
    minkowskiDiag μ * minkowskiDiag μ = 1 :=
  minkowskiMatrix.η_apply_mul_η_apply_diag μ

/-- The sum of squared diagonal Minkowski entries is the spacetime dimension `d + 1`. -/
lemma sum_minkowskiDiag_sq (d : ℕ) :
    (∑ μ : Fin 1 ⊕ Fin d, minkowskiDiag μ * minkowskiDiag μ) = (d : ℝ) + 1 := by
  simp [minkowskiDiag_sq]
  ring

end Common

end Modified

end GeneralRelativity
