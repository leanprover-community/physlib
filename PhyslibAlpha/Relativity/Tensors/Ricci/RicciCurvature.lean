/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import PhyslibAlpha.Relativity.Tensors.Tensor2
import Mathlib.Tactic.Ring

/-!

# Inverse-metric contraction of lowered curvature components

Contracting a tensor lowered with the metric against the inverse metric recovers the mixed
trace.

## i. Overview

Lowering the first index of a curvature tensor `R^a_{i l j}` with the metric gives the covariant
components `∑ a, g_{k a} R^a_{i l j}`. Contracting these against the inverse metric returns the
mixed trace `∑ ρ, R^ρ_{i ρ j}`, because the metric and its inverse are mutually inverse. The
statement is phrased for raw component matrices with the inverse relation as an explicit
hypothesis, so it applies to any metric field and inverse field without bundling them into a
`MetricTensor`.

## ii. Key results

- `ricci_lowered` : `∑ k l, g^{kl} (∑ a, g_{k a} R^a_{i l j}) = ∑ ρ, R^ρ_{i ρ j}`.

## iii. Table of contents

- A. Inverse-metric contraction

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 3 (Sec. 3.2). [ref: wald_1984_general_relativity]
-/

@[expose] public section

open GeneralRelativity.Tensors

namespace GeneralRelativity.Tensors.Ricci

/-!

## A. Inverse-metric contraction

The identity is the component form of `g^{kl} g_{km} = δ^l_m` applied to the lowered curvature
components.

-/

/-- Contracting a lowered mixed tensor against the inverse metric recovers its first-index trace:
`∑ k l, g^{kl} (∑ a, g_{k a} R^a_{i l j}) = ∑ ρ, R^ρ_{i ρ j}`, given the inverse relation
`∑ a, g^{a m} g_{a j} = δ^m_j`. -/
lemma ricci_lowered {n : ℕ} (g ginv : Tensor2 n)
    (hinv : ∀ m j : Fin n, (∑ a : Fin n, ginv a m * g a j) = if m = j then 1 else 0)
    (R : Fin n → Fin n → Fin n → Fin n → ℝ) (i j : Fin n) :
    (∑ k : Fin n, ∑ l : Fin n, ginv k l * (∑ a : Fin n, g k a * R a i l j)) =
      ∑ ρ : Fin n, R ρ i ρ j := by
  rw [Finset.sum_comm]
  have h : ∀ l : Fin n,
      (∑ k : Fin n, ginv k l * (∑ a : Fin n, g k a * R a i l j)) = R l i l j := by
    intro l
    have hstep :
        (∑ k : Fin n, ginv k l * (∑ a : Fin n, g k a * R a i l j)) =
          ∑ a : Fin n, (∑ k : Fin n, ginv k l * g k a) * R a i l j := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [hstep, Finset.sum_eq_single l]
    · simp [hinv l l]
    · intro a _ ha
      rw [hinv l a]
      simp [Ne.symm ha]
    · intro hl
      exact absurd (Finset.mem_univ l) hl
  simp_rw [h]

end GeneralRelativity.Tensors.Ricci
