/-
Copyright (c) 2026 Hao Yang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hao Yang
-/
module

public import Physlib.Mathematics.Groups.SpecialUnitary.LieAlgebra.GellMann.Basic
/-!

# The Fierz identity for SU(n)

The Fierz identity expresses a sum over generators as a difference of two index pairings.

## i. Overview

For the defining representation of `SU(n)`, take half of each generalized Gell-Mann matrix
as a generator `T_a = λ_a / 2`. This gives the normalization `tr (T_a T_b) = δ_ab / 2`.

Every complex `n × n` matrix `M` with `n > 0` splits into a scalar part and a traceless part.
The trace fixes the scalar part `(tr M / n) I`. The pairings `tr (M T_a)` fix the traceless
part in the complex Gell-Mann basis.

For the matrix unit `M = E_lk`, each pairing picks out the entry `(T_a)ₖₗ`. The `(i, j)` entry
of the expansion gives the Fierz identity. The term `δ_il δ_jk` comes from the matrix unit
and the subtraction `δ_ij δ_kl / n` removes its scalar part.

## ii. Key results

- `SULieAlgebra.trace_gellMannGenerator_mul` gives the trace normalization.
- `SULieAlgebra.gellMannGenerator_expansion` reconstructs a matrix from its trace and its
  pairings with the generators.
- `SULieAlgebra.fierz` gives the completeness relation in components.

## iii. Table of contents

- A. Normalized generators
- B. The scalar and traceless parts of a matrix
- C. The Fierz identity

## iv. References

* H. E. Haber, *Useful relations among the generators in the defining and adjoint representations
  of SU(N)*, [equations (2)–(8)](https://arxiv.org/pdf/1912.13302#page=2) and
  [equation (9)](https://arxiv.org/pdf/1912.13302#page=3). [ref: Haber2021SU]

-/

@[expose] public section

namespace SULieAlgebra

open Matrix

variable {n : ℕ}

/-!

## A. Normalized generators

-/

/-- The Hermitian generator `T_a` of the defining representation is half the generalized
Gell-Mann matrix `λ_a` with label `a`. -/
noncomputable def gellMannGenerator (a : GellMannIndex n) : Matrix (Fin n) (Fin n) ℂ :=
  (1 / 2 : ℂ) • (gellMannMatrices a).1

/-- Each generator is traceless. -/
@[simp]
lemma trace_gellMannGenerator (a : GellMannIndex n) : (gellMannGenerator a).trace = 0 := by
  rw [gellMannGenerator, trace_smul, trace_val_eq_zero, smul_zero]

/-- Each generator is Hermitian. -/
@[simp]
lemma star_gellMannGenerator (a : GellMannIndex n) : star (gellMannGenerator a) =
    gellMannGenerator a := by
  simp [gellMannGenerator, star_val_eq]

/-- The trace normalization of the defining representation is one half. -/
lemma trace_gellMannGenerator_mul (a b : GellMannIndex n) :
    (gellMannGenerator a * gellMannGenerator b).trace = if a = b then 1 / 2 else 0 := by
  rw [gellMannGenerator, gellMannGenerator, smul_mul_smul, trace_smul,
    ← ofReal_adjointContr_tmul, adjointContr_gellMannMatrices]
  split <;> norm_num

/-!

## B. The scalar and traceless parts of a matrix

-/

/-- The trace of a matrix fixes its scalar part and the generator pairings fix the remainder. -/
lemma gellMannGenerator_expansion [NeZero n] (M : Matrix (Fin n) (Fin n) ℂ) :
    M = (M.trace / n) • 1 +
      ∑ a, (2 * (M * gellMannGenerator a).trace) • gellMannGenerator a := by
  have ht : (M - (M.trace / n) • 1).trace = 0 := by
    simp [trace_smul, NeZero.ne n]
  have h := congrArg toMatrixℂ (gellMannBasisℂ.sum_repr (ofTracelessℂ _ ht))
  simp only [map_sum, map_smul, gellMannBasisℂ_repr_apply, adjointℂContr_tmul,
    toMatrixℂ_gellMannBasisℂ, toMatrixℂ_ofTracelessℂ, Matrix.mul_sub, Matrix.mul_smul,
    Matrix.mul_one, trace_sub, trace_smul, trace_val_eq_zero, smul_zero, sub_zero] at h
  rw [add_comm, ← sub_eq_iff_eq_add, ← h]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [gellMannGenerator, Matrix.mul_smul, trace_smul, smul_eq_mul, smul_smul, trace_mul_comm]
  congr 1
  ring

/-!

## C. The Fierz identity

-/

/-- The Fierz identity gives the sum over the `SU(n)` generators for two pairs of matrix indices
in the defining representation. -/
lemma fierz [NeZero n] (i j k l : Fin n) :
    ∑ a, gellMannGenerator a i j * gellMannGenerator a k l =
      (1 / 2 : ℂ) * ((if i = l then 1 else 0) * (if j = k then 1 else 0) -
        (if i = j then 1 else 0) * (if k = l then 1 else 0) / n) := by
  have h := congrArg (fun M => M i j)
    (gellMannGenerator_expansion (single l k (1 : ℂ)))
  have ht : (single l k (1 : ℂ)).trace = if k = l then 1 else 0 := by
    simpa only [Matrix.mul_one, one_smul, Matrix.one_apply] using
      trace_single_mul l k (1 : ℂ) (1 : Matrix (Fin n) (Fin n) ℂ)
  simp only [ht, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
    Matrix.sum_apply, trace_single_mul, one_mul, mul_assoc, ← Finset.mul_sum,
    single_apply, ite_and, eq_comm (a := l) (b := i), eq_comm (a := k) (b := j)] at h
  simp_rw [mul_comm (gellMannGenerator _ i j)]
  rw [ite_mul, one_mul, zero_mul]
  linear_combination -h / 2

end SULieAlgebra
