/-
Copyright (c) 2026 Daniel Leonforte. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Leonforte
-/
module

public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Normed.Operator.Mul

/-!

# Exponentials of multiplication operators

The exponential of left and right multiplication by an element of a complete normed algebra.

## i. Overview

In a complete normed `ℂ`-algebra `R`, left multiplication by `K` raised to the power `n` is left
multiplication by `K ^ n`, and likewise on the right. Summing the exponential series, the
exponential of left (right) multiplication by `K` is left (right) multiplication by `exp K`.

## ii. Key results

- `ContinuousLinearMap.mul_pow_eq` : `(K * ·) ^ n = (K ^ n * ·)`.
- `ContinuousLinearMap.flip_mul_pow_eq` : `(· * K) ^ n = (· * K ^ n)`.
- `ContinuousLinearMap.exp_mul_left` : `exp (K * ·) = (exp K * ·)`.
- `ContinuousLinearMap.exp_mul_right` : `exp (· * K) = (· * exp K)`.

## iii. Table of contents

- A. Powers of multiplication operators
- B. Exponentials of multiplication operators

## iv. References

* None.

-/

@[expose] public section

namespace ContinuousLinearMap

variable {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]

/-! ## A. Powers of multiplication operators -/

omit [CompleteSpace R] in
/-- The -th power of left multiplication by  is left multiplication by . -/
lemma mul_pow_eq (K : R) (n : ℕ) : mul ℂ R K ^ n = mul ℂ R (K ^ n) := by
  induction n with
  | zero => ext a; simp
  | succ n ih => ext a; simp [pow_succ, ih, mul_assoc]

omit [CompleteSpace R] in
/-- The -th power of right multiplication by  is right multiplication by . -/
lemma flip_mul_pow_eq (K : R) (n : ℕ) : (mul ℂ R).flip K ^ n = (mul ℂ R).flip (K ^ n) := by
  induction n with
  | zero => ext a; simp
  | succ n ih =>
    ext a
    have h : ((mul ℂ R).flip K ^ (n + 1)) a = ((mul ℂ R).flip K ^ n) (a * K) := by
      rw [pow_succ]
      simp
    rw [h, ih]
    simp [pow_succ', mul_assoc]

/-! ## B. Exponentials of multiplication operators -/

/-- The exponential of left multiplication by  is left multiplication by . -/
lemma exp_mul_left (K : R) : NormedSpace.exp (mul ℂ R K) = mul ℂ R (NormedSpace.exp K) := by
  ext a
  refine ((apply ℂ R a).hasSum (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (mul ℂ R K))).unique ?_
  simpa [mul_pow_eq] using
    ((mul ℂ R).flip a).hasSum (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) K)

/-- The exponential of right multiplication by  is right multiplication by . -/
lemma exp_mul_right (K : R) :
    NormedSpace.exp ((mul ℂ R).flip K) = (mul ℂ R).flip (NormedSpace.exp K) := by
  ext a
  refine ((apply ℂ R a).hasSum
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) ((mul ℂ R).flip K))).unique ?_
  simpa [flip_mul_pow_eq] using
    (mul ℂ R a).hasSum (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) K)

end ContinuousLinearMap
