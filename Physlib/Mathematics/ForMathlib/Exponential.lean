/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem, Nathaneal Sajan
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# The exponential in a Banach algebra

The derivatives of the exponential, and the exponential as a unit.

## i. Overview

For an element `x` of a Banach algebra, `t ↦ exp (t • x)` is a curve of invertible elements which
passes through the identity with derivative `x`. Differentiating such curves and their products at
`t = 0` recovers powers, sums and commutators in the algebra. In this way the exponential connects
the algebra to its group of units, which is the basis of its use in Lie theory.

## ii. Key results

- `iteratedDeriv_exp_smul_const` : the iterated derivatives of the exponential.
- `ContinuousLinearMap.iteratedDeriv_comp_exp_smul_const_zero` : moments as derivatives at `0`.
- `hasDerivAt_exp_smul_mul_exp_smul_zero` : the sum as a derivative at `0`.
- `hasDerivAt_exp_smul_mul_mul_exp_neg_smul_zero` : the commutator as a derivative at `0`.
- `NormedSpace.expUnit` : the exponential as a unit.

## iii. Table of contents

- A. Iterated derivatives of the exponential
- B. Derivatives of products of exponentials
- C. The exponential as a unit

## iv. References

* None.

-/

@[expose] public section

section Derivatives

variable {𝕂 𝔸 F : Type*} [RCLike 𝕂] [NormedRing 𝔸] [NormedAlgebra 𝕂 𝔸] [CompleteSpace 𝔸]
  [NormedAddCommGroup F] [NormedSpace 𝕂 F]

/-!

## A. Iterated derivatives of the exponential

Each derivative of `t ↦ exp (t • x)` brings down a factor of `x`, so its derivatives at `0` are the
powers of `x`. Applying a continuous linear map `L` first gives the moments of `x` under `L`, just
as the derivatives of the moment generating function give the moments of a random variable.

-/

/-- The `n`-th derivative of `t ↦ exp (t • x)` is `exp (t • x) * x ^ n`. -/
lemma iteratedDeriv_exp_smul_const (x : 𝔸) (n : ℕ) (t : 𝕂) :
    iteratedDeriv n (fun u : 𝕂 ↦ NormedSpace.exp (u • x)) t = NormedSpace.exp (t • x) * x ^ n := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, funext ih, ((hasDerivAt_exp_smul_const x t).mul_const _).deriv,
      pow_succ', mul_assoc]

namespace ContinuousLinearMap

/-- The `n`-th derivative of `t ↦ L (exp (t • x))` is `L (exp (t • x) * x ^ n)`. -/
lemma iteratedDeriv_comp_exp_smul_const (L : 𝔸 →L[𝕂] F) (x : 𝔸) (n : ℕ) (t : 𝕂) :
    iteratedDeriv n (fun u : 𝕂 ↦ L (NormedSpace.exp (u • x))) t =
      L (NormedSpace.exp (t • x) * x ^ n) := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, funext ih]
    refine (L.hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_exp_smul_const x t).mul_const _)).deriv.trans ?_
    rw [pow_succ', ← mul_assoc]

/-- The `n`-th derivative at `0` of `t ↦ L (exp (t • x))` is the moment `L (x ^ n)`. -/
lemma iteratedDeriv_comp_exp_smul_const_zero (L : 𝔸 →L[𝕂] F) (x : 𝔸) (n : ℕ) :
    iteratedDeriv n (fun u : 𝕂 ↦ L (NormedSpace.exp (u • x))) 0 = L (x ^ n) := by
  rw [L.iteratedDeriv_comp_exp_smul_const, zero_smul, NormedSpace.exp_zero, one_mul]

end ContinuousLinearMap

/-!

## B. Derivatives of products of exponentials

The sum and the bracket of a Lie algebra both arise from products of exponentials. To first order,
multiplying the exponentials of `t • x` and `t • y` adds `x` and `y`, while conjugating `y` by the
exponential of `t • x` changes it by `t` times the commutator of `x` and `y`.

-/

/-- The derivative at `0` of `t ↦ exp (t • x) * exp (t • y)` is `x + y`. -/
lemma hasDerivAt_exp_smul_mul_exp_smul_zero (x y : 𝔸) :
    HasDerivAt (fun t : 𝕂 ↦ NormedSpace.exp (t • x) * NormedSpace.exp (t • y)) (x + y) 0 := by
  simpa using (hasDerivAt_exp_smul_const x (0 : 𝕂)).fun_mul (hasDerivAt_exp_smul_const y (0 : 𝕂))

/-- The derivative at `0` of `t ↦ exp (t • x) * y * exp (-(t • x))` is the commutator
`x * y - y * x`. -/
lemma hasDerivAt_exp_smul_mul_mul_exp_neg_smul_zero (x y : 𝔸) :
    HasDerivAt (fun t : 𝕂 ↦ NormedSpace.exp (t • x) * y * NormedSpace.exp (-(t • x)))
      (x * y - y * x) 0 := by
  simpa [sub_eq_add_neg] using ((hasDerivAt_exp_smul_const x (0 : 𝕂)).mul_const y).fun_mul
    (hasDerivAt_exp_smul_const (-x) (0 : 𝕂))

end Derivatives

/-!

## C. The exponential as a unit

Every exponential is invertible, so it can be regarded as an element of the group of units. This
lets us ask directly whether it lies in a given subgroup, such as a closed group of matrices.

-/

namespace NormedSpace

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]

/-- The exponential `exp X` in a real Banach algebra as a unit, with inverse `exp (-X)`. -/
noncomputable def expUnit (X : 𝔸) : 𝔸ˣ :=
  letI : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  letI := invertibleExp X
  unitOfInvertible (exp X)

@[simp]
lemma val_expUnit (X : 𝔸) : (expUnit X : 𝔸) = exp X := rfl

@[simp]
lemma val_inv_expUnit (X : 𝔸) : (↑(expUnit X)⁻¹ : 𝔸) = exp (-X) := rfl

@[simp]
lemma expUnit_zero : expUnit (0 : 𝔸) = 1 := Units.ext (by simp)

/-- Conjugating `X` by a unit `g` conjugates `expUnit X` by `g`. -/
lemma expUnit_conj (g : 𝔸ˣ) (X : 𝔸) :
    expUnit ((g : 𝔸) * X * (↑g⁻¹ : 𝔸)) = g * expUnit X * g⁻¹ :=
  letI : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  Units.ext (exp_units_conj g X)

/-- The exponential is continuous as a map into the units. -/
lemma continuous_expUnit : Continuous (expUnit : 𝔸 → 𝔸ˣ) :=
  letI : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  Units.isOpenEmbedding_val.isInducing.continuous_iff.2 exp_continuous

end NormedSpace
