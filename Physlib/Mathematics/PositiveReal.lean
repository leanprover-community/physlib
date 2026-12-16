/-
Copyright (c) 2026 Trong-Nghia Be. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trong-Nghia Be
-/
module

public import Mathlib.Algebra.Order.Positive.Field
public import Mathlib.Basic.Real.Basic
/-!

# Positive real numbers

The notation `ℝ+` for the type of positive real numbers.

## i. Overview

Many physical quantities are strictly positive real numbers. Examples are the mass of a
particle, an absolute temperature above absolute zero, an inverse temperature, and the factor
by which a reference frame rescales vectors. Giving such a quantity the type `ℝ+` records its
positivity in its type, instead of in a separate hypothesis.

The notation `ℝ+` stands for the subtype `{x : ℝ // 0 < x}`. Mathlib already makes this type
closed under multiplication, division and inverses. This module imports that structure, so
that it is available wherever `ℝ+` is used.

The notation lives here, rather than next to a particular physical system, so that any area
of Physlib can use it.

## ii. Key results

- `ℝ+` : the type of positive real numbers.

## iii. Table of contents

- A. The positive real numbers

## iv. References

* None.

-/

@[expose] public section

/-!

## A. The positive real numbers

-/

/-- The positive real numbers. -/
notation "ℝ+" => {x : ℝ // 0 < x}
