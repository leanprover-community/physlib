/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.Linarith

/-!

# Unbounded sets of real numbers

A set of real numbers is unbounded above if its positive elements can be doubled within the set.

## i. Overview

This module contains a criterion for a set of real numbers to be unbounded above. It replaces the
construction of a sequence which at least doubles in every step.

## ii. Key results

- `Real.not_bddAbove_of_two_mul_le` : The criterion.

## iii. Table of contents

- A. Sets closed under doubling

## iv. References

* None.

-/

@[expose] public section

namespace Real

/-!

## A. Sets closed under doubling

-/

/-- A set of real numbers is unbounded above if it contains a positive number, and with every
positive number another one at least twice as large. -/
lemma not_bddAbove_of_two_mul_le {S : Set ℝ} {a : ℝ} (ha : a ∈ S) (ha0 : 0 < a)
    (h : ∀ x ∈ S, 0 < x → ∃ y ∈ S, 2 * x ≤ y) : ¬ BddAbove S := by
  intro hS
  have h1 := le_csSup hS ha
  obtain ⟨x, hx, h2⟩ := exists_lt_of_lt_csSup ⟨a, ha⟩ (show sSup S / 2 < sSup S by linarith)
  obtain ⟨y, hy, h3⟩ := h x hx (by linarith)
  linarith [le_csSup hS hy]

end Real
