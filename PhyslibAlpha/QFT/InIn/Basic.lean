/-
Copyright (c) 2026 Yi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi Wang
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Tactic.Ring

/-!
# In-in contour for scalar fields

Assign the two contour orientations and combine a pair of conjugate amplitudes.

## i. Overview

We use the Lagrangian convention with weights +i and −i. The Boolean value
`true` denotes the forward branch. In `contactSum` the real Hamiltonian
coupling g multiplies the Lagrangian branch weight with a minus sign. A bulk field followed by
a late observable on the forward branch contracts in reverse operator order.

## ii. Key results

- `propagator_sum` is the two-point contour identity.
- `contactSum_eq` reduces the sum of two branch integrals to one imaginary part.

## iii. Table of contents

- A. Branches and propagators
- B. A real contact interaction

## iv. References

- Wang, Wang and Zhao, [Cosmological Collider Signals at Strong Mixing](https://arxiv.org/html/2607.14891v2#S4),
  Eqs. (40)–(46). [ref: wang2026]
-/

open MeasureTheory Complex
open scoped ComplexConjugate
@[expose] public noncomputable section
namespace QFT.InIn

/-!
## A. Branches and propagators
-/

/-- Raw greater and lesser Wightman functions before applying contour exchange signs. -/
structure Pair where
  /-- Contraction in the given endpoint order. -/
  greater : ℂ
  /-- Contraction in reversed endpoint order. -/
  lesser : ℂ

/-- Orientation factor for a Lagrangian insertion on the closed time path. -/
def phase (a : Bool) : ℂ := if a then I else -I

/-- Opposite orientations project a conjugate pair onto its imaginary part. -/
lemma phase_pair (z : ℂ) : phase true * z + phase false * conj z = ↑(-2 * z.im) := by
  apply Complex.ext <;> simp [phase]; ring

/-- Four contour propagators built from the greater and lesser two-point functions.
The first event is later in physical time when `later` is true. Ties use the
indicated ordering, which is immaterial for commuting equal-time fields. -/
def propagator (later a b : Bool) (greater lesser : ℂ) : ℂ :=
  match a, b with
  | true, true => if later then greater else lesser
  | false, false => if later then lesser else greater
  | true, false => lesser
  | false, true => greater

/-- Sum of the ordered components equals the sum of the unordered ones. -/
lemma propagator_sum (later : Bool) (g l : ℂ) :
    propagator later true true g l + propagator later false false g l =
    propagator later true false g l + propagator later false true g l := by
  cases later <;> simp [propagator, add_comm]

/-- Simultaneously reversing both branches conjugates a scalar contraction. -/
lemma propagator_flip (later a b : Bool) (g : ℂ) :
    propagator later (!a) (!b) g (conj g) = conj (propagator later a b g (conj g)) := by
  cases a <;> cases b <;> cases later <;> simp [propagator]

/-- A common endpoint factor multiplies both Wightman orderings. -/
lemma propagator_mul (later a b : Bool) (z G L : ℂ) :
    propagator later a b (z * G) (z * L) = z * propagator later a b G L := by
  cases a <;> cases b <;> cases later <;> rfl

/-- A complex orientation factor reverses under conjugation. The propagator
with the fixed orientation need not obey the neutral-field flip identity. -/
lemma propagator_flip_oriented (later a b : Bool) (z G : ℂ) :
    propagator later (!a) (!b) (conj z * G) (conj z * conj G) =
      conj (propagator later a b (z * G) (z * conj G)) := by
  rw [propagator_mul, propagator_mul, propagator_flip, map_mul]

/-!
## B. A real contact interaction
-/

/-- Contact diagram with real Hamiltonian coupling g. The kernel F uses the
bulk-to-boundary ordering. Its complex conjugate enters the forward integral. -/
def contactSum (μ : Measure ℝ) (g : ℝ) (F : ℝ → ℂ) : ℂ :=
  ∑ a : Bool, ∫ t, phase a * (-(g : ℂ)) * (if a then conj (F t) else F t) ∂μ

/-- At fixed regulator the two branches give −2g times the imaginary part.
This identity uses the total Bochner integral. For divergent branches, combine the
densities before integration or specify a regulator as in `InIn.Convergence`. -/
lemma contactSum_eq (μ : Measure ℝ) (g : ℝ) {F : ℝ → ℂ} :
    contactSum μ g F = ↑(-2 * g * (∫ t, F t ∂μ).im) := by
  simp only [contactSum, Fintype.sum_bool, phase, ite_true, Bool.false_eq_true, ite_false,
    integral_const_mul, integral_conj]
  generalize (∫ t, F t ∂μ) = z
  apply Complex.ext <;> simp; ring

end QFT.InIn
