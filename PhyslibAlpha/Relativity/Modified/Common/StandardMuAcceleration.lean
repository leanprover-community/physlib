/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import PhyslibAlpha.Relativity.Modified.Common.StandardMu
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!

# The standard-interpolant acceleration

The explicit acceleration solving the MOND relation for the standard interpolating function.

## i. Overview

For the standard interpolating function `standardMu (x) = x / √(1 + x²)`, the MOND relation
`μ(a / a₀) a = g_N` reduces to the quartic `a⁴ = g_N² (a₀² + a²)`, whose nonnegative root is
`a = √((g_N² + √(g_N⁴ + 4 g_N² a₀²)) / 2)`. Here `a₀` is the MOND acceleration scale and `g_N`
the Newtonian acceleration. These lemmas record this acceleration and its bounds once for the
MOND phenomenology and TeVeS.

## ii. Key results

- `standardMuAcceleration` : the explicit nonnegative acceleration solving
  `standardMu (a / a₀) a = g_N`.
- `standardMuAcceleration_relation` : the relation it solves.
- `standardMuAcceleration_nonneg`, `standardMuAcceleration_pos`,
  `standardMuAcceleration_ge_newtonian`, `standardMuAcceleration_deep_bound` : its bounds.
- `standardMuAcceleration_sq`, `standardMuAcceleration_fourth`,
  `standardMuAcceleration_sq_eq_mul_sqrt` : its quartic and square-root forms.

## iii. Table of contents

- A. Standard-interpolant acceleration

## iv. References

* Mordehai Milgrom, *A Modification of the Newtonian Dynamics as a Possible Alternative to the
  Hidden Mass Hypothesis*, *The Astrophysical Journal* 270, pp. 365-370 (1983), Sec. II
  (https://doi.org/10.1086/161130). [ref: Milgrom1983a]
-/

@[expose] public section

namespace GeneralRelativity

namespace Modified

namespace Common

/-!

## A. Standard-interpolant acceleration

For the standard interpolating function `standardMu`, the MOND relation
`μ(a / a₀) a = g_N` reduces to the quartic `a⁴ = g_N² (a₀² + a²)`, whose nonnegative root is
`a = √((g_N² + √(g_N⁴ + 4 g_N² a₀²)) / 2)`. Here `a₀` is the MOND acceleration scale and `g_N`
the Newtonian acceleration. These lemmas record this acceleration and its bounds once for the
MOND phenomenology and TeVeS.

-/

/-- The explicit acceleration solving `standardMu (a / a₀) a = g_N` is the nonnegative root
`√((g_N² + √(g_N⁴ + 4 g_N² a₀²)) / 2)`. -/
noncomputable def standardMuAcceleration (a0 gN : ℝ) : ℝ :=
  Real.sqrt ((gN ^ 2 + Real.sqrt (gN ^ 4 + 4 * gN ^ 2 * a0 ^ 2)) / 2)

/-- For any `a₀` and `g_N`, the standard-interpolant acceleration is nonnegative. -/
lemma standardMuAcceleration_nonneg (a0 gN : ℝ) : 0 ≤ standardMuAcceleration a0 gN :=
  Real.sqrt_nonneg _

/-- The square of the standard-interpolant acceleration is
`(g_N² + √(g_N⁴ + 4 g_N² a₀²)) / 2`. -/
lemma standardMuAcceleration_sq (a0 gN : ℝ) :
    standardMuAcceleration a0 gN ^ 2 =
      (gN ^ 2 + Real.sqrt (gN ^ 4 + 4 * gN ^ 2 * a0 ^ 2)) / 2 := by
  simp only [standardMuAcceleration]
  rw [Real.sq_sqrt]
  positivity

/-- The standard-interpolant acceleration satisfies the quartic
`a⁴ = g_N² (a₀² + a²)`. -/
lemma standardMuAcceleration_fourth (a0 gN : ℝ) :
    standardMuAcceleration a0 gN ^ 4 =
      gN ^ 2 * (a0 ^ 2 + standardMuAcceleration a0 gN ^ 2) := by
  have hsq := standardMuAcceleration_sq a0 gN
  have hroot : Real.sqrt (gN ^ 4 + 4 * gN ^ 2 * a0 ^ 2) ^ 2 =
      gN ^ 4 + 4 * gN ^ 2 * a0 ^ 2 := Real.sq_sqrt (by positivity)
  rw [show standardMuAcceleration a0 gN ^ 4 =
      (standardMuAcceleration a0 gN ^ 2) ^ 2 by ring, hsq]
  nlinarith [hroot]

/-- The squared standard-interpolant acceleration equals `g_N √(a₀² + a²)`. -/
lemma standardMuAcceleration_sq_eq_mul_sqrt {a0 gN : ℝ} (hgN : 0 ≤ gN) :
    standardMuAcceleration a0 gN ^ 2 =
      gN * Real.sqrt (a0 ^ 2 + standardMuAcceleration a0 gN ^ 2) := by
  have hfourth := standardMuAcceleration_fourth a0 gN
  have htake : Real.sqrt ((standardMuAcceleration a0 gN ^ 2) ^ 2) =
      Real.sqrt (gN ^ 2 * (a0 ^ 2 + standardMuAcceleration a0 gN ^ 2)) := by
    rw [show (standardMuAcceleration a0 gN ^ 2) ^ 2 =
      standardMuAcceleration a0 gN ^ 4 by ring, hfourth]
  rw [Real.sqrt_sq (sq_nonneg _), Real.sqrt_mul (sq_nonneg gN), Real.sqrt_sq hgN] at htake
  exact htake

/-- The standard-interpolant acceleration solves `standardMu (a / a₀) a = g_N`. -/
lemma standardMuAcceleration_relation {a0 gN : ℝ} (ha0 : 0 < a0) (hgN : 0 ≤ gN) :
    standardMu (standardMuAcceleration a0 gN / a0) *
      standardMuAcceleration a0 gN = gN := by
  set g := standardMuAcceleration a0 gN
  have hsq := standardMuAcceleration_sq_eq_mul_sqrt (a0 := a0) hgN
  have hsqrtpos : 0 < Real.sqrt (a0 ^ 2 + g ^ 2) := by
    apply Real.sqrt_pos.mpr
    have : 0 < a0 ^ 2 := by positivity
    nlinarith [sq_nonneg g]
  have hmu : standardMu (g / a0) * g =
      g ^ 2 / Real.sqrt (a0 ^ 2 + g ^ 2) := by
    have hrewrite : (1 : ℝ) + (g / a0) ^ 2 = (a0 ^ 2 + g ^ 2) / a0 ^ 2 := by
      field_simp [ha0.ne']
    have hsqrt : Real.sqrt (1 + (g / a0) ^ 2) =
        Real.sqrt (a0 ^ 2 + g ^ 2) / a0 := by
      rw [hrewrite, Real.sqrt_div (by positivity : 0 ≤ a0 ^ 2 + g ^ 2),
        Real.sqrt_sq ha0.le]
    simp only [standardMu]
    rw [hsqrt]
    field_simp [ha0.ne', hsqrtpos.ne']
  calc
    standardMu (g / a0) * g = g ^ 2 / Real.sqrt (a0 ^ 2 + g ^ 2) := hmu
    _ = gN := by
      rw [div_eq_iff hsqrtpos.ne']
      exact hsq

/-- For positive `a₀` and `g_N`, the standard-interpolant acceleration is positive. -/
lemma standardMuAcceleration_pos {a0 gN : ℝ} (ha0 : 0 < a0) (hgN : 0 < gN) :
    0 < standardMuAcceleration a0 gN := by
  rcases lt_or_eq_of_le (standardMuAcceleration_nonneg a0 gN) with h | h
  · exact h
  · exfalso
    have hrel := standardMuAcceleration_relation (a0 := a0) (gN := gN) ha0 hgN.le
    rw [← h] at hrel
    simp at hrel
    linarith

/-- The standard-interpolant acceleration is at least the Newtonian source `g_N`. -/
lemma standardMuAcceleration_ge_newtonian {a0 gN : ℝ} (ha0 : 0 < a0)
    (hgN : 0 ≤ gN) : gN ≤ standardMuAcceleration a0 gN := by
  rcases eq_or_lt_of_le hgN with h | h
  · rw [← h]
    simp [standardMuAcceleration]
  · have hgpos := standardMuAcceleration_pos (a0 := a0) (gN := gN) ha0 h
    have hrel := standardMuAcceleration_relation (a0 := a0) (gN := gN) ha0 hgN
    have hmu := (standardMu_bounds (div_pos hgpos ha0)).2
    calc
      gN = standardMu (standardMuAcceleration a0 gN / a0) *
          standardMuAcceleration a0 gN := hrel.symm
      _ ≤ standardMuAcceleration a0 gN := by
        simpa using (mul_lt_mul_of_pos_right hmu hgpos).le

/-- The deep-MOND lower bound for the standard-interpolant acceleration is `a₀ g_N ≤ a²`. -/
lemma standardMuAcceleration_deep_bound {a0 gN : ℝ} (ha0 : 0 ≤ a0)
    (hgN : 0 ≤ gN) : a0 * gN ≤ standardMuAcceleration a0 gN ^ 2 := by
  rw [standardMuAcceleration_sq_eq_mul_sqrt (a0 := a0) hgN]
  have hle : a0 ≤ Real.sqrt (a0 ^ 2 + standardMuAcceleration a0 gN ^ 2) := by
    rw [Real.le_sqrt ha0 (by positivity)]
    nlinarith [sq_nonneg (standardMuAcceleration a0 gN)]
  calc
    a0 * gN = gN * a0 := by ring
    _ ≤ gN * Real.sqrt (a0 ^ 2 + standardMuAcceleration a0 gN ^ 2) :=
        mul_le_mul_of_nonneg_left hle hgN

end Common

end Modified

end GeneralRelativity
