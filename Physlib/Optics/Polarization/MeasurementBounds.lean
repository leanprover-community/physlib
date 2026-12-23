/-
Copyright (c) 2026 Tong Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tong Liu
-/
module

public import Physlib.Optics.Polarization.MeasuredRealizability

/-!

# Absolute error bounds for Mueller reconstruction

Uniform intensity errors give an exclusion test for all realizations in an error box.

## i. Overview

Suppose every channel differs from its ideal value by at most a common absolute
tolerance. Neither positivity nor complementary pair balance is assumed for noisy
observations. Triangle inequalities give entrywise bounds and a sufficient test for
excluding all nonnegative Jones mixtures within the error tolerance.
A nonnegative witness alone does not certify a realization.

## ii. Key results

- `Optics.Polarimetry.rebuild_bound` bounds each reconstructed matrix entry.
- `Optics.Polarimetry.witness_bound` gives the error in the separating functional.
- `Optics.Polarimetry.exclude_compatible` rules out a fit to any realizable data.

## iii. Table of contents

- A. Coordinate errors
- B. Excluding Jones mixtures

## iv. References

The coordinate and sign conventions follow `Physlib.Optics.Polarization.Mueller`.

-/

@[expose] public section

open scoped Matrix

noncomputable section

namespace Optics
namespace Polarimetry

/-!

## A. Coordinate errors

-/

open MuellerMatrix

/-- Uniform absolute error on every probe and analyzer. -/
def Within (d e : Data) (ε : ℝ) : Prop :=
  ∀ k i, |d k i - e k i| ≤ ε

lemma decode_bound {r s : Fin 6 → ℝ} {ε : ℝ} (h : ∀ i, |r i - s i| ≤ ε)
    (j : Fin 4) : |decode r j - decode s j| ≤ 2 * ε := by
  have ha (i : Fin 6) := abs_le.mp (h i)
  fin_cases j <;> simp [decode, abs_le] <;> constructor <;>
    linarith only [ha 0, ha 1, ha 2, ha 3, ha 4, ha 5]

/-- The reference column uses one probe. All other columns use a difference of probes. -/
lemma rebuild_bound {d e : Data} {ε : ℝ} (h : Within d e ε) (i j : Fin 4) :
    |rebuild d i j - rebuild e i j| ≤ if j = 0 then 2 * ε else 4 * ε := by
  by_cases hj : j = 0
  · simpa [rebuild, hj] using decode_bound (h 0) i
  · simp only [rebuild, Matrix.of_apply, ite_eq_right hj]
    apply abs_le.mpr
    constructor <;> linarith only [abs_le.mp (decode_bound (h j) i),
      abs_le.mp (decode_bound (h 0) i)]

/-!

## B. Excluding Jones mixtures

-/

/-- Observable version of the antisymmetric Choi witness. -/
def witness (d : Data) : ℝ := rawMixtureWitness (rebuild d)

lemma witness_scan (M : MuellerMatrix) : witness (scan M) = mixtureWitness M := by
  simp only [witness, rebuild_scan, mixtureWitness]

lemma witness_bound {d e : Data} {ε : ℝ} (h : Within d e ε) :
    |witness d - witness e| ≤ 14 * ε := by
  have a := rebuild_bound h 0 0
  have b := rebuild_bound h 1 1
  have c := rebuild_bound h 2 2
  have f := rebuild_bound h 3 3
  simp only [ite_true, show (1 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 0 by decide,
    show (3 : Fin 4) ≠ 0 by decide, ite_false, abs_le] at a b c f
  unfold witness rawMixtureWitness
  apply abs_le.mpr
  constructor <;> linarith only [a, b, c, f]

/-- No nonnegative Jones mixture fits these data within the stated error budget. -/
lemma exclude_mixtures {d : Data} {ε : ℝ} (hw : witness d < -(14 * ε)) :
    ¬ ∃ M : MuellerMatrix, Within d (scan M) ε ∧ IsMixture M := by
  rintro ⟨M, h, hj⟩
  have he := (abs_le.mp (witness_bound h)).1
  rw [witness_scan] at he
  linarith only [he, hw, mixtureWitness_nonneg hj]

/-- A negative margin excludes every exactly realizable data set in the error box. -/
lemma exclude_compatible {d : Data} {ε : ℝ} (hw : witness d < -(14 * ε)) :
    ¬ ∃ e : Data, Within d e ε ∧ Compatible e := by
  rintro ⟨e, h, hc⟩
  obtain ⟨M, rfl, hm⟩ := (compatible_iff e).mp hc
  exact exclude_mixtures hw ⟨M, h, hm⟩

end Polarimetry
end Optics

end
