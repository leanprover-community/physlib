/-
Copyright (c) 2026 Kaustubh Sardar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaustubh Sardar
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
/-!
# The Unruh effect from the Rindler trajectory

A uniformly accelerated observer sees the Minkowski vacuum as a thermal bath with Planck
occupation numbers.

## i. Overview

An observer with constant proper acceleration `a` follows `t = sinh(aτ)/a`,
`x = cosh(aτ)/a` in units with `c = 1`. Along this path the null coordinate `U = t - x`
equals `-e^{-aτ}/a`, so a mode `e^{-iΩτ}` of the observer is, as a function of `U`, the
power `(-aU)^{iw}` with `w = Ω/a`. Continuing `-aU` to `aU` across the horizon multiplies
this power by `(-1)^{iw} = e^{-πw}`, using the principal logarithm `log(-1) = πi`. The
Bogoliubov weights `A = |α|²` and `B = |β|²` of the mode are therefore in the ratio
`B = e^{-2πw} A`, while the normalization of the mode gives `A - B = 1`. These two
relations force `B = 1/(e^{2πw} - 1)`: the Planck occupation at the Unruh temperature
`T = ħa/(2π c k_B)`.

The steps are proved as algebraic and analytic identities; the identification of the
Bogoliubov weights with the continued mode, which is standard in the derivation, is the
physical input stated in the docstrings.

## ii. Key results

- `Unruh.null_coordinate` : the null coordinate along the Rindler trajectory.
- `Unruh.mode_eq_cpow` : the observer's mode is a complex power of the null coordinate.
- `Unruh.neg_one_cpow` : the horizon continuation `(-1)^{iw} = e^{-πw}`.
- `Unruh.occupation_of_ratio` : normalization and ratio force the Planck occupation.
- `Unruh.occupation` : the Planck occupation at frequency ratio `w`.
- `Unruh.occupation_eq_boseEinstein` : the Bose-Einstein occupation at the Unruh temperature.

## iii. Table of contents

- A. The Rindler trajectory
- B. The observer's modes
- C. Continuation across the horizon
- D. The Planck occupation

## iv. References

- W. G. Unruh, *Notes on black hole evaporation*, Phys. Rev. D 14 (1976) 870.
- N. D. Birrell and P. C. W. Davies, *Quantum Fields in Curved Space*, Cambridge University
  Press (1982).

-/

@[expose] public section

namespace Unruh

open Real

/-!

## A. The Rindler trajectory

-/

/-- Along the trajectory `t = sinh(aτ)/a`, `x = cosh(aτ)/a` of constant acceleration `a`, the
  null coordinate `U = t - x` is `-e^{-aτ}/a`. -/
lemma null_coordinate (a τ : ℝ) (ha : a ≠ 0) :
    sinh (a * τ) / a - cosh (a * τ) / a = -(exp (-(a * τ)) / a) := by
  rw [sinh_eq, cosh_eq]; field_simp; ring

/-!

## B. The observer's modes

-/

/-- With `-aU = e^{-aτ}`, the observer's mode `e^{-iΩτ} = e^{i (Ω/a) log(-aU)}` is the complex
  power `(-aU)^{iw}` with `w = Ω/a`. -/
lemma mode_eq_cpow (w x : ℝ) (hx : 0 < x) :
    Complex.exp (Complex.I * w * Real.log x) = (x : ℂ) ^ (Complex.I * w) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hx.ne'), ← Complex.ofReal_log hx.le]
  ring_nf

/-!

## C. Continuation across the horizon

-/

/-- Continuing `x` to `-x` multiplies `x^{iw}` by `(-1)^{iw}`, which with the principal
  logarithm `log(-1) = πi` equals `e^{-πw}`. -/
lemma neg_one_cpow (w : ℝ) :
    (-1 : ℂ) ^ (Complex.I * w) = (exp (-(π * w)) : ℂ) := by
  rw [Complex.cpow_def_of_ne_zero (by norm_num), Complex.log_neg_one]
  push_cast
  congr 1
  ring_nf; rw [Complex.I_sq]; ring

/-- Squaring the continuation factor gives the ratio `|β/α|² = e^{-2πw}` of the Bogoliubov
  weights. -/
lemma continuation_sq (w : ℝ) : exp (-(π * w)) ^ 2 = exp (-(2 * π * w)) := by
  rw [← exp_natCast_mul]; congr 1; push_cast; ring

/-!

## D. The Planck occupation

-/

/-- If the Bogoliubov weights `A = |α|²` and `B = |β|²` satisfy the normalization `A - B = 1`
  and the ratio `B = e^{-x} A` with `x > 0`, then `B = 1/(eˣ - 1)`. -/
lemma occupation_of_ratio (A B x : ℝ) (hx : 0 < x) (hnorm : A - B = 1)
    (hratio : B = exp (-x) * A) : B = 1 / (exp x - 1) := by
  have he : exp (-x) * exp x = 1 := by rw [← exp_add]; simp
  have hne : exp x - 1 ≠ 0 := by linarith [one_lt_exp_iff.mpr hx]
  have hA : A * (exp x - 1) = exp x := by
    have h1 : A - exp (-x) * A = 1 := by rw [← hratio]; exact hnorm
    have h2 : (A - exp (-x) * A) * exp x = exp x := by rw [h1, one_mul]
    linear_combination h2 + A * he
  rw [hratio, eq_div_iff hne]
  calc exp (-x) * A * (exp x - 1) = exp (-x) * (A * (exp x - 1)) := by ring
    _ = 1 := by rw [hA, he]

/-- The Unruh occupation: for a mode with `w = Ω/a > 0` the weights in the continuation ratio
  `e^{-2πw}` give the Planck occupation `1/(e^{2πw} - 1)`, a thermal spectrum at temperature
  `a/(2π)` in natural units. -/
lemma occupation (A B w : ℝ) (hw : 0 < w) (hnorm : A - B = 1)
    (hratio : B = exp (-(π * w)) ^ 2 * A) : B = 1 / (exp (2 * π * w) - 1) := by
  rw [continuation_sq] at hratio
  exact occupation_of_ratio A B (2 * π * w) (by positivity) hnorm hratio

/-- The Unruh temperature `a/(2π)` of an observer with acceleration `a`, in natural units
  `ħ = c = k_B = 1`. -/
noncomputable def unruhTemperature (a : ℝ) : ℝ := a / (2 * π)

/-- For an observer with acceleration `a > 0` and a mode of frequency `Ω > 0`, the weights in
  the continuation ratio give the Bose-Einstein occupation `1/(e^{Ω/T} - 1)` at the Unruh
  temperature `T = a/(2π)`. -/
lemma occupation_eq_boseEinstein (A B a Ω : ℝ) (ha : 0 < a) (hΩ : 0 < Ω) (hnorm : A - B = 1)
    (hratio : B = exp (-(π * (Ω / a))) ^ 2 * A) :
    B = 1 / (exp (Ω / unruhTemperature a) - 1) := by
  rw [occupation A B (Ω / a) (div_pos hΩ ha) hnorm hratio, unruhTemperature]
  congr 3
  field_simp

end Unruh
