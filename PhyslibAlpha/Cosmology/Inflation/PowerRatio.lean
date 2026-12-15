/-
Copyright (c) 2026 Yi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi Wang
-/
module

public import PhyslibAlpha.Mathematics.SpecialFunctions.GammaPair

/-!
# Power spectrum at constant turn

Study the exact curvature power ratio as a function of the turn rate.

## i. Overview

The input is the closed Gamma expression for two canonical fields at equal unit
sound speed. For the principal series, ν = iρ, pair the two signs of the turn
before differentiating. This gives a holomorphic function near the real axis.

## ii. Key results

- `PowerRatio.powerRatio_neg` gives the symmetry under reversal of the turn.
- `PowerRatio.derivatives_zero` computes the second turn derivative at zero
  with the principal-series frequency held fixed.

## iii. Table of contents

- A. Dimensionless power
- B. Paired Gamma factors
- C. Principal series

## iv. References

- Huenupi et al., [Pushing the Primordial Frontier: Exact Linear Solutions in Multifield
  Inflation](https://arxiv.org/pdf/2606.18248v3#page=4), Eq. (34). [ref: huenupi2026]
- Wang, Wang and Zhao, [Cosmological Collider Signals at Strong Mixing](https://arxiv.org/html/2607.14891v2#S2.SS4),
  Eq. (28). [ref: wang2026]
-/

open Complex
open scoped ComplexConjugate Topology
@[expose] public noncomputable section
namespace Cosmology.Inflation

/-!
## A. Dimensionless power
-/

/-- The imaginary index associated with a real oscillation frequency. -/
def imaginary (x : ℝ) : ℂ := x * I

/-- Amplitude ratio between the unmixed and shifted Gamma products. -/
def quotient (p r a : ℂ) : ℂ := Gamma p * Gamma r / (Gamma (p + a) * Gamma (r + a))

/-- Dimensionless curvature power divided by the unmixed power. The entropy mass
index ν is held fixed as the dimensionless turn parameter ℓ varies. -/
def powerRatio (ν : ℂ) (ℓ : ℝ) : ℝ :=
  normSq (quotient (3/4 - ν/2) (3/4 + ν/2) (imaginary (ℓ/2)))

namespace PowerRatio
open Complex.GammaPair

/-!
## B. Paired Gamma factors
-/

lemma normSq_quotient (z : ℂ) (x : ℝ) :
    (↑(normSq (quotient (conj z) z (x * (I / 2)))) : ℂ) = product z x := by
  rw [← mul_conj]
  simp only [quotient, map_div₀, map_mul, map_add, ← Gamma_conj, starRingEnd_self_apply, conj_I,
    conj_ofReal, map_ofNat, product, pair, shiftArgument, neg_div, mul_neg, neg_mul]
  simp only [div_eq_mul_inv, mul_inv, sq]
  ring

/-!
## C. Principal series
-/

/-- Gamma argument with positive imaginary part when ρ is positive. -/
def upperArgument (ρ : ℝ) := (3 / 4 : ℂ) + imaginary ρ / 2

lemma powerRatio_eq (ρ : ℝ) :
    powerRatio (imaginary ρ) = fun x : ℝ => (product (upperArgument ρ) x).re := by
  funext x
  have u := normSq_quotient (upperArgument ρ) x
  rw [show conj (upperArgument ρ) = 3 / 4 - imaginary ρ / 2 by
        simp [upperArgument, imaginary, map_ofNat]; ring,
    show (x : ℂ) * (I / 2) = imaginary (x / 2) by simp [imaginary]; ring] at u
  exact (congrArg re u)

/-- The principal-series power is even at arbitrary turn rate. -/
lemma powerRatio_neg (ρ x : ℝ) : powerRatio (imaginary ρ) (-x) = powerRatio (imaginary ρ) x := by
  simp only [powerRatio_eq, ofReal_neg, product, pair, neg_neg, mul_comm]

/-- Response at zero turn, including the normalization of the power and its first derivative. -/
lemma derivatives_zero (ρ : ℝ) :
    let R := powerRatio (imaginary ρ)
    R 0 = 1 ∧ HasDerivAt R 0 0 ∧
      HasDerivAt (deriv R) (trigamma (upperArgument ρ)).re 0 := by
  rw [powerRatio_eq]
  exact product_derivatives_zero (by norm_num [upperArgument, imaginary])

/-- At fixed principal-series frequency there are no poles along the real mixing axis. -/
lemma contDiff (ρ : ℝ) : ContDiff ℝ 2 (powerRatio (imaginary ρ)) := by
  rw [powerRatio_eq, contDiff_iff_contDiffAt]
  intro x
  have hp : 0 < (upperArgument ρ).re := by norm_num [upperArgument, imaginary]
  exact ((contDiffAt_pair hp x).mul
    (contDiffAt_pair (z := conj (upperArgument ρ)) hp x)).real_of_complex

end PowerRatio
end Cosmology.Inflation
