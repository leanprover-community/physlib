/-
Copyright (c) 2026 Daniel Leonforte. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Leonforte
-/
module

public import Physlib.SpaceAndTime.Space.Integrals.Hardy
public import Physlib.SpaceAndTime.Space.Integrals.Laplacian
/-!

# The Coulomb potential is bounded by the Laplacian

## i. Overview

For `d ≥ 3`, a Schwartz map `ψ` on `Space d` and every `s > 0`,
`∫ |ψ|²/‖x‖² ≤ (2/(d-2))² (s/2 ∫ |Δψ|² + 1/(2s) ∫ |ψ|²)`.

By Green's first identity (`Space.sum_integral_norm_deriv_sq_eq_schwartzMap`) the integral
`∑ᵢ ∫ |∂ᵢψ|²` equals `-Re ∫ ψ̄ Δψ`, and it is therefore bounded by
`s/2 ∫ |Δψ|² + 1/(2s) ∫ |ψ|²`. Combined with the Hardy inequality this bounds
`‖ψ/‖x‖‖` by `a ‖Δψ‖ + b ‖ψ‖`, where `a` can be chosen arbitrarily small at the expense of `b`.
This is the relative bound of the Coulomb potential with respect to the Laplacian that the
Kato–Rellich theorem requires for the hydrogen Hamiltonian.

## ii. Key results

- `Space.integral_inv_normSq_mul_normSq_le` : the Coulomb bound.

## iii. Table of contents

- A. The Coulomb bound

## iv. References

- M. Reed, B. Simon, *Methods of Modern Mathematical Physics II*, Section X.2. [ref: Reed1975]

-/

@[expose] public section

namespace Space

open SchwartzMap
open scoped Laplacian

variable {d : ℕ}

/-!

## A. The Coulomb bound

-/

/-- **Coulomb bound** for `d ≥ 3`: for every `s > 0`,
`∫ |ψ|²/‖x‖² ≤ (2/(d-2))² (s/2 ‖Δψ‖² + ‖ψ‖²/(2s))`. In particular the Coulomb potential is
relatively bounded by the Laplacian with arbitrarily small relative bound. -/
lemma integral_inv_normSq_mul_normSq_le (hd : 3 ≤ d) (ψ : 𝓢(Space d, ℂ)) {s : ℝ}
    (hs : 0 < s) :
    ∫ x, (‖x‖ ^ 2)⁻¹ * ‖ψ x‖ ^ 2 ≤ 4 / ((d : ℝ) - 2) ^ 2 *
      (s / 2 * (∫ x, ‖Δ ψ x‖ ^ 2) + (2 * s)⁻¹ * ∫ x, ‖ψ x‖ ^ 2) :=
  (hardy_inequality hd ψ).trans
    (mul_le_mul_of_nonneg_left (sum_integral_norm_deriv_sq_le ψ hs) (by positivity))

end Space
