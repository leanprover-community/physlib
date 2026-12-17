/-
Copyright (c) 2026 Daniel Leonforte. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Leonforte
-/
module

public import Physlib.SpaceAndTime.Space.Integrals.Hardy
public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
/-!

# The Coulomb potential is bounded by the Laplacian

## i. Overview

For `d ≥ 3`, a Schwartz map `ψ` on `Space d` and every `s > 0`,
`∫ |ψ|²/‖x‖² ≤ (2/(d-2))² (s/2 ∫ |Δψ|² + 1/(2s) ∫ |ψ|²)`.

The kinetic term `∑ᵢ ∫ |∂ᵢψ|²` equals `-Re ∫ ψ̄ Δψ` by integration by parts, and is therefore
bounded by `s/2 ∫ |Δψ|² + 1/(2s) ∫ |ψ|²`. Combined with the Hardy inequality this bounds
`‖ψ/‖x‖‖` by `a ‖Δψ‖ + b ‖ψ‖`, where `a` can be chosen arbitrarily small at the expense of `b`.
This is the relative bound of the Coulomb potential with respect to the Laplacian that the
Kato–Rellich theorem requires for the hydrogen Hamiltonian.

## ii. Key results

- `Space.sum_integral_norm_deriv_sq_eq` : `∑ᵢ ∫ |∂ᵢψ|² = -Re ∫ ψ̄ Δψ`.
- `Space.sum_integral_norm_deriv_sq_le` : the kinetic term is bounded by `‖Δψ‖` and `‖ψ‖`.
- `Space.integral_inv_normSq_mul_normSq_le` : the Coulomb bound.

## iii. Table of contents

- A. Second derivatives
- B. The kinetic term and the Laplacian
- C. The Coulomb bound

## iv. References

- M. Reed, B. Simon, *Methods of Modern Mathematical Physics II*, Section X.2.

-/

@[expose] public section

namespace Space

open SchwartzMap Complex MeasureTheory
open scoped Laplacian LineDeriv

variable {d : ℕ}

/-!

## A. Second derivatives

-/


lemma lineDerivOp_basis_apply (i : Fin d) (ψ : 𝓢(Space d, ℂ)) (x : Space d) :
    (∂_{basis i} ψ) x = ∂[i] ψ x := by
  rw [lineDerivOp_apply_eq_fderiv, Space.deriv_eq]

lemma integral_conj_mul_deriv_deriv (i : Fin d) (ψ : 𝓢(Space d, ℂ)) :
    ∫ x, (starRingEnd ℂ) (ψ x) * ∂[i] (∂[i] ψ) x = -∫ x, ((‖∂[i] ψ x‖ ^ 2 : ℝ) : ℂ) := by
  have h := integral_mul_deriv_schwartzMap i (g := fun x => (starRingEnd ℂ) (ψ x))
    (by fun_prop) (∂_{basis i} ψ)
  have e : ∀ x, ∂[i] (fun x => (starRingEnd ℂ) (ψ x)) x * (∂_{basis i} ψ) x =
      ((‖∂[i] ψ x‖ ^ 2 : ℝ) : ℂ) := by
    intro x
    simp [deriv_conj ψ.differentiableAt, lineDerivOp_basis_apply, conj_mul']
  calc ∫ x, (starRingEnd ℂ) (ψ x) * ∂[i] (∂[i] ψ) x
      = ∫ x, (starRingEnd ℂ) (ψ x) * ∂[i] (⇑(∂_{basis i} ψ : 𝓢(Space d, ℂ))) x := rfl
    _ = -∫ x, ∂[i] (fun x => (starRingEnd ℂ) (ψ x)) x * (∂_{basis i} ψ) x := h
    _ = -∫ x, ((‖∂[i] ψ x‖ ^ 2 : ℝ) : ℂ) := by simp_rw [e]

/-!

## B. The kinetic term and the Laplacian

-/

lemma laplacian_apply_eq_sum (ψ : 𝓢(Space d, ℂ)) (x : Space d) :
    Δ ψ x = ∑ i, ∂[i] (∂[i] ψ) x := by
  rw [laplacian_eq_sum Space.basis]
  simp
  rfl

lemma sum_integral_norm_deriv_sq_eq (ψ : 𝓢(Space d, ℂ)) :
    ∑ i, ∫ x, ‖∂[i] ψ x‖ ^ 2 = -(∫ x, (starRingEnd ℂ) (ψ x) * Δ ψ x).re := by
  have hint : ∀ i, Integrable (fun x => (starRingEnd ℂ) (ψ x) * ∂[i] (∂[i] ψ) x) volume :=
    fun i => Function.HasTemperateGrowth.integrable_mul_schwartzMap (by fun_prop)
      (∂_{basis i} (∂_{basis i} ψ))
  simp_rw [laplacian_apply_eq_sum, Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => hint i)]
  simp_rw [integral_conj_mul_deriv_deriv, integral_complex_ofReal]
  simp

/-- The kinetic term `∑ᵢ ‖∂ᵢψ‖²` is bounded by `‖Δψ‖` and `‖ψ‖` with an arbitrary weight `s`. -/
lemma sum_integral_norm_deriv_sq_le (ψ : 𝓢(Space d, ℂ)) {s : ℝ} (hs : 0 < s) :
    ∑ i, ∫ x, ‖∂[i] ψ x‖ ^ 2 ≤
      s / 2 * (∫ x, ‖Δ ψ x‖ ^ 2) + (2 * s)⁻¹ * ∫ x, ‖ψ x‖ ^ 2 := by
  have hiA : Integrable (fun x => ‖Δ ψ x‖ ^ 2) volume :=
    ((Δ ψ).memLp ((2 : ℕ) : ENNReal) volume).integrable_norm_pow two_ne_zero
  have hiB : Integrable (fun x => ‖ψ x‖ ^ 2) volume :=
    (ψ.memLp ((2 : ℕ) : ENNReal) volume).integrable_norm_pow two_ne_zero
  rw [sum_integral_norm_deriv_sq_eq, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (hiA.const_mul _) (hiB.const_mul _)]
  calc -(∫ x, (starRingEnd ℂ) (ψ x) * Δ ψ x).re
      ≤ ‖∫ x, (starRingEnd ℂ) (ψ x) * Δ ψ x‖ := by
        have := Complex.abs_re_le_norm (∫ x, (starRingEnd ℂ) (ψ x) * Δ ψ x)
        linarith [neg_abs_le (∫ x, (starRingEnd ℂ) (ψ x) * Δ ψ x).re]
    _ ≤ ∫ x, ‖(starRingEnd ℂ) (ψ x) * Δ ψ x‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ x, (s / 2 * ‖Δ ψ x‖ ^ 2 + (2 * s)⁻¹ * ‖ψ x‖ ^ 2) := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => by positivity)
          ((hiA.const_mul _).add (hiB.const_mul _)) (Filter.Eventually.of_forall fun x => ?_)
        dsimp only
        rw [norm_mul, RCLike.norm_conj]
        rw [mul_inv]
        linarith [two_mul_le_add_mul_sq (a := ‖Δ ψ x‖) (b := ‖ψ x‖) hs]

/-!

## C. The Coulomb bound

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
