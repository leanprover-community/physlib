/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Physlib.SpaceAndTime.Space.Derivatives.Laplacian
import Mathlib.Analysis.Calculus.DerivativeTest
/-!

# The Laplacian at a maximum or a minimum

The sign of the Laplacian of a function on space at a local maximum or a local minimum.

## i. Overview

At a local maximum of a function on space the second derivative in each direction is not positive,
and so the Laplacian is not positive. At a local minimum the Laplacian is not negative. This applies
for example to the electric potential in Poisson's equation, where the charge density
has the opposite sign to the Laplacian.

## ii. Key results

- `Space.laplacian_neg` : The Laplacian of the negative of a function.
- `Space.laplacian_nonpos_of_isLocalMax` : The Laplacian is not positive at a local maximum.
- `Space.laplacian_nonneg_of_isLocalMin` : The Laplacian is not negative at a local minimum.

## iii. Table of contents

- A. The Laplacian of the negative of a function
- B. The Laplacian at a maximum or a minimum

## iv. References

* None.
-/

@[expose] public section

namespace Space

/-!

## A. The Laplacian of the negative of a function

-/

variable {d : ℕ}

/-- The Laplacian of the negative of a function on space is the negative of the Laplacian. -/
lemma laplacian_neg (φ : Space d → ℝ) : Δ (fun x => -φ x) = fun x => -Δ φ x := by
  have hd (f : Space d → ℝ) (i : Fin d) : ∂[i] (fun x => -f x) = fun x => -∂[i] f x := by
    funext y
    simp [Space.deriv_eq]
  simp [laplacian_eq_sum_snd_deriv, hd]

/-!

## B. The Laplacian at a maximum or a minimum

-/

private lemma deriv_line {f : Space d → ℝ} (hf : Differentiable ℝ f) (x : Space d) (i : Fin d)
    (t : ℝ) : _root_.deriv (fun t : ℝ => f (x + t • basis i)) t = ∂[i] f (x + t • basis i) := by
  have hl : HasDerivAt (fun t : ℝ => x + t • basis i) (basis i : Space d) t := by
    simpa using ((hasDerivAt_id t).smul_const (basis i : Space d)).const_add x
  rw [Space.deriv_eq]
  exact ((hf _).hasFDerivAt.comp_hasDerivAt t hl).deriv

/-- The Laplacian of a function on space is not positive at a local maximum of the function. -/
lemma laplacian_nonpos_of_isLocalMax {φ : Space d → ℝ} (hφ : ContDiff ℝ 2 φ) {x : Space d}
    (hmax : IsLocalMax φ x) : Δ φ x ≤ 0 := by
  rw [laplacian_eq_sum_snd_deriv]
  refine Finset.sum_nonpos fun i _ => ?_
  have hc : Continuous fun t : ℝ => x + t • (basis i : Space d) := by fun_prop
  have h0 : x + (0 : ℝ) • (basis i : Space d) = x := by simp
  have hline : IsLocalMax (fun t : ℝ => φ (x + t • basis i)) 0 :=
    IsLocalMax.comp_continuous (g := fun t : ℝ => x + t • (basis i : Space d))
      (by rwa [h0]) hc.continuousAt
  have h2 : _root_.deriv (_root_.deriv fun t : ℝ => φ (x + t • basis i)) 0 ≤ 0 := by
    by_contra! h
    have hmin := isLocalMin_of_deriv_deriv_pos h hline.deriv_eq_zero
      (hφ.continuous.comp' hc).continuousAt
    have hconst := (hmin.and hline).mono fun t ht => le_antisymm ht.2 ht.1
    exact h.ne' (by simp [Filter.EventuallyEq.deriv_eq (Filter.EventuallyEq.deriv hconst)])
  rwa [funext (deriv_line (hφ.differentiable two_ne_zero) x i),
    deriv_line (Space.deriv_differentiable hφ i), h0] at h2

/-- The Laplacian of a function on space is not negative at a local minimum of the function. -/
lemma laplacian_nonneg_of_isLocalMin {φ : Space d → ℝ} (hφ : ContDiff ℝ 2 φ) {x : Space d}
    (hmin : IsLocalMin φ x) : 0 ≤ Δ φ x := by
  have h := laplacian_nonpos_of_isLocalMax hφ.neg hmin.neg
  rw [laplacian_neg] at h
  linarith

end Space
