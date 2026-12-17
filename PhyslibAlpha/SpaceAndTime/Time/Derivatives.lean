/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Physlib.SpaceAndTime.Time.Derivatives
/-!

# Derivatives of vectors and paths that depend on time

Rules of calculus for the time derivatives of vectors and of paths in space.

## i. Overview

This module adds rules of calculus to the time derivative `∂ₜ` of
`Physlib.SpaceAndTime.Time.Derivatives`. A function of time with vanishing derivative is constant.
The time derivative of a function of the real time coordinate is its ordinary derivative. The
velocity `∂ₜᵥ` of a path that is displaced by a time-dependent vector is the sum of the two rates of
change.

## ii. Key results

- `Time.eq_of_deriv_eq_zero` : A function of time with vanishing derivative is constant.
- `Time.deriv_comp_val` : The derivative of a function of the real time coordinate.
- `Time.derivVec_vadd` : The velocity of a displaced path.

## iii. Table of contents

- A. Functions of time
- B. Paths in space

## iv. References

* None.
-/

@[expose] public section

namespace Time

open InnerProductSpace Space

/-!

## A. Functions of time

-/

/-- A function of time with vanishing derivative is constant. -/
lemma eq_of_deriv_eq_zero {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M] {f : Time → M}
    (hf : Differentiable ℝ f) (h : ∀ t, ∂ₜ f t = 0) (t t' : Time) : f t = f t' :=
  eq_of_deriv_eq_zero_on isOpen_univ isPreconnected_univ hf.differentiableOn (fun s _ => h s)
    (Set.mem_univ t) (Set.mem_univ t')

/-- The time derivative of `t ↦ γ (t.val)` is the ordinary derivative of `γ`. The statement uses
`t.val`, so that it rewrites the derivative of a function written with `t.val`, which
`Time.deriv_comp_toRealCLE_of_hasDerivAt` does not. -/
lemma deriv_comp_val {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M] {γ : ℝ → M} {t : Time}
    {v : M} (h : HasDerivAt γ v t.val) : ∂ₜ (fun t => γ t.val) t = v :=
  deriv_comp_toRealCLE_of_hasDerivAt γ t v h

/-!

## B. Paths in space

-/

/-- The velocity of a trajectory displaced by a time-dependent vector. -/
lemma derivVec_vadd {d : ℕ} {w : Time → EuclideanSpace ℝ (Fin d)} {x : Time → Space d}
    (hw : Differentiable ℝ w) (hx : Differentiable ℝ x) (t : Time) :
    ∂ₜᵥ (fun t => w t +ᵥ x t) t = ∂ₜ w t + ∂ₜᵥ x t := by
  have hs : Differentiable ℝ fun s => x s -ᵥ x t := (Space.vsub_differentiable _).comp hx
  rw [derivVec_eq_fderiv_vsub _ (x t), derivVec_eq]
  simp only [vadd_vsub_assoc]
  rw [fderiv_fun_add (hw t) (hs t), _root_.add_apply, ← Time.deriv_eq]

end Time
