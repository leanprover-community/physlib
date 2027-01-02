/-
Copyright (c) 2026 Bastiaan J. Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J. Braams
-/
module

public import Physlib.SpaceAndTime.Time.Derivatives
public import Physlib.SpaceAndTime.Space.Derivatives.Grad
/-!

# Derivatives of vectors and paths that depend on time

Rules of calculus for the time derivatives of vectors and of paths in space.

## i. Overview

This module adds rules of calculus to the time derivative `∂ₜ` of
`Physlib.SpaceAndTime.Time.Derivatives`.

- A function of time whose derivative vanishes at every time is constant. This is how conservation
  laws, such as that of the energy of a particle, are proved.
- The time derivative of a function written with the real time coordinate `t.val` is the ordinary
  derivative of that function.
- A function `f` on space changes along a path `x` at the rate `⟪∇ f, v⟫`, where `v` is the
  velocity of the path.
- The velocity `∂ₜᵥ` of a path that is displaced by a time-dependent vector `w` is `∂ₜ w + ∂ₜᵥ x`.
  For example, the position of a gyrating particle is its gyrocenter displaced by the gyroradius
  vector.
- Two paths with the same velocity at all times are equal if they meet at one time.

## ii. Key results

- `Time.eq_of_deriv_eq_zero` : A function of time with vanishing derivative is constant.
- `Time.deriv_comp_val` : The derivative of a function of the real time coordinate.
- `Time.deriv_sub` : The time derivative of a difference.
- `Time.deriv_comp_path` : The rate of change of a function of position along a path.
- `Time.deriv_vsub_const` : The rate of change of the displacement from a fixed point to a path.
- `Time.derivVec_vadd` : The velocity of a displaced path.
- `Time.eq_of_derivVec_eq` : Paths with the same velocity that meet at one time are equal.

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

/-- A function of time whose time derivative vanishes at every time is constant. This is
`Time.eq_of_deriv_eq_zero_on` for the whole of time. -/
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

lemma deriv_sub {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M] {f g : Time → M} {t : Time}
    (hf : DifferentiableAt ℝ f t) (hg : DifferentiableAt ℝ g t) :
    ∂ₜ (fun s => f s - g s) t = ∂ₜ f t - ∂ₜ g t := by
  simp only [Time.deriv_eq]
  rw [fderiv_fun_sub hf hg, _root_.sub_apply]

/-!

## B. Paths in space

-/

/-- The rate of change of a function `f` of position along a path `x`. If `v` is the velocity of
the path, the function changes at the rate `⟪∇ f, v⟫`. -/
lemma deriv_comp_path {d : ℕ} {x : Time → Space d} {f : Space d → ℝ} {t : Time}
    (hf : DifferentiableAt ℝ f (x t)) (hx : Differentiable ℝ x) :
    ∂ₜ (fun t => f (x t)) t = ⟪(∇ f) (x t), ∂ₜᵥ x t⟫_ℝ := by
  rw [Time.deriv_eq, fderiv_fun_comp t hf (hx t), ContinuousLinearMap.comp_apply,
    ← Time.deriv_eq, Space.fderiv_eq_sum_deriv, Space.grad_inner_eq]
  simp only [smul_eq_mul, derivVec_space hx, deriv_space hx]

/-- The displacement from a fixed point to a point that moves on a path changes at the rate given by
the velocity of the path. -/
lemma deriv_vsub_const {d : ℕ} (x : Time → Space d) (p : Space d) (t : Time) :
    ∂ₜ (fun s => x s -ᵥ p) t = ∂ₜᵥ x t := by
  rw [Time.deriv_eq, derivVec_eq_fderiv_vsub x p]

/-- The velocity of a path `x` displaced by a time-dependent vector `w` is the sum of the rate of
change of `w` and the velocity of `x`. -/
lemma derivVec_vadd {d : ℕ} {w : Time → EuclideanSpace ℝ (Fin d)} {x : Time → Space d}
    (hw : Differentiable ℝ w) (hx : Differentiable ℝ x) (t : Time) :
    ∂ₜᵥ (fun t => w t +ᵥ x t) t = ∂ₜ w t + ∂ₜᵥ x t := by
  have hs : Differentiable ℝ fun s => x s -ᵥ x t := (Space.vsub_differentiable _).comp hx
  rw [derivVec_eq_fderiv_vsub _ (x t), derivVec_eq]
  simp only [vadd_vsub_assoc]
  rw [fderiv_fun_add (hw t) (hs t), _root_.add_apply, ← Time.deriv_eq]

/-- Two paths in space with the same velocity at all times are equal if they meet at one time. -/
lemma eq_of_derivVec_eq {d : ℕ} {x y : Time → Space d} (hx : Differentiable ℝ x)
    (hy : Differentiable ℝ y) (h : ∀ t, ∂ₜᵥ x t = ∂ₜᵥ y t) {t₀ : Time} (h₀ : x t₀ = y t₀) :
    x = y := by
  have hsx : Differentiable ℝ fun t => x t -ᵥ x t₀ := (Space.vsub_differentiable _).comp hx
  have hsy : Differentiable ℝ fun t => y t -ᵥ x t₀ := (Space.vsub_differentiable _).comp hy
  funext t
  have hconst := eq_of_deriv_eq_zero (hsx.sub hsy) (fun t => ?_) t t₀
  · simpa [h₀, sub_eq_zero] using hconst
  · rw [Pi.sub_def, deriv_sub (hsx t) (hsy t), Time.deriv_eq, Time.deriv_eq,
      ← derivVec_eq_fderiv_vsub x (x t₀), ← derivVec_eq_fderiv_vsub y (x t₀), h, sub_self]

end Time
