/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/
module

public import PhyslibAlpha.SpaceAndTime.SpaceTime.SpatialLaplacian

/-!

# The Minkowski d'Alembertian

The flat-space wave operator `□Φ = -∂ₜ²Φ + ∇²Φ` on scalar fields of Minkowski spacetime.

## i. Overview

In `(-, +, +, +)` signature the flat-space wave operator is minus the second time derivative plus
the spatial Laplacian, `□Φ = -∂ₜ²Φ + ∇²Φ`. It is the operator of the scalar wave equation, and of
the linearized Einstein equations in Lorenz gauge, where each component of the trace-reversed
perturbation satisfies `□h̄_{ij} ∝ T_{ij}`. It is linear, and on a static field (`∂ₜΦ = 0`) it
reduces to the spatial Laplacian, which is the operator of the Newtonian limit.

## ii. Key results

- `minkowskiDalembertian` : the wave operator `□Φ = -∂ₜ²Φ + ∇²Φ`.
- `minkowskiDalembertian_zero`, `minkowskiDalembertian_const_mul`, `minkowskiDalembertian_neg`,
  `minkowskiDalembertian_add` : vanishing on zero and linearity.
- `minkowskiDalembertian_eq_spatialLaplacian_of_static` : the static reduction `□Φ = ∇²Φ`.

## iii. Table of contents

- A. The Minkowski d'Alembertian

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 4 (Sec. 4.4). [ref: wald_1984_general_relativity]
* C. W. Misner, K. S. Thorne, and J. A. Wheeler, *Gravitation* (1973), Ch. 18 & Ch. 35.
  [ref: mtw_1973_gravitation]
* S. M. Carroll, *Lecture Notes on General Relativity* (1997), Ch. 6
  (https://arxiv.org/pdf/gr-qc/9712019#page=150). [ref: Carroll1997]
-/

@[expose] public section

open scoped SpaceTime

namespace SpaceTime

/-!

## A. The Minkowski d'Alembertian

The hyperbolic operator `-∂ₜ² + ∇²` of a scalar field on flat spacetime, obtained by contracting the
second chart derivatives with the Minkowski metric.

-/

/-- The Minkowski d'Alembertian (wave operator) `□Φ = -∂ₜ²Φ + ∇²Φ`. -/
noncomputable def minkowskiDalembertian (Φ : SpaceTime 3 → ℝ) (x : SpaceTime 3) : ℝ :=
  -∂_ (Sum.inl 0) (∂_ (Sum.inl 0) Φ) x + spatialLaplacian Φ x

/-- The wave operator applied to the identically zero field vanishes. -/
lemma minkowskiDalembertian_zero (x : SpaceTime 3) :
    minkowskiDalembertian (fun _ : SpaceTime 3 => (0 : ℝ)) x = 0 := by
  have htime : ∂_ (Sum.inl 0) (fun _ : SpaceTime 3 => (0 : ℝ)) = fun _ => 0 :=
    funext fun y => SpaceTime.deriv_const_apply (Sum.inl 0) 0 y
  simp [minkowskiDalembertian, htime, spatialLaplacian_const]

/-- Scaling linearity of the wave operator: `□(cΦ) = c□Φ`. -/
lemma minkowskiDalembertian_const_mul (c : ℝ) {Φ : SpaceTime 3 → ℝ} {x : SpaceTime 3}
    (hΦ : ContDiffAt ℝ 2 Φ x) :
    minkowskiDalembertian (fun y => c * Φ y) x = c * minkowskiDalembertian Φ x := by
  have htime : ∀ᶠ y in nhds x,
      ∂_ (Sum.inl 0) (fun z => c * Φ z) y = c * ∂_ (Sum.inl 0) Φ y := by
    filter_upwards [hΦ.eventually (by simp)] with y hy
    exact SpaceTime.deriv_const_mul_apply (Sum.inl 0) c (hy.differentiableAt (by norm_num))
  simp only [minkowskiDalembertian]
  rw [SpaceTime.deriv_eq_of_eventuallyEq (Sum.inl 0) htime,
    SpaceTime.deriv_const_mul_apply (Sum.inl 0) c (SpaceTime.differentiableAt_deriv _ hΦ),
    spatialLaplacian_const_mul c hΦ]
  ring

/-- Sign linearity of the wave operator: `□(-Φ) = -□Φ`. -/
lemma minkowskiDalembertian_neg (Φ : SpaceTime 3 → ℝ) (x : SpaceTime 3) :
    minkowskiDalembertian (fun y => -Φ y) x = -minkowskiDalembertian Φ x := by
  have htime : ∂_ (Sum.inl 0) (fun z => -Φ z) = fun y => -∂_ (Sum.inl 0) Φ y :=
    funext fun y => SpaceTime.deriv_neg_apply (Sum.inl 0) Φ y
  simp only [minkowskiDalembertian]
  rw [htime, SpaceTime.deriv_neg_apply, spatialLaplacian_neg]
  ring

/-- Additivity of the wave operator on `C²` scalar fields. -/
lemma minkowskiDalembertian_add {Φ Ψ : SpaceTime 3 → ℝ} {x : SpaceTime 3}
    (hΦ : ContDiffAt ℝ 2 Φ x) (hΨ : ContDiffAt ℝ 2 Ψ x) :
    minkowskiDalembertian (fun y => Φ y + Ψ y) x =
      minkowskiDalembertian Φ x + minkowskiDalembertian Ψ x := by
  simp only [minkowskiDalembertian]
  rw [SpaceTime.deriv_deriv_add_apply (Sum.inl 0) (Sum.inl 0) hΦ hΨ, spatialLaplacian_add hΦ hΨ]
  ring

/-- On a static field (`∂ₜΦ = 0`), the wave operator reduces to the spatial Laplacian. -/
lemma minkowskiDalembertian_eq_spatialLaplacian_of_static (Φ : SpaceTime 3 → ℝ)
    (x : SpaceTime 3) (hstat : ∀ y, ∂_ (Sum.inl 0) Φ y = 0) :
    minkowskiDalembertian Φ x = spatialLaplacian Φ x := by
  have h0fun : ∂_ (Sum.inl 0) Φ = fun _ => 0 := funext hstat
  have h0deriv : ∂_ (Sum.inl 0) (∂_ (Sum.inl 0) Φ) x = 0 := by
    rw [h0fun, SpaceTime.deriv_const_apply]
  simp [minkowskiDalembertian, h0deriv]

end SpaceTime
